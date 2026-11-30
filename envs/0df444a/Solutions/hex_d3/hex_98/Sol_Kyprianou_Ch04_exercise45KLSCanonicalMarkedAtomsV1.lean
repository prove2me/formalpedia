-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45KLSCanonicalMarkedAtomsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:39:44.014261+00:00
-- url     : https://prove2.me/submissions/f2c8d8fe-25c2-4062-8566-170f89b4b767

import Theorems.hex_e0.hex_1c.Thm_Kyprianou_Ch04_exercise45KLSUnitWindowFamilyV1
import Theorems.hex_09.hex_1b.Thm_Kyprianou_Ch04_exercise45KLSCutoffStepV1
import Theorems.hex_b2.hex_3e.Thm_Kyprianou_Ch04_exercise45CutoffJumpGraphV1
import Theorems.hex_b7.hex_71.Thm_Kyprianou_Ch04_exercise45MarkedWindowFilterGraphV1
import Mathlib
import Definitions.hex_32.hex_aa.Def_Kyprianou_Ch04_Exercise4_5CertificationV3
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

open Function
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν) (b : ℝ) (T : NNReal)
    (Z : NNReal → Ω → ℝ) (hZ : IsLevyProcess Z P)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n ∧ e n < 1)
    (he0 : Tendsto e atTop (nhds 0))
    (hU : ∀ᵐ w ∂P, ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ s : NNReal, s ≤ T + 1 →
        |b * (s : ℝ) + Kyprianou.largeJumpProcess P ν N s w +
          Kyprianou.compensatedSmallJumpBand P ν N (e n) s w - Z s w| < δ) :
    let L : NNReal → Ω → ℝ := fun t w => leftLim (fun u => Z u w) t
    ∀ᵐ w ∂P, ∀ (B : Set ℝ), MeasurableSet B →
      (∃ a : ℝ, 0 < a ∧ B ⊆ {x : ℝ | a < |x|}) →
      ∃ F : Finset (ℝ × ℝ),
        (N.N w).restrict (Ioc (0 : ℝ) (T : ℝ) ×ˢ B) = ∑ p ∈ F, Measure.dirac p ∧
        ∀ p, p ∈ F ↔ ∃ t : NNReal, 0 < t ∧ Z t w ≠ L t w ∧
          ((t : ℝ),Z t w - L t w) ∈ Icc (0 : ℝ) (T : ℝ) ×ˢ B ∧
          p = ((t : ℝ),Z t w - L t w) := by
  intro L
  obtain ⟨H,hH⟩ := exists_nat_gt (T + 1 : NNReal)
  have hTH : T ≤ (H:NNReal) := (le_add_right le_rfl).trans hH.le
  have hwins := Kyprianou.Ch04.exercise45KLSUnitWindowFamilyV1 P ν hν N e
    (fun n => (he n).1) H
  filter_upwards [hwins,hU,hZ.cadlag_ae] with w hw hu hcad
  obtain ⟨F,hF⟩ := hw
  let A : Set (ℝ × ℝ) := {p | p ∈ Ioc (0:ℝ) (H:ℝ) ×ˢ (univ : Set ℝ) ∧
    N.N w {p} = 1 ∧ p.2 ≠ 0}
  have hm (n : ℕ) (p : ℝ × ℝ) : p ∈ F n ↔ p ∈ A ∧ e n ≤ |p.2| := by
    rw [(hF n).2.1]
    constructor
    · rintro ⟨⟨ht,hx⟩,hmass⟩
      exact ⟨⟨⟨ht,mem_univ _⟩,hmass,abs_pos.mp ((he n).1.trans_le hx)⟩,hx⟩
    · rintro ⟨⟨ht,hmass,_⟩,hx⟩
      exact ⟨⟨ht.1,hx⟩,hmass⟩
  let d (n : ℕ) := b - ∫ x in {x : ℝ | e n ≤ |x| ∧ |x| < 1}, x ∂ν
  have hstep (n : ℕ) := Kyprianou.Ch04.exercise45KLSCutoffStepV1
    P ν N w b (e n) (he n).1 (he n).2 (H:NNReal) (F n)
    (hF n).1 (fun p hp => ((hF n).2.1 p).mp hp |>.1)
  have huni : ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s ≤ T,
      |d n * (s:ℝ) + (∑ p ∈ F n, if p.1 ≤ (s:ℝ) then p.2 else 0) - Z s w| < δ := by
    intro δ hδ
    obtain ⟨n₀,hn⟩ := hu δ hδ
    refine ⟨n₀,fun n hn₀ s hs => ?_⟩
    rw [← hstep n s (hs.trans hTH)]
    exact hn n hn₀ s (hs.trans (le_add_right le_rfl))
  have hgraph (t : NNReal) (ht : 0 < t) (htT : t ≤ T) :
      ∀ x : ℝ, ((t:ℝ),x) ∈ A ↔ Z t w - L t w = x ∧ x ≠ 0 := by
    obtain ⟨l,hl⟩ := (hcad t).2
    haveI : (nhdsWithin t (Iio t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    have hL : L t w = l := leftLim_eq_of_tendsto hl
    rw [hL]
    exact Kyprianou.Ch04.exercise45CutoffJumpGraphV1 A F e d he0
      (fun p hp => hp.2.2) hm (fun n p hp q hq h => (hF n).2.2 p hp q hq h)
      (fun s => Z s w) T t ht htT l hl huni
  intro B hB hsep
  obtain ⟨a,ha,hBa⟩ := hsep
  obtain ⟨n,hn⟩ := (he0.eventually (Iio_mem_nhds ha)).exists
  exact Kyprianou.Ch04.exercise45MarkedWindowFilterGraphV1 (N.N w)
    (H:NNReal) T hTH a (e n) hn ha A (F n) (hF n).1 (hm n)
    (fun s => Z s w) (fun s => L s w) hgraph B hB hBa
