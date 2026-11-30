-- Prove2me | solution 1 for Kyprianou.Ch06.firstMarkOutsideCylinderIndependenceProperOverlap
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:16:47.908027+00:00
-- url     : https://prove2.me/submissions/ec5ddbdb-8279-4bdc-9c5a-dc86aa6f6836

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.Independence.Basic
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Theorems.hex_8e.hex_b5.Thm_Kyprianou_Ch06_positiveFirstMarkNullIntersectionCase
import Theorems.hex_39.hex_c2.Thm_Kyprianou_Ch06_positiveFirstMarkFullMeasureIntersectionCase
import Theorems.hex_90.hex_56.Thm_Kyprianou_Ch06_Bridges_disjointMarkedArrivalClockLawsV1
import Theorems.hex_6a.hex_86.Thm_Kyprianou_Ch06_Bridges_independentPositiveExtendedClocksWinningLawV1
import Theorems.hex_57.hex_5f.Thm_Kyprianou_Ch06_firstMarkCompetingRegionIntensitySplit
import Theorems.hex_ea.hex_b3.Thm_Kyprianou_Ch06_markedFirstArrivalFiniteAlmostSurely
import Theorems.hex_65.hex_dc.Thm_Kyprianou_Ch06_firstMarkMembershipIffWinningClockAlmostSurely
import Theorems.hex_46.hex_bf.Thm_Kyprianou_Ch06_firstArrivalPartitionedByMarkMembership
import Theorems.hex_61.hex_bd.Thm_Kyprianou_Ch06_firstMarkedPoissonOutsideIndependence
import Theorems.hex_8b.hex_59.Thm_Kyprianou_Ch06_twoClockSurvivalIndependentOfOutsideCountVector
import Theorems.hex_e9.hex_1a.Thm_Kyprianou_Ch06_Bridges_pairClockBorelIndependenceOfFiniteSurvivalV1
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false


theorem solution
    {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (n : Measure E)
    (N : Omega → NNReal → Set E → Nat)
    (A : Set E) (firstMark : Omega → Option E)
    (hPPP : IsMarkedPoissonPointProcess P n N)
    (hA : MeasurableSet A)
    (hFinite : n A < ⊤)
    (hMark : ∀ᵐ omega ∂P,
      let sigma : WithTop NNReal :=
        sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
          {t : NNReal | 0 < t ∧ 0 < N omega t A})
      (sigma = ⊤ → firstMark omega = none) ∧
      (sigma ≠ ⊤ → ∃ x : E,
        firstMark omega = some x ∧ x ∈ A ∧
        0 < N omega (sigma.untopD 0) {x}))    (hRate : 0 < n A)
    (m : Nat) (times : Fin m → NNReal)
    (B : Fin m → Set E) (counts : Fin m → Nat)
    (t : NNReal) (C : Set E)
    (_hOverlap : ¬ Disjoint C A) (_hProper : ¬ A ⊆ C)
    (hB : ∀ i, MeasurableSet (B i) ∧ B i ⊆ Aᶜ ∧ n (B i) < ⊤)
    (hC : MeasurableSet C) :
P {omega | firstMark omega ∈ (some '' C) ∧ (t : WithTop NNReal) < sInf ((fun v : NNReal => (v : WithTop NNReal)) '' {v : NNReal | 0 < v ∧ 0 < N omega v A}) ∧ (∀ i : Fin m, N omega (times i) (B i) = counts i)} =
      P {omega | firstMark omega ∈ (some '' C) ∧ (t : WithTop NNReal) < sInf ((fun v : NNReal => (v : WithTop NNReal)) '' {v : NNReal | 0 < v ∧ 0 < N omega v A})} * P {omega | ∀ i : Fin m, N omega (times i) (B i) = counts i} := by
  have hout := firstMarkedPoissonOutsideIndependence P n N A firstMark hPPP hA hFinite hMark
    m times B counts t hB
  by_cases h0 : n (C ∩ A) = 0
  · have hz := positiveFirstMarkNullIntersectionCase P n N A firstMark hPPP hA hFinite hMark
      hRate m times B counts t C h0 hB hC
    have ht := positiveFirstMarkNullIntersectionCase P n N A firstMark hPPP hA hFinite hMark
      hRate 0 Fin.elim0 Fin.elim0 Fin.elim0 t C h0 (fun i => Fin.elim0 i) hC
    rw [hz, hout, ← mul_assoc]
    congr 1
    simpa using ht.symm
  by_cases h1 : n (A \ C) = 0
  · have hz := positiveFirstMarkFullMeasureIntersectionCase P n N A firstMark hPPP hA hFinite hMark
      hRate m times B counts t C h1 hB hC
    have ht := positiveFirstMarkFullMeasureIntersectionCase P n N A firstMark hPPP hA hFinite hMark
      hRate 0 Fin.elim0 Fin.elim0 Fin.elim0 t C h1 (fun i => Fin.elim0 i) hC
    rw [hz, hout, ← mul_assoc]
    congr 1
    simpa using ht.symm
  let U := A ∩ C
  let V := A \ C
  have hUA : U ⊆ A := inter_subset_left
  have hVA : V ⊆ A := sdiff_subset
  have hFU : n U < ⊤ := (measure_mono hUA).trans_lt hFinite
  have hFV : n V < ⊤ := (measure_mono hVA).trans_lt hFinite
  have hU : MeasurableSet U := hA.inter hC
  have hV : MeasurableSet V := hA.diff hC
  have hUV : Disjoint U V := disjoint_left.mpr fun _ hx hy => hy.2 hx.2
  let f : Omega → WithTop NNReal := fun w =>
    sInf ((fun u : NNReal => (u : WithTop NNReal)) '' {u | 0 < u ∧ 0 < N w u U})
  let g : Omega → WithTop NNReal := fun w =>
    sInf ((fun u : NNReal => (u : WithTop NNReal)) '' {u | 0 < u ∧ 0 < N w u V})
  obtain ⟨hf,hg,hi,hfa,hgb,hpos⟩ :=
    Bridges.disjointMarkedArrivalClockLawsV1 P n N hPPP U V hU hV hUV hFU hFV
  have ha : 0 < (n U).toReal :=
    ENNReal.toReal_pos (by simpa only [U, inter_comm] using h0) hFU.ne
  have hb : 0 < (n V).toReal := ENNReal.toReal_pos h1 hFV.ne
  obtain ⟨hnotie,_⟩ := Bridges.independentPositiveExtendedClocksWinningLawV1
    P f g hf hg (n U).toReal (n V).toReal ha hb hfa hgb hi
  have hfin : ∀ᵐ w ∂P, sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
      {u | 0 < u ∧ 0 < N w u A}) ≠ ⊤ := by
    rw [ae_iff]
    simpa only [not_not] using
      markedFirstArrivalFiniteAlmostSurely P n N A firstMark hPPP hA hFinite hRate hMark
  have hmem := firstMarkMembershipIffWinningClockAlmostSurely P n N A C firstMark hPPP hMark hfin hnotie
  have hmin := firstArrivalPartitionedByMarkMembership P n N hPPP A C
  let H : Set Omega := {w | ∀ i : Fin m, N w (times i) (B i) = counts i}
  have hH : MeasurableSet H := by
    classical
    have he : H = ⋂ i : Fin m, (fun w => N w (times i) (B i)) ⁻¹' {counts i} := by
      ext w; simp [H]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      (hPPP.1 (times i) (B i) (hB i).1) (measurableSet_singleton (counts i))
  let W : Set (WithTop NNReal × WithTop NNReal) := {z | (t : WithTop NNReal) < z.1 ∧ z.1 < z.2}
  have hW : MeasurableSet W := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_snd)
  have hrect (s q : NNReal) : P ({w | (s : WithTop NNReal) < f w ∧ (q : WithTop NNReal) < g w} ∩ H) =
    P {w | (s : WithTop NNReal) < f w ∧ (q : WithTop NNReal) < g w} * P H := by
    simpa only [Set.inter_def, Set.mem_ofPred_eq, and_assoc, H, f, g] using
      twoClockSurvivalIndependentOfOutsideCountVector
      P n N hPPP A U V hA hFinite hU hV hUV hFU hFV hUA hVA m times B counts hB s q
  have hAE : {w | firstMark w ∈ some '' C ∧ (t : WithTop NNReal) <
      sInf ((fun u : NNReal => (u : WithTop NNReal)) '' {u | 0 < u ∧ 0 < N w u A})}
      =ᵐ[P] {w | (f w, g w) ∈ W} := by
    filter_upwards [hmem,hmin] with w hw hm
    apply propext
    change (firstMark w ∈ some '' C ∧ (t : WithTop NNReal) <
      sInf ((fun u : NNReal => (u : WithTop NNReal)) '' {u | 0 < u ∧ 0 < N w u A})) ↔ _
    rw [hw,hm]
    change (f w < g w ∧ (t : WithTop NNReal) < min (f w) (g w)) ↔ _
    rw [lt_min_iff]
    constructor
    · rintro ⟨hfg,htf,_⟩; exact ⟨htf,hfg⟩
    · rintro ⟨htf,hfg⟩; exact ⟨hfg,htf,htf.trans hfg⟩
  have hI := Bridges.pairClockBorelIndependenceOfFiniteSurvivalV1 P f g H hf hg hH hpos hrect W hW
  calc
    _ = P ({w | (f w,g w) ∈ W} ∩ H) := by
      simpa only [Set.inter_def, Set.mem_ofPred_eq, and_assoc, H] using
        measure_congr (hAE.inter (EventuallyEq.rfl : H =ᵐ[P] H))
    _ = _ := by rw [hI, ← measure_congr hAE]
