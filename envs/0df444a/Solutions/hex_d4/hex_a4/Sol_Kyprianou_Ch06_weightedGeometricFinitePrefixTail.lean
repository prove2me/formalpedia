-- Prove2me | solution 1 for Kyprianou.Ch06.weightedGeometricFinitePrefixTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:18:26.81063+00:00
-- url     : https://prove2.me/submissions/82fb333b-58ed-4353-b404-de076ff0202f

import Theorems.hex_c5.hex_b8.Thm_Kyprianou_Ch06_geometricCountSurvivalWithInfinity
import Theorems.hex_75.hex_0e.Thm_Kyprianou_Ch06_geometricCountTailRectangleFactorisation
import Theorems.hex_1f.hex_69.Thm_Kyprianou_Ch06_weightedConsecutiveIncrementBlocks
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators
set_option autoImplicit false

/-- Factor a measurable finite increment-vector event against the
survival tail of the independent geometric clock. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma : Omega → Nat)
    (p : Real) (hp : 0<p ∧ p<1)
    (hS : ∀ n, Measurable (S n)) (hGamma : Measurable Gamma)
    (hRect : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i} =
        ∏ i : Fin k, P {w | S 1 w ∈ A i})
    (hGeo : ∀ n : Nat, P {w | Gamma w = n} = ENNReal.ofReal (p*(1-p)^n))
    (hGeoIndependent : ∀ (n k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | Gamma w = n ∧ (∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i)} =
        P {w | Gamma w = n} * P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i})
    (k n : Nat) (B : Set (Fin k → Real)) (hB : MeasurableSet B) :
    P {w | n ≤ Gamma w ∧ (fun i : Fin k => S (i.val+1) w-S i.val w) ∈ B} =
      ENNReal.ofReal ((1-p)^n) *
      P {w | (fun i : Fin k => S (i.val+1) w-S i.val w) ∈ B} := by
  let I (i : Nat) (w : Omega) := S (i+1) w-S i w
  have hI (i : Nat) : Measurable (I i) := (hS _).sub (hS _)
  let mu := P.map (S 1)
  let _ : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map (hS 1).aemeasurable
  let V (w : Omega) := fun i : Fin k => I i.val w
  let A := V ⁻¹' B
  have hA : MeasurableSet A := (measurable_pi_lambda _ fun i => hI _ ) hB
  have hbase := Kyprianou.Ch06.weightedConsecutiveIncrementBlocks P I hI mu univ k 0
    (fun C hC => by
      simp only [univ_inter,measure_univ,one_mul]
      have hm (i : Fin (k+0)) : mu (C i) = P {w | S 1 w ∈ C i} :=
        Measure.map_apply (hS 1) (hC i)
      simp_rw [hm]
      exact hRect _ C hC)
    B univ hB MeasurableSet.univ
  simp only [univ_inter,mem_univ,true_and,and_true,measure_univ,one_mul,mul_one] at hbase
  have hbase' : P A = (Measure.pi fun _ : Fin k => mu) B := hbase
  let Z (w : Omega) : WithTop Nat := Gamma w
  have hZ : Measurable Z := (measurable_of_countable _).comp hGamma
  have hmass (i : Nat) : P {w | Z w = (i : WithTop Nat)} =
      ENNReal.ofReal ((1-(1-p))*(1-p)^i) := by
    rw [show {w | Z w=(i:WithTop Nat)} = {w | Gamma w=i} by
      ext w; change (Gamma w : WithTop Nat) = (i:WithTop Nat) ↔ Gamma w=i
      exact WithTop.coe_inj]
    rw [hGeo]; congr 1; ring
  have htail := Kyprianou.Ch06.geometricCountSurvivalWithInfinity P Z hZ (1-p)
    ⟨sub_pos.mpr hp.2,by linarith [hp.1]⟩ hmass n
  have hAtoms (z : WithTop Nat) : P (A ∩ Z ⁻¹' {z}) = P A * P (Z ⁻¹' {z}) := by
    cases z with
    | top =>
      have he : Z ⁻¹' {⊤} = ∅ := by
        ext w
        simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_empty_iff_false,iff_false]
        exact WithTop.coe_ne_top
      simp [he]
    | coe m =>
      have hZatom : Z ⁻¹' {(m : WithTop Nat)} = {w | Gamma w=m} := by
        ext w
        change (Gamma w : WithTop Nat) = (m:WithTop Nat) ↔ Gamma w=m
        exact WithTop.coe_inj
      change P (A ∩ Z ⁻¹' {(m : WithTop Nat)}) = P A * P (Z ⁻¹' {(m : WithTop Nat)})
      rw [hZatom,Set.inter_comm A]
      have hblock := Kyprianou.Ch06.weightedConsecutiveIncrementBlocks P I hI mu {w | Gamma w=m} k 0
        (fun C hC => by
          have hh := hGeoIndependent m (k+0) C hC
          rw [hRect _ C hC] at hh
          have hm (i : Fin (k+0)) : mu (C i) = P {w | S 1 w ∈ C i} :=
            Measure.map_apply (hS 1) (hC i)
          simp_rw [hm]
          exact hh)
        B univ hB MeasurableSet.univ
      simp only [mem_univ,and_true,mul_one,measure_univ] at hblock
      change P ({w | Gamma w=m} ∩ A) =
        P {w | Gamma w=m} * (Measure.pi fun _ : Fin k => mu) B at hblock
      rw [hblock,← hbase',mul_comm]
  have hh := Kyprianou.Ch06.geometricCountTailRectangleFactorisation P Z hZ A hA (P A) hAtoms n
  rw [htail,mul_comm] at hh
  have he : {w | (n : WithTop Nat) ≤ Z w} = {w | n ≤ Gamma w} := by
    ext w
    change (n : WithTop Nat) ≤ (Gamma w : WithTop Nat) ↔ _
    exact WithTop.coe_le_coe
  rw [he,Set.inter_comm] at hh
  exact hh
