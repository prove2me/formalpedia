-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.conditionedKilledIncrementRegeneration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:31:29.335298+00:00
-- url     : https://prove2.me/submissions/ee178c93-7203-49b3-9864-33dba48d358b

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Data.ENNReal.Inv
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (Y : NNReal → Omega → NNReal × NNReal)
    (S : NNReal → Set Omega)
    (hF : Monotone F) (hFm : ∀ t, F t ≤ m)
    (hY : ∀ t, @Measurable Omega (NNReal × NNReal) (F t) inferInstance (Y t))
    (hS : ∀ t, @MeasurableSet Omega (F t) (S t))
    (hAnti : Antitone S) (hPos : ∀ t, P (S t) ≠ 0)
    (hReg : ∀ s t : NNReal, ∀ D : Set Omega, @MeasurableSet Omega (F s) D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
        P (D ∩ S (s+t) ∩ {w | Y (s+t) w - Y s w ∈ B}) =
          P (D ∩ S s) * P (S t ∩ Y t ⁻¹' B))
    (H : NNReal) :
    let Q : Measure Omega := (P (S H))⁻¹ • P.restrict (S H)
    IsProbabilityMeasure Q ∧
      ∀ s t : NNReal, s+t ≤ H →
        ∀ D : Set Omega, @MeasurableSet Omega (F s) D →
        ∀ B : Set (NNReal × NNReal), MeasurableSet B →
          Q (D ∩ {w | Y (s+t) w - Y s w ∈ B}) =
            Q D * ((P (S t))⁻¹ * P (S t ∩ Y t ⁻¹' B)) := by
  classical
  dsimp only
  let Q := (P (S H))⁻¹ • P.restrict (S H)
  have hm (t : NNReal) : P (S t) ≠ ⊤ := measure_ne_top _ _
  have hmul (s t : NNReal) : P (S (s+t)) = P (S s) * P (S t) := by
    simpa using hReg s t univ (@MeasurableSet.univ Omega (F s)) univ MeasurableSet.univ
  have htail (s : NNReal) (hs : s ≤ H) (D : Set Omega)
      (hD : @MeasurableSet Omega (F s) D) :
      P (D ∩ S H) = P (D ∩ S s) * P (S (H-s)) := by
    have h := hReg s (H-s) D hD univ MeasurableSet.univ
    rw [add_tsub_cancel_of_le hs] at h
    simpa using h
  have hQ (s : NNReal) (hs : s ≤ H) (D : Set Omega)
      (hD : @MeasurableSet Omega (F s) D) :
      Q D = (P (S s))⁻¹ * P (D ∩ S s) := by
    change ((P (S H))⁻¹ • P.restrict (S H)) D = _
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (hFm s D hD),htail s hs D hD]
    have hh := hmul s (H-s)
    rw [add_tsub_cancel_of_le hs] at hh
    rw [hh,ENNReal.mul_inv (Or.inl (hPos _)) (Or.inl (hm _))]
    calc
      _ = (P (S s))⁻¹ * ((P (S (H-s)))⁻¹ * P (S (H-s))) * P (D ∩ S s) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel (hPos _) (hm _),mul_one]
  refine ⟨?_,?_⟩
  · apply isProbabilityMeasure_iff.mpr
    change ((P (S H))⁻¹ • P.restrict (S H)) univ = 1
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel (hPos H) (hm H)]
  · intro s t hst D hD B hB
    let E := {w | Y (s+t) w - Y s w ∈ B}
    have hs : s ≤ H := (le_add_of_nonneg_right zero_le).trans hst
    have hD' : @MeasurableSet Omega (F (s+t)) D :=
      hF (show s ≤ s+t from le_add_of_nonneg_right zero_le) D hD
    have hYs := (hY s).mono (hF (show s ≤ s+t from le_add_of_nonneg_right zero_le)) le_rfl
    have hYst := hY (s+t)
    have hE : @MeasurableSet Omega (F (s+t)) E :=
      ((hYst.fst.sub hYs.fst).prodMk (hYst.snd.sub hYs.snd)) hB
    change Q (D ∩ E) = Q D * _
    rw [hQ (s+t) hst (D ∩ E) (hD'.inter hE),hQ s hs D hD]
    have he : (D ∩ E) ∩ S (s+t) = D ∩ S (s+t) ∩ E := by
      ext w
      simp only [mem_inter_iff]
      tauto
    rw [he,hReg s t D hD B hB,hmul,ENNReal.mul_inv (Or.inl (hPos _)) (Or.inl (hm _))]
    ac_rfl
