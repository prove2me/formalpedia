-- Prove2me | solution 1 for GlobalTheory.SphTheta.IntTranslate.sum_mul_eq_zero_of_indicator
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:21:00.338865+00:00
-- url     : https://prove2.me/submissions/cc43a254-a736-436a-ba0d-2d9c9bb078d5

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_29.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSymmetricElementaryDivisorsUnitary
import Definitions.hex_f2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumDiagOrderEqOfIntegralTranslateIndicatorRelati
import Theorems.hex_aa.hex_d8.Thm_GlobalTheory_SphTheta_IntTranslate_exists_min_of_preorder
import Theorems.hex_32.hex_31.Thm_GlobalTheory_SphTheta_IntTranslate_int_mul
import Theorems.hex_22.hex_04.Thm_GlobalTheory_SphTheta_IntTranslate_mem_iff_of_mutual
import Theorems.hex_e1.hex_5d.Thm_GlobalTheory_SphTheta_IntTranslate_one_int
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
open GlobalTheory GlobalTheory.SphTheta GlobalTheory.SphTheta.IntTranslate
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {m : ℕ}
theorem solution {κ : Type} (a : κ → ℂ) (W : κ → GL (Fin m) L) (g : κ → ℂ)
    (hg : ∀ k l, ((W k)⁻¹).1 * (W l).1 ∈ intMat L (Fin m) (Fin m) →
      ((W l)⁻¹).1 * (W k).1 ∈ intMat L (Fin m) (Fin m) → g k = g l) :
    ∀ s : Finset κ, (∀ t : GL (Fin m) L,
      ∑ k ∈ s, a k * (if t.1 * (W k).1 ∈ intMat L (Fin m) (Fin m) then 1 else 0) = 0) →
      ∑ k ∈ s, a k * g k = 0 := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro H
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      simp
    · obtain ⟨k, hk, hmax⟩ := exists_min_of_preorder
        (fun x y => ((W y)⁻¹).1 * (W x).1 ∈ intMat L (Fin m) (Fin m))
        (fun x => by simp only [Units.inv_mul]; exact one_int)
        (fun x y z hxy hyz => by
          have := int_mul hyz hxy
          rwa [mul_assoc, ← mul_assoc (W y).1, Units.mul_inv, one_mul] at this)
        s hs
      have hsum : ∑ l ∈ s.filter (fun l => ((W k)⁻¹).1 * (W l).1 ∈ intMat L (Fin m) (Fin m)), a l = 0 := by
        have := H (W k)⁻¹
        simp only [mul_ite, mul_one, mul_zero] at this
        rw [← Finset.sum_filter] at this
        exact this
      have hsub : ∀ t : GL (Fin m) L,
          ∑ l ∈ s.filter (fun l => ¬ (((W k)⁻¹).1 * (W l).1 ∈ intMat L (Fin m) (Fin m))),
            a l * (if t.1 * (W l).1 ∈ intMat L (Fin m) (Fin m) then 1 else 0) = 0 := by
        intro t
        have e : ∀ l ∈ s.filter (fun l => ((W k)⁻¹).1 * (W l).1 ∈ intMat L (Fin m) (Fin m)),
            a l * (if t.1 * (W l).1 ∈ intMat L (Fin m) (Fin m) then 1 else 0) =
              a l * (if t.1 * (W k).1 ∈ intMat L (Fin m) (Fin m) then 1 else 0) := by
          intro l hl
          rw [Finset.mem_filter] at hl
          rw [mem_iff_of_mutual hl.2 (hmax l hl.1 hl.2)]
        have h0 : ∑ l ∈ s.filter (fun l => ((W k)⁻¹).1 * (W l).1 ∈ intMat L (Fin m) (Fin m)),
            a l * (if t.1 * (W l).1 ∈ intMat L (Fin m) (Fin m) then 1 else 0) = 0 := by
          rw [Finset.sum_congr rfl e, ← Finset.sum_mul, hsum, zero_mul]
        have := H t
        rw [← Finset.sum_filter_add_sum_filter_not s
          (fun l => ((W k)⁻¹).1 * (W l).1 ∈ intMat L (Fin m) (Fin m)), h0, zero_add] at this
        exact this
      have hrest := ih _ (Finset.filter_ssubset.2 ⟨k, hk, by
        simp only [not_not, Units.inv_mul]
        exact one_int⟩) hsub
      have e : ∀ l ∈ s.filter (fun l => ((W k)⁻¹).1 * (W l).1 ∈ intMat L (Fin m) (Fin m)),
          a l * g l = a l * g k := by
        intro l hl
        rw [Finset.mem_filter] at hl
        rw [hg k l hl.2 (hmax l hl.1 hl.2)]
      rw [← Finset.sum_filter_add_sum_filter_not s
        (fun l => ((W k)⁻¹).1 * (W l).1 ∈ intMat L (Fin m) (Fin m)), hrest, add_zero,
        Finset.sum_congr rfl e, ← Finset.sum_mul, hsum, zero_mul]
