-- Prove2me | solution 1 for GlobalTheory.MomN.MahlerProd.cop_Pn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:25:23.260716+00:00
-- url     : https://prove2.me/submissions/585fc188-1980-42f4-94fe-bb8789f0c0d0

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
import Theorems.hex_3d.hex_65.Thm_GlobalTheory_MomN_MahlerProd_vdm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.MahlerProd
open GlobalTheory.MomN
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
open MvPolynomial
variable {κ : Type} [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.MomN.MahlerProd
theorem _root_.solution (n : κ → ℕ) :
    cop (Pn n) = ∑ k ∈ Fintype.piFinset (fun i => Finset.range (n i + 1)),
      rename Sum.inl (Pn k) * rename Sum.inr (Pn (fun i => n i - k i)) := by
  have e : ∀ i, cop (C (((n i).factorial : ℂ)⁻¹) * Polynomial.aeval (X i : MvPolynomial κ ℂ) (descPochhammer ℂ (n i))) =
      C (((n i).factorial : ℂ)⁻¹) * Polynomial.aeval (X (Sum.inl i) + X (Sum.inr i) : MvPolynomial (κ ⊕ κ) ℂ)
        (descPochhammer ℂ (n i)) := by
    intro i
    rw [map_mul, ← Polynomial.aeval_algHom_apply, cop, aeval_C, aeval_X, algebraMap_eq]
  rw [Pn, map_prod]
  simp only [e, vdm, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib, Pn, Pn, map_prod, map_prod]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_ <;>
    rw [map_mul, rename_C, ← Polynomial.aeval_algHom_apply, rename_X]
end GlobalTheory.MomN.MahlerProd
