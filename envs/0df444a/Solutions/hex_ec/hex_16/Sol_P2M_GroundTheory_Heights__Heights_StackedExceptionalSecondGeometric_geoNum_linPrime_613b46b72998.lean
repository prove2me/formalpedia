-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_geoNum_linPrime_613b46b72998
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:31:58.917604+00:00
-- url     : https://prove2.me/submissions/07e837fd-78a4-4abf-9dd6-d4f7420284f8

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_b8.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoSecond
import Theorems.hex_64.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_isRelevant_linPrime_7d17759adae1
import Theorems.hex_e7.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_degSecond_inl_593dfd8fe0ec
import Theorems.hex_b2.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_degSecond_inr_79e84ed14afc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalSecondGeometric
variable {T : Type} [Fintype T] {k : Type} [Field k]
namespace GroundTheory.Heights₂.Heights.StackedExceptionalSecondGeometric
theorem _root_.solution (hCut : LinPrimeCut.Statement) (hBase : LinPrimeBase.Statement) :
    ∀ (n : ℕ) (α : T → k) (M : T → Fin (n + 1) → k), Submodule.span ℤ (Set.range α) = ⊤ → LinFormsIndep M →
      geoNum n (linPrime α M) (fun _ => degSecond) = ((Module.length ℤ k).toNat : ℤ)
  | 0, α, M, hα, hM => by
    have hrel := isRelevant_linPrime hα hM
    rw [geoNum, dif_pos hrel]
    obtain ⟨e⟩ := hBase T k α M hα hM (fun κ => (hrel κ).choose) (fun κ => (hrel κ).choose_spec)
    rw [e.toAddEquiv.toIntLinearEquiv.length_eq]
  | n + 1, α, M, hα, hM => by
    have hrel : ∀ κ, ∃ j, (X ⟨κ, j⟩ : MRing (stackedBlocks T)) ∉ linPrime α M := isRelevant_linPrime hα hM
    rw [geoNum]
    unfold IsRelevant
    rw [dif_pos hrel, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    rw [show degSecond (Sum.inl default) = 0 from degSecond_inl, show degSecond (Sum.inr default) = 1 from degSecond_inr,
      zero_mul, zero_add, one_mul]
    obtain ⟨M', hM', hsupp, hmult⟩ := hCut T k n α M hα hM ((hrel (Sum.inr ())).choose)
      (hrel (Sum.inr ())).choose_spec
    have hsupp' : divSupp (linPrime α M) (X ⟨Sum.inr default, (hrel (Sum.inr default)).choose⟩) =
        {linPrime α M'} := hsupp
    rw [hsupp', finsum_mem_singleton]
    have hmult' : multAt (linPrime α M ⊔ Ideal.span {(X ⟨Sum.inr default, (hrel (Sum.inr default)).choose⟩ :
        MRing (stackedBlocks T))}) (linPrime α M') = 1 := hmult
    rw [hmult', Nat.cast_one, one_mul]
    exact solution hCut hBase n α M' hα hM'
end GroundTheory.Heights₂.Heights.StackedExceptionalSecondGeometric
