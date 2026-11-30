-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ.exists_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:40:18.574439+00:00
-- url     : https://prove2.me/submissions/eec2ff95-1d09-477a-bfb0-3b7f5d13d16a

import Mathlib
import Definitions.hex_2f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerRingInjective
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_59.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualLatticePointUniversal
import Theorems.hex_26.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_dMor_cMor
import Theorems.hex_02.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_cMor_cancel
import Theorems.hex_f6.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_expand
import Theorems.hex_a0.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_resum
import Theorems.hex_a1.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_fst_extForm
import Theorems.hex_07.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_comp_prod
import Theorems.hex_ab.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_pt_zero
import Theorems.hex_8f.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_pt_sum
import Theorems.hex_f1.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_dMor_pt
import Theorems.hex_89.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_cMor_hom_univ
import Theorems.hex_79.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_cMor_tan
import Theorems.hex_fd.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_hom_zero_tan
import Theorems.hex_2d.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_pt_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.Tan GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.LieEx GlobalTheory.CompanionTheory.Ar.BT.Tan
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {R : Type} [CommRing R]
  {x : Spec (CommRingCat.of R) ⟶ S} {L : Type} [AddCommGroup L] [Module R L]
variable {J : Type} [Fintype J]
variable {V : Type} [AddCommGroup V] [Module R V] [Module Rᵐᵒᵖ V] [IsCentralScalar R V]
variable {L' : Type} [AddCommGroup L'] [Module (TrivSqZeroExt R V) L'] [Module R L']
  [IsScalarTower R (TrivSqZeroExt R V) L'] {β : L →ₗ[R] L'}
namespace GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ
theorem _root_.solution (M : LieModel G x L) (M' : LieModel G (xB x V) L')
    (hj : ∀ y, (M'.pt (β y)).left =
      Spec.map (CommRingCat.ofHom (dualMap (algebraMap R (TrivSqZeroExt R V)))) ≫ (M.pt y).left)
    (hβ : IsBaseChange (TrivSqZeroExt R V) β) {e : J → L} {w : J → Module.Dual R L}
    (he : ∀ y, ∑ k, w k y • e k = y) {v : ob x V ⟶ G} (hv : zsec x ≫ v = 1) :
    ∃ φ : Module.Dual R L →ₗ[R] V, hom x φ ≫ univ M e w = v := by
  obtain ⟨l, hl⟩ := M'.onto _ (cMor_tan hv)
  have hexp := expand hβ he l
  have h1 : M.pt (∑ k, (extForm hβ (w k) l).fst • e k) = 1 := by
    rw [pt_sum]
    have h2 : dMor x V ≫ M'.pt l = 1 := by
      rw [hl, ← Category.assoc, dMor_cMor]
      exact hom_zero_tan hv
    rw [hexp, pt_sum, comp_prod] at h2
    rw [← h2]
    exact Finset.prod_congr rfl fun k _ => (dMor_pt M M' hj _ _).symm
  have h3 := fst_extForm hβ he l (M.inj (h1.trans (pt_zero M).symm))
  have hb : ∀ k, extForm hβ (w k) l = TrivSqZeroExt.inr (extForm hβ (w k) l).snd := fun k =>
    TrivSqZeroExt.ext (by simpa using h3 k) (by simp)
  refine ⟨∑ k, (Module.Dual.eval R L (e k)).smulRight (extForm hβ (w k) l).snd, ?_⟩
  apply cMor_cancel
  rw [cMor_hom_univ M M' hj, ← hl]
  congr 1
  conv_rhs => rw [hexp]
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, Module.Dual.eval_apply]
  rw [resum he]
  exact Finset.sum_congr rfl fun k _ => by rw [← hb]
end GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ
