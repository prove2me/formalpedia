-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.isomD_iffG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:51:15.299965+00:00
-- url     : https://prove2.me/submissions/f4c8f606-a0f8-437c-a7fc-728d14f819de

import Definitions.hex_20.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_GraphTransport4
import Definitions.hex_3e.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_CoordGHolds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_32.hex_9a.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_PsiG_mk
import Theorems.hex_01.hex_6d.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_PsiG_symm_mk
import Theorems.hex_54.hex_0b.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_h_eq_formG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution {g : SplitG M.L} {t₁ t₂ : Term V M r} (hg₁ : GoodG H g t₁) (hg₂ : GoodG H g t₂)
    (θ : DDt H t₁ ≃ₗ[M.L.O] DDt H t₂) :
    IsomD H t₁ t₂ θ ↔ ∀ Y W Y₂ W₂ : Ix r → M.L.O,
      PsiG H hg₂ (θ ((PsiG H hg₁).symm (Submodule.Quotient.mk Y))) = Submodule.Quotient.mk Y₂ →
      PsiG H hg₂ (θ ((PsiG H hg₁).symm (Submodule.Quotient.mk W))) = Submodule.Quotient.mk W₂ →
      formG M.L.O (M.L.cj : E →+* E) (algebraMap F E ((g.q : F)⁻¹)) (H.Zhat t₂.f t₂.f')
          (algebraMap F E t₂.T) (algebraMap F E t₂.T') Y₂ W₂ -
        formG M.L.O (M.L.cj : E →+* E) (algebraMap F E ((g.q : F)⁻¹)) (H.Zhat t₁.f t₁.f')
          (algebraMap F E t₁.T) (algebraMap F E t₁.T') Y W ∈ M.L.O := by
  constructor
  · intro hI Y W Y₂ W₂ h1 h2
    rw [PsiG_symm_mk] at h1 h2
    have e1 : θ (ddMk H t₁ ((sharpEquiv H t₁ (unit_gramHG H hg₁)).symm Y)) =
        ddMk H t₂ ((sharpEquiv H t₂ (unit_gramHG H hg₂)).symm Y₂) := by
      rw [← PsiG_symm_mk H hg₂, ← h1, LinearEquiv.symm_apply_apply]
    have e2 : θ (ddMk H t₁ ((sharpEquiv H t₁ (unit_gramHG H hg₁)).symm W)) =
        ddMk H t₂ ((sharpEquiv H t₂ (unit_gramHG H hg₂)).symm W₂) := by
      rw [← PsiG_symm_mk H hg₂, ← h2, LinearEquiv.symm_apply_apply]
    have k := hI _ _ _ _ e1 e2
    rw [h_eq_formG H hg₂, h_eq_formG H hg₁] at k
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply] at k
    exact k
  · intro hI x y x₂ y₂ h1 h2
    have k1 : PsiG H hg₂ (θ ((PsiG H hg₁).symm
        (Submodule.Quotient.mk (sharpEquiv H t₁ (unit_gramHG H hg₁) x)))) =
        Submodule.Quotient.mk (sharpEquiv H t₂ (unit_gramHG H hg₂) x₂) := by
      rw [PsiG_symm_mk, LinearEquiv.symm_apply_apply, h1, PsiG_mk]
    have k2 : PsiG H hg₂ (θ ((PsiG H hg₁).symm
        (Submodule.Quotient.mk (sharpEquiv H t₁ (unit_gramHG H hg₁) y)))) =
        Submodule.Quotient.mk (sharpEquiv H t₂ (unit_gramHG H hg₂) y₂) := by
      rw [PsiG_symm_mk, LinearEquiv.symm_apply_apply, h2, PsiG_mk]
    have k := hI _ _ _ _ k1 k2
    rw [h_eq_formG H hg₂ x₂ y₂, h_eq_formG H hg₁ x y]
    exact k
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
