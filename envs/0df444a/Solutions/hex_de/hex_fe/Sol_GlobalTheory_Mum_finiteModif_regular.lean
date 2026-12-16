-- Prove2me | solution 1 for GlobalTheory.Mum.finiteModif_regular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:34:14.878707+00:00
-- url     : https://prove2.me/submissions/be3b125f-f91c-45dd-8051-3ce606b534bb

import Definitions.hex_3f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinSubRange
import Definitions.hex_59.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteNormalizationIntegralSectionsStatement
import Definitions.hex_cd.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGeneratedSubringLocalisedBasicOpenStatement
import Definitions.hex_4a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGenerationIntegralFamilySectionsStatement
import Definitions.hex_bc.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSubringClosureOfIsIntegralElemAffineOpenLeStatement
import Definitions.hex_d8.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteModificationIntegralElementsRegular
import Theorems.hex_ed.hex_cc.Thm_GlobalTheory_Mum_exists_finSub_of_isIntegralElem
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_90.hex_83.Thm_GlobalTheory_Mum_le_preimage_of_comp_eq
import Theorems.hex_50.hex_23.Thm_GlobalTheory_T_exists_finite_normalization_integral_sections
import Theorems.hex_51.hex_8c.Thm_GlobalTheory_ZJ_TestNorm_IsRigNorm_integral
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum
namespace GlobalTheory.Mum
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (M : Modif R) (n : ℕ) (U : Fin n → M.S.Opens) (b : ∀ m, Γ(Sp (FractionRing R), M.gp ⁻¹ᵁ U m)), (∀ m, IsAffineOpen (U m)) → (∀ m, (M.gp.app (U m)).hom.IsIntegralElem (b m)) → ∃ (M' : Modif R) (h : M'.S ⟶ M.S) (hgp : M'.gp ≫ h = M.gp), IsFinite h ∧ h ≫ M.π = M'.π ∧ ∀ m, ∃ c : Γ(M'.S, h ⁻¹ᵁ U m), (M'.gp.appLE (h ⁻¹ᵁ U m) (M.gp ⁻¹ᵁ U m) (le_preimage_of_comp_eq M.gp M'.gp h hgp (U m))).hom c = b m := by
  intro R _ _ _ M n U b hU hb
  obtain ⟨F, hF, hbF⟩ := exists_finSub_of_isIntegralElem R M n U b hU hb
  haveI : IsIntegral M.S := M.integral
  haveI : IsDominant M.gp := M.dominant
  obtain ⟨S', h, gp', hgp, hfin, hint, hdom, hsec⟩ := GlobalTheory.T.exists_finite_normalization_integral_sections M.gp F hF
  haveI := M.proper
  let M' : Modif R :=
    { S := S', π := h ≫ M.π, proper := inferInstance, integral := hint, gp := gp',
      gp_π := by rw [← Category.assoc, hgp, M.gp_π], dominant := hdom }
  exact ⟨M', h, hgp, hfin, rfl, fun m => hsec (U m) (hU m) (b m) (hbF m)⟩
end GlobalTheory.Mum
