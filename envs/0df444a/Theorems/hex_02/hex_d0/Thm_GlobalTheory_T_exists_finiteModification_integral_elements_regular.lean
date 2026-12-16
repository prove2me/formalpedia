-- Prove2me | Theorems.hex_02.hex_d0.Thm_GlobalTheory_T_exists_finiteModification_integral_elements_regular
-- name    : GlobalTheory.T.exists_finiteModification_integral_elements_regular
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:14:01.167542+00:00
-- url     : https://prove2.me/theorems/02d0bebf-cf81-5408-84c4-526bead61ee8
-- title:
--   T: exists finite Modification integral elements regular
-- statement:
--   The T construction uses the exists finite Modification integral elements regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteModificationIntegralElementsRegularStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteModificationIntegralElementsRegularStatement.lean#L11-L12

import Mathlib
import Definitions.hex_d8.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteModificationIntegralElementsRegular
import Definitions.hex_5f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LePreimageOfCompEq
import Definitions.hex_9d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteModificationIntegralElementsRegularStatement
import Theorems.hex_90.hex_83.Thm_GlobalTheory_Mum_le_preimage_of_comp_eq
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_finiteModification_integral_elements_regular : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (M : Modif R) (n : ℕ) (U : Fin n → M.S.Opens) (b : ∀ m, Γ(Sp (FractionRing R), M.gp ⁻¹ᵁ U m)), (∀ m, IsAffineOpen (U m)) → (∀ m, (M.gp.app (U m)).hom.IsIntegralElem (b m)) → ∃ (M' : Modif R) (h : M'.S ⟶ M.S) (hgp : M'.gp ≫ h = M.gp), IsFinite h ∧ h ≫ M.π = M'.π ∧ ∀ m, ∃ c : Γ(M'.S, h ⁻¹ᵁ U m), (M'.gp.appLE (h ⁻¹ᵁ U m) (M.gp ⁻¹ᵁ U m) (le_preimage_of_comp_eq M.gp M'.gp h hgp (U m))).hom c = b m := by sorry
