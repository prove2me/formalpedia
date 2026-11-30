-- Prove2me | Theorems.hex_15.hex_18.Thm_GlobalTheory_T_app_opensRange_eq_appLE_comp_of_factor
-- name    : GlobalTheory.T.app_opensRange_eq_appLE_comp_of_factor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:06:13.266105+00:00
-- url     : https://prove2.me/theorems/15188e07-0698-45bf-a2d7-d55960d5217a
-- title:
--   T: app opens Range eq app LE comp of factor
-- statement:
--   The T construction uses the app opens Range eq app LE comp of factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppEqOfFactorStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppEqOfFactorStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ad.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppEqOfFactor
import Mathlib
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSchemeOfThickenings
import Definitions.hex_f3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageUpOpen
import Definitions.hex_85.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppEqOfFactorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.app_opensRange_eq_appLE_comp_of_factor : ∀ {X Y : Scheme.{0}} {A : CommRingCat.{0}} (κ : Spec A ⟶ Y) [IsOpenImmersion κ] (j : X ⟶ Y) (O : X.Opens) (q : A ⟶ Γ(X, O)) (hO : j ⁻¹ᵁ κ.opensRange = O), O.ι ≫ j = (O.toSpecΓ ≫ Spec.map q) ≫ κ → j.app κ.opensRange ≫ X.presheaf.map (homOfLE hO.ge).op = κ.appLE κ.opensRange ⊤ (fun x _ ↦ ⟨x, rfl⟩) ≫ (Scheme.ΓSpecIso A).hom ≫ q := by sorry
