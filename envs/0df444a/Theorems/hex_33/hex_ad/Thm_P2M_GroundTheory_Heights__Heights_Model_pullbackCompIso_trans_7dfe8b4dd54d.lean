-- Prove2me | Theorems.hex_33.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Model_pullbackCompIso_trans_7dfe8b4dd54d
-- name    : P2M_GroundTheory_Heights__Heights_Model_pullbackCompIso_trans_7dfe8b4dd54d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T01:14:16.670621+00:00
-- url     : https://prove2.me/theorems/33ad001f-d57d-5ad8-ac48-3d853f892204
-- title:
--   P2 M Ground Theory Heights  Heights Model pullback Comp Iso trans 7dfe8b4dd54d: P2 M Ground Theory Heights  Heights Model pullback Comp Iso trans 7dfe8b4dd54d
-- statement:
--   The P2 M Ground Theory Heights  Heights Model pullback Comp Iso trans 7dfe8b4dd54d construction uses the P2 M Ground Theory Heights  Heights Model pullback Comp Iso trans 7dfe8b4dd54d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PSpreadHom.lean#L19-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PSpreadHom.lean#L19-L41

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_cc.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHom
import Definitions.hex_75.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadNbhd
import Definitions.hex_11.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHomNbhd
import Definitions.hex_fd.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsInvOpenInsideRat
import Definitions.hex_7c.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
variable {S T Y Z : Scheme.{0}}

theorem P2M_GroundTheory_Heights__Heights_Model_pullbackCompIso_trans_7dfe8b4dd54d {g₁ : S ⟶ T} {g₂ : T ⟶ Y} {h : Y ⟶ Z} {k₂ : T ⟶ Z} {k : S ⟶ Z}
    {g : S ⟶ Y} (e₂ : g₂ ≫ h = k₂) (e₁ : g₁ ≫ k₂ = k) (eg : g₁ ≫ g₂ = g) (e : g ≫ h = k)
    (M : Z.Modules) :
    (pullbackCompIso e₁ (Iso.refl _)).hom ≫
      (Scheme.Modules.pullback g₁).map
        (pullbackCompIso e₂ (Iso.refl ((Scheme.Modules.pullback h).obj M))).hom ≫
        (Scheme.Modules.pullbackComp g₁ g₂).hom.app _ ≫ (Scheme.Modules.pullbackCongr eg).hom.app _ =
      (pullbackCompIso e (Iso.refl _)).hom := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Model».«pullbackCompIso_trans» := P2M_GroundTheory_Heights__Heights_Model_pullbackCompIso_trans_7dfe8b4dd54d
