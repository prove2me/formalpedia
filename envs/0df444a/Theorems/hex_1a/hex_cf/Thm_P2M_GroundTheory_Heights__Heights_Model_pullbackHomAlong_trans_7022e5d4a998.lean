-- Prove2me | Theorems.hex_1a.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_Model_pullbackHomAlong_trans_7022e5d4a998
-- name    : P2M_GroundTheory_Heights__Heights_Model_pullbackHomAlong_trans_7022e5d4a998
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T01:14:14.194155+00:00
-- url     : https://prove2.me/theorems/1acf1b39-f741-513f-9c22-ccddb816e8e7
-- title:
--   P2 M Ground Theory Heights  Heights Model pullback Hom Along trans 7022e5d4a998: P2 M Ground Theory Heights  Heights Model pullback Hom Along trans 7022e5d4a998
-- statement:
--   The P2 M Ground Theory Heights  Heights Model pullback Hom Along trans 7022e5d4a998 construction uses the P2 M Ground Theory Heights  Heights Model pullback Hom Along trans 7022e5d4a998 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PSpreadHom.lean#L43-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PSpreadHom.lean#L43-L68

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

theorem P2M_GroundTheory_Heights__Heights_Model_pullbackHomAlong_trans_7022e5d4a998 {g₁ : S ⟶ T} {g₂ : T ⟶ Y} {h : Y ⟶ Z} {k₂ : T ⟶ Z} {k : S ⟶ Z}
    {g : S ⟶ Y} (e₂ : g₂ ≫ h = k₂) (e₁ : g₁ ≫ k₂ = k) (eg : g₁ ≫ g₂ = g) (e : g ≫ h = k)
    {F G : Z.Modules}
    (ψ : (Scheme.Modules.pullback h).obj F ⟶ (Scheme.Modules.pullback h).obj G) :
    pullbackHomAlong e₁ (pullbackHomAlong e₂ ψ) = pullbackHomAlong e ψ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Model».«pullbackHomAlong_trans» := P2M_GroundTheory_Heights__Heights_Model_pullbackHomAlong_trans_7022e5d4a998
