-- Prove2me | Theorems.hex_3d.hex_48.Thm_LateralTheory_E_LeafProjModelPf_leafImageIntegral
-- name    : LateralTheory.E.LeafProjModelPf.leafImageIntegral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:50:29.89913+00:00
-- url     : https://prove2.me/theorems/3d48410c-8f12-540c-9b2b-951e6c4f31b0
-- title:
--   Leaf Proj Model Pf: leaf Image Integral
-- statement:
--   The Leaf Proj Model Pf construction uses the leaf Image Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafProjModelPf.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafProjModelPf.lean#L36-L40

import Definitions.hex_21.hex_8e.Def_Development_EtaleCohomology_EtaleSheaves_LeafCloseBCut
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_b3.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjModelPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open LateralTheory LateralTheory.E LateralTheory.E.LeafProjModelPf

theorem LateralTheory.E.LeafProjModelPf.leafImageIntegral {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f] (hX : IsIntegral X) :
    IsIntegral f.image := by sorry
