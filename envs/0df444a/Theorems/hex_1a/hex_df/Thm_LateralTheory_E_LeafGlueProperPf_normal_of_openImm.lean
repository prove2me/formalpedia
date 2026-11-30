-- Prove2me | Theorems.hex_1a.hex_df.Thm_LateralTheory_E_LeafGlueProperPf_normal_of_openImm
-- name    : LateralTheory.E.LeafGlueProperPf.normal_of_openImm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:13:30.792439+00:00
-- url     : https://prove2.me/theorems/1adf9fe9-e1a2-5c37-abf6-e03b3d369947
-- title:
--   Leaf Glue Proper Pf: normal of open Imm
-- statement:
--   The Leaf Glue Proper Pf construction uses the normal of open Imm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueProperPf.lean#L84-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueProperPf.lean#L84-L86

import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
import Definitions.hex_0a.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueProperPf

theorem LateralTheory.E.LeafGlueProperPf.normal_of_openImm {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f] (x : X)
    (h : IsIntegrallyClosed (X.presheaf.stalk x)) : IsIntegrallyClosed (Y.presheaf.stalk (f.base x)) := by sorry
