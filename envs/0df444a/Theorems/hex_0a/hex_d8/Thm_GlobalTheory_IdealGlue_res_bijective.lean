-- Prove2me | Theorems.hex_0a.hex_d8.Thm_GlobalTheory_IdealGlue_res_bijective
-- name    : GlobalTheory.IdealGlue.res_bijective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:13:52.411821+00:00
-- url     : https://prove2.me/theorems/0ad85113-007c-4d89-89a4-adce287d8c40
-- title:
--   Ideal Glue: res bijective
-- statement:
--   The Ideal Glue construction uses the res bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealSheafGlueOfOpenImmersions.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealSheafGlueOfOpenImmersions.lean#L8-L13

import Mathlib
import Definitions.hex_3d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafGlueOfOpenImmersions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
open GlobalTheory GlobalTheory.IdealGlue

theorem GlobalTheory.IdealGlue.res_bijective {X : Scheme.{u}} {U V : X.Opens} (h : U ≤ V) (e : U = V) :
    Function.Bijective (X.presheaf.map (homOfLE h).op).hom := by sorry
