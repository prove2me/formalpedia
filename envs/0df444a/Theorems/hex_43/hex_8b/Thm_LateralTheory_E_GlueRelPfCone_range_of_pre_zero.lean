-- Prove2me | Theorems.hex_43.hex_8b.Thm_LateralTheory_E_GlueRelPfCone_range_of_pre_zero
-- name    : LateralTheory.E.GlueRelPfCone.range_of_pre_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:52:28.823961+00:00
-- url     : https://prove2.me/theorems/438b1dec-80d0-5e88-b077-e5475d4d5797
-- title:
--   Glue Rel Pf Cone: range of pre zero
-- statement:
--   The Glue Rel Pf Cone construction uses the range of pre zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GlueRelPfCone.lean#L19-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GlueRelPfCone.lean#L19-L42

import Definitions.hex_ae.hex_41.Def_Development_EtaleCohomology_EtaleSheaves_GlueRelPf
import Definitions.hex_78.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_GlueRelPfCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC CochainComplex.HomComplex CochainComplex
open LateralTheory LateralTheory.E LateralTheory.E.GlueRelPfCone

theorem LateralTheory.E.GlueRelPfCone.range_of_pre_zero (R : Type) [CommRing R] {K L : Cx R} (φ : K ⟶ L) (F : Shv R) (m : ℤ) (x : HK R K F m)
    (hx : HK.pre R (mappingCone.fst φ) F m (m + 1) (add_comm 1 m) x = 0) : x ∈ Set.range (HK.pull R φ F m) := by sorry
