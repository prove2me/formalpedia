-- Prove2me | Theorems.hex_15.hex_3c.Thm_P2M_UpperTheory_TNZ_Grp_Subquotient__exists_covBy_4ac1718fbe48
-- name    : P2M_UpperTheory_TNZ_Grp_Subquotient__exists_covBy_4ac1718fbe48
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T11:43:32.429653+00:00
-- url     : https://prove2.me/theorems/153c285a-5a32-5a36-9c4a-a4a1efe99781
-- title:
--   P2 M Upper Theory TNZ Grp Subquotient  exists cov By 4ac1718fbe48: P2 M Upper Theory TNZ Grp Subquotient  exists cov By 4ac1718fbe48
-- statement:
--   The P2 M Upper Theory TNZ Grp Subquotient  exists cov By 4ac1718fbe48 construction uses the P2 M Upper Theory TNZ Grp Subquotient  exists cov By 4ac1718fbe48 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Subquotient2.lean#L26-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Subquotient2.lean#L26-L39

import Definitions.hex_ec.hex_7b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CJDefs
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_56.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Subquotient2
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.Subquotient₂
variable {F H V : Type} [Field F] [Group H] [AddCommGroup V] [Module F V]

theorem P2M_UpperTheory_TNZ_Grp_Subquotient__exists_covBy_4ac1718fbe48 {ρ : Representation F H V} (h : HasFiniteLength ρ) {y : V} (hy : y ≠ 0) :
    ∃ S T : Subrepresentation ρ, T ⋖ S ∧ y ∈ S.toSubmodule ∧ y ∉ T.toSubmodule := by sorry

alias «UpperTheory».«TNZ».«Grp».«Subquotient₂».«exists_covBy» := P2M_UpperTheory_TNZ_Grp_Subquotient__exists_covBy_4ac1718fbe48
