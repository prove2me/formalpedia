-- Prove2me | Theorems.hex_0e.hex_77.Thm_P2M_UpperTheory_TNZ_Grp_Subquotient__wellFoundedLT_of_finiteLength_89ecc080631a
-- name    : P2M_UpperTheory_TNZ_Grp_Subquotient__wellFoundedLT_of_finiteLength_89ecc080631a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T11:47:03.77454+00:00
-- url     : https://prove2.me/theorems/0e77e77d-6573-5209-983b-7bc6a309bf1a
-- title:
--   P2 M Upper Theory TNZ Grp Subquotient  well Founded LT of finite Length 89ecc080631a: P2 M Upper Theory TNZ Grp Subquotient  well Founded LT of finite Length 89ecc080631a
-- statement:
--   The P2 M Upper Theory TNZ Grp Subquotient  well Founded LT of finite Length 89ecc080631a construction uses the P2 M Upper Theory TNZ Grp Subquotient  well Founded LT of finite Length 89ecc080631a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Subquotient2.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Subquotient2.lean#L20-L24

import Definitions.hex_ec.hex_7b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CJDefs
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_56.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Subquotient2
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

theorem P2M_UpperTheory_TNZ_Grp_Subquotient__wellFoundedLT_of_finiteLength_89ecc080631a {ρ : Representation F H V} (h : HasFiniteLength ρ) :
    WellFoundedLT (Subrepresentation ρ) := by sorry

alias «UpperTheory».«TNZ».«Grp».«Subquotient₂».«wellFoundedLT_of_finiteLength» := P2M_UpperTheory_TNZ_Grp_Subquotient__wellFoundedLT_of_finiteLength_89ecc080631a
