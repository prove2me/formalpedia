-- Prove2me | Theorems.hex_3e.hex_d0.Thm_MatchingLogic_EntryIIIRegression_unary_has_semantic_point
-- name    : MatchingLogic.EntryIIIRegression.unary_has_semantic_point
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T07:42:07.093387+00:00
-- url     : https://prove2.me/theorems/3ed0f373-c5e7-4b34-887d-4113f44e9027
-- title:
--   Entry IIIRegression: unary has semantic point
-- statement:
--   The Entry IIIRegression construction uses the unary has semantic point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/MatchingLogic/EntryIII/Regression.lean#L187-L194
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/MatchingLogic/EntryIII/Regression.lean#L187-L194

module
public import Definitions.hex_64.hex_31.Def_LeanPool_MatchingLogic_EntryIII_Completion
public import Definitions.hex_62.hex_e7.Def_LeanPool_MatchingLogic_EntryIII_Countertheory
public import Mathlib.Logic.Equiv.List
public import Definitions.hex_95.hex_f4.Def_LeanPool_MatchingLogic_EntryIII_CanonicalConstruction
public import Definitions.hex_b1.hex_ab.Def_LeanPool_MatchingLogic_EntryIII_Conclusion
public import Definitions.hex_6c.hex_d6.Def_LeanPool_MatchingLogic_EntryIII_SignatureRestriction
public import Definitions.hex_b2.hex_3f.Def_LeanPool_MatchingLogic_Soundness
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Order.Nat
public import Definitions.hex_f4.hex_ca.Def_LeanPool_MatchingLogic_EntryIII_Regression
set_option autoImplicit true
@[expose] public section
public section
open MatchingLogic MatchingLogic.EntryIIIRegression
open Set

theorem MatchingLogic.EntryIIIRegression.unary_has_semantic_point :
    false ∈ auditModel.denoteSet auditRho
      ({unaryPattern} : Set (Pattern AuditSig Nat)) := by sorry
