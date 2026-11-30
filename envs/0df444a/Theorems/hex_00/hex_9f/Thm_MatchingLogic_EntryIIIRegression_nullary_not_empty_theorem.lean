-- Prove2me | Theorems.hex_00.hex_9f.Thm_MatchingLogic_EntryIIIRegression_nullary_not_empty_theorem
-- name    : MatchingLogic.EntryIIIRegression.nullary_not_empty_theorem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T07:43:10.348141+00:00
-- url     : https://prove2.me/theorems/009fd6db-979b-439e-a2ee-aa1c1d32e7ae
-- title:
--   Entry IIIRegression: nullary not empty theorem
-- statement:
--   A closed constant pattern with singleton denotation is not theoremhood.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/MatchingLogic/EntryIII/Regression.lean#L130-L139
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/MatchingLogic/EntryIII/Regression.lean#L130-L139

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

theorem MatchingLogic.EntryIIIRegression.nullary_not_empty_theorem :
    ¬ Provable (∅ : Set (Pattern AuditSig Nat)) nullaryPattern := by sorry
