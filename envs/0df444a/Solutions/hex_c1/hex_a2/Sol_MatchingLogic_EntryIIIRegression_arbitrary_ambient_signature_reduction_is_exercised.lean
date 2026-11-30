-- Prove2me | solution 1 for MatchingLogic.EntryIIIRegression.arbitrary_ambient_signature_reduction_is_exercised
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:48:48.324093+00:00
-- url     : https://prove2.me/submissions/ffdadcd7-1e74-4870-a907-286a111f4402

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
public import Theorems.hex_49.hex_b6.Thm_MatchingLogic_finiteLocalModelExistence
public import Theorems.hex_70.hex_a8.Thm_MatchingLogic_strongLocalCompleteness_nat


set_option autoImplicit true
@[expose] public section
public section
open MatchingLogic MatchingLogic.EntryIIIRegression
open Set
attribute [local instance] MatchingLogic.EntryIIIRegression.instEncodableAuditSym
attribute [local instance] MatchingLogic.EntryIIIRegression.auditPatternCountable
namespace MatchingLogic.EntryIIIRegression
theorem _root_.solution :
    FiniteLocalModelExistence HugeSig Nat ∧
      StrongLocalCompleteness HugeSig Nat :=
  ⟨finiteLocalModelExistence, strongLocalCompleteness_nat⟩
end MatchingLogic.EntryIIIRegression
