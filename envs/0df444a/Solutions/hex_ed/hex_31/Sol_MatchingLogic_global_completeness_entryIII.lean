-- Prove2me | solution 1 for MatchingLogic.global_completeness_entryIII
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:50:25.880068+00:00
-- url     : https://prove2.me/submissions/82a743f6-1f29-46ab-876f-c9419ecbc131

module
public import Definitions.hex_62.hex_e7.Def_LeanPool_MatchingLogic_EntryIII_Countertheory
public import Mathlib.Logic.Denumerable
public import Definitions.hex_95.hex_f4.Def_LeanPool_MatchingLogic_EntryIII_CanonicalConstruction
public import Definitions.hex_ba.hex_ab.Def_LeanPool_MatchingLogic_EntryIII_ModelExistence
public import Definitions.hex_b0.hex_62.Def_LeanPool_MatchingLogic_EntryIII_Renaming
public import Definitions.hex_34.hex_86.Def_LeanPool_MatchingLogic_EntryIII_SignatureReduction
public import Definitions.hex_69.hex_7a.Def_LeanPool_MatchingLogic_EntryPoints
public import Mathlib.Tactic.Bound.Init
public import Definitions.hex_b1.hex_ab.Def_LeanPool_MatchingLogic_EntryIII_Conclusion
public import Theorems.hex_f0.hex_d9.Thm_MatchingLogic_strongLocalCompleteness
public import Theorems.hex_e6.hex_a4.Thm_MatchingLogic_global_completeness_of_localCompleteness


set_option autoImplicit true
@[expose] public section
public section
open MatchingLogic
variable {S : Signature}
namespace MatchingLogic
theorem _root_.solution {Var : Type}
    [DecidableEq Var] [Denumerable Var]
    {Gamma : Set (Pattern S Var)} {phi : Pattern S Var}
    (hGamma : ∀ gamma ∈ Gamma, Closed gamma) (hphi : Closed phi) :
    GlobalCons Gamma phi ↔ Provable Gamma phi :=
  global_completeness_of_localCompleteness strongLocalCompleteness hGamma hphi
end MatchingLogic
