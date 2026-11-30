-- Prove2me | solution 1 for MatchingLogic.Pattern.IsCaptureAvoidingSubst.denote
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:25:57.744394+00:00
-- url     : https://prove2.me/submissions/7ca6ef97-8733-4473-b011-348ad03e4b7e

module
public import Definitions.hex_ef.hex_a4.Def_LeanPool_MatchingLogic_EntryIII_Fresh
public import Definitions.hex_17.hex_93.Def_LeanPool_MatchingLogic_ProofSystem
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Definitions.hex_69.hex_72.Def_LeanPool_MatchingLogic_EntryIII_Alpha
public import Definitions.hex_d7.hex_0d.Def_LeanPool_MatchingLogic_EntryIII_LocalTheory
public import Definitions.hex_b2.hex_3f.Def_LeanPool_MatchingLogic_Soundness
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Definitions.hex_f2.hex_f7.Def_LeanPool_MatchingLogic_EntryIII_CaptureAvoiding
public import Theorems.hex_a6.hex_39.Thm_MatchingLogic_Pattern_AlphaEq_symm
public import Theorems.hex_b9.hex_96.Thm_MatchingLogic_Pattern_AlphaEq_denote_eq
public import Theorems.hex_99.hex_87.Thm_MatchingLogic_Model_denote_substVar_of_captureFree


set_option autoImplicit true
@[expose] public section
public section
open MatchingLogic
variable {S : Signature}
open MatchingLogic.Pattern
namespace MatchingLogic.Pattern
namespace IsCaptureAvoidingSubst
theorem _root_.solution {x y : Nat} {p q : Pattern S Nat}
    (h : IsCaptureAvoidingSubst x y p q) (M : Model S)
    (rho : Nat → M.carrier) :
    M.denote rho q = M.denote (Function.update rho x (rho y)) p := by
  rcases h with ⟨p', halpha, hcf, rfl⟩
  rw [M.denote_substVar_of_captureFree rho hcf]
  exact halpha.denote_eq M _ |>.symm
end IsCaptureAvoidingSubst
end MatchingLogic.Pattern
