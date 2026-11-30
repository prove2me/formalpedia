-- Prove2me | solution 1 for MatchingLogic.Provable.captureAvoidingExQuant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:29:15.034551+00:00
-- url     : https://prove2.me/submissions/8dcebf22-fd25-4b47-92f1-b13c49cc29b3

module
public import Definitions.hex_ef.hex_a4.Def_LeanPool_MatchingLogic_EntryIII_Fresh
public import Definitions.hex_17.hex_93.Def_LeanPool_MatchingLogic_ProofSystem
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Definitions.hex_69.hex_72.Def_LeanPool_MatchingLogic_EntryIII_Alpha
public import Definitions.hex_d7.hex_0d.Def_LeanPool_MatchingLogic_EntryIII_LocalTheory
public import Definitions.hex_b2.hex_3f.Def_LeanPool_MatchingLogic_Soundness
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Definitions.hex_f2.hex_f7.Def_LeanPool_MatchingLogic_EntryIII_CaptureAvoiding
public import Theorems.hex_6b.hex_3f.Thm_MatchingLogic_Pattern_avoidBinder_avoids
public import Theorems.hex_6b.hex_7d.Thm_MatchingLogic_Pattern_AvoidsBinder_captureFree
public import Theorems.hex_15.hex_c1.Thm_MatchingLogic_Pattern_avoidBinder_alphaEq
public import Theorems.hex_52.hex_bd.Thm_MatchingLogic_Provable_imp_trans


set_option autoImplicit true
@[expose] public section
public section
open MatchingLogic
variable {S : Signature}
namespace MatchingLogic
namespace Provable
theorem _root_.solution {Gamma : Set (Pattern S Nat)}
    (x y : Nat) (p : Pattern S Nat) :
    Provable Gamma (.imp (Pattern.captureAvoidingSubst x y p) (.ex x p)) := by
  have hcf := (Pattern.avoidBinder_avoids y p).captureFree (x := x)
  have hraw : Provable Gamma
      (.imp (substVar x y (Pattern.avoidBinder y p))
        (.ex x (Pattern.avoidBinder y p))) := .exQuant hcf
  have halpha := Pattern.AlphaEq.ex x (Pattern.avoidBinder_alphaEq y p)
  exact hraw.imp_trans (halpha.backward Gamma)
end Provable
end MatchingLogic
