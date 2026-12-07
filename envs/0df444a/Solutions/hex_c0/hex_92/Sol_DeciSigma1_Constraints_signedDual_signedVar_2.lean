-- Prove2me | solution 2 for DeciSigma1.Constraints.signedDual_signedVar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:52:38.047934+00:00
-- url     : https://prove2.me/submissions/1d39fc7e-f351-4e36-96bb-abb119a4607a

module
public import Definitions.hex_f0.hex_65.Def_LeanPool_DeciSigma1_Constraints_Basic
public import Mathlib.Tactic.Bound.Init
public import Definitions.hex_ef.hex_57.Def_LeanPool_DeciSigma1_Constraints_Signed
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Constraints
open DeciSigma1.Constraints.Covariant DeciSigma1.Semantics
variable {n : ℕ} {V : Type*}
theorem solution (A : (V × Bool) → Semantics.Tree n) (u : V) (p : Bool) :
    Signed.dual A (signedVar u p) = Tree.dual (A (signedVar u (!p))) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
