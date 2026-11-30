-- Prove2me | solution 1 for DirichletTransform.TwoVariable.regCarlsonLContinued_pair_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:00:33.627775+00:00
-- url     : https://prove2.me/submissions/c72925a9-abe9-4529-9e6d-178bd7c93f76

module
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
public import Definitions.hex_e6.hex_00.Def_Carlson_TwoVariable_ParameterSymmetry
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_9c.hex_c7.Def_Carlson_TwoVariable_LQuadratic
public import Theorems.hex_8c.hex_07.Thm_DirichletTransform_TwoVariable_hasDerivAt_regEqualRContinued_L
public import Theorems.hex_5b.hex_50.Thm_DirichletTransform_TwoVariable_IsRegEqualRContinuation_unique
public import Theorems.hex_64.hex_d8.Thm_DirichletTransform_TwoVariable_regCarlsonRContinued_pair_eq
public import Theorems.hex_45.hex_a6.Thm_DirichletTransform_hasDerivAt_regCarlsonRContinued_L


set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (t β x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    regCarlsonLContinued t (pair x y) hz (pair β β) =
      quadraticGammaRatio β * regEqualLContinued t x y hz β := by
  have heq : (fun s => regCarlsonRContinued s (pair x y) hz (pair β β)) =
      (fun s => quadraticGammaRatio β * regEqualRContinued s x y hz β) :=
    funext fun s => regCarlsonRContinued_pair_eq s β x y hz
  have h := (hasDerivAt_regCarlsonRContinued_L t (pair β β) hz)
  rw [heq] at h
  exact h.unique ((hasDerivAt_regEqualRContinued_L t β x y hz).const_mul _)
end DirichletTransform.TwoVariable
