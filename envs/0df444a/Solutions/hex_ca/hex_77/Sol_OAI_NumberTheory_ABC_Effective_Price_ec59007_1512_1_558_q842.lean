-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_558_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:38:22.312286+00:00
-- url     : https://prove2.me/submissions/2f0397a6-8aa7-47dd-9452-1910398b6f19

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_6c.hex_03.Def_OAIQ842AE014
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_32.hex_8b.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4102_q842
import Theorems.hex_fc.hex_ef.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4866_q842
import Theorems.hex_27.hex_61.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4870_q842
import Theorems.hex_46.hex_5e.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4892_q842
import Theorems.hex_98.hex_d2.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4911_q842
import Theorems.hex_44.hex_5e.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4922_q842
import Theorems.hex_4e.hex_5a.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4929_q842
import Theorems.hex_e3.hex_94.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4932_q842
import Theorems.hex_01.hex_63.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_951_1_4938_q842
import Theorems.hex_1f.hex_d7.Thm_OAI_NumberTheory_ABC_Scale_N_pos_q842
import Theorems.hex_93.hex_6d.Thm_OAI_NumberTheory_ABC_Scale_mstar_pos_q842
import Theorems.hex_32.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natEq_q842
import Theorems.hex_ce.hex_bc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt_q842
import Theorems.hex_e8.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_q842
import Theorems.hex_4a.hex_ed.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_add_q842
import Theorems.hex_71.hex_8a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist_q842
import Theorems.hex_2c.hex_36.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_scale_q842
import Theorems.hex_fa.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_q842
import Theorems.hex_d0.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_fd.hex_50.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_q842
import Theorems.hex_1f.hex_24.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_q842
import Theorems.hex_b9.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_q842
import Theorems.hex_c9.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_q842
import Theorems.hex_7b.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_q842
import Theorems.hex_38.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_negM_q842
import Theorems.hex_e5.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_q842
import Theorems.hex_fc.hex_ff.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_q842
import Theorems.hex_7a.hex_15.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_q842
import Theorems.hex_b3.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_q842
import Theorems.hex_65.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_q842
import Theorems.hex_5c.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_q842
import Theorems.hex_a4.hex_f8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_q842
import Theorems.hex_52.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_q842
import Theorems.hex_d2.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_q842
import Theorems.hex_af.hex_69.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_q842
import Theorems.hex_a4.hex_02.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_q842
import Theorems.hex_c4.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_q842
import Theorems.hex_b1.hex_5b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_q842
import Theorems.hex_5c.hex_ee.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_q842
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_85.hex_e0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_72.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear_q842
import Theorems.hex_4e.hex_eb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_de.hex_35.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_20.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_pow_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_77.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842
import Theorems.hex_21.hex_9a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_skipGuard_q842

section
-- module Solutions.OAIQ842AE.ABC_ScaleBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic bounds for scale parameters
-/

section
namespace OAI.NumberTheory.ABC.Scale

variable (σ : Scale)

instance instNeZeroNatMstar : NeZero σ.mstar := ⟨σ.mstar_pos_q842.ne'⟩
instance instNeZeroNatN_1 : NeZero σ.N := ⟨σ.N_pos_q842.ne'⟩

end OAI.NumberTheory.ABC.Scale
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Scl_Generate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generating the log-linear diagram for `scl`

Given real comparisons, introduce LP variables for real expressions occurring
in them and for auxiliary expressions including logarithms. Add guarded
linear constraints (rules) by applying theorems about supported operations.

* `Gen.M`: builder monad. Intern real expressions as variables. Some light
  head normalization by *definitional* equality. Otherwise syntactic,
  except that definitional equality is also tried on apparent matches up to
  implicit/proof arguments.
* `lemmaAt`: apply rule theorem(s) based on the syntax. We assume standard
  instances, numerals etc. Proof checking up to Lean as usual.
* `visit`: emit rules based on the syntax, which can introduce more terms.
  E.g., a product will generally introduce logs — important for cancellation
  across inequalities with common factors. `close`: breadth-first expansion.
* Numerical coefficients: recognize some syntax trees as syntactically
  evaluating to rational numbers and shortcut this expansion (for speed
  and simplicity). In particular, multiplying by the coefficient gives
  a linear equation, recorded without conditions or auxiliary quantities.
  Preserve the log aspect too, with approximation of logs of constants.
* `deepen`: heuristically add more logs, increasing coverage where log
  cuts could help.
* `Monomial`: short AC product keys with proofs.
* `Expand`:
  * lift "rewrites" such as x = y + z (a rule on linear terms, possibly
    guarded) to products: from a product involving x add the corresponding
    products involving y and z, and a rule by distributivity. Don't go
    for full expansion; do some of it when it seems affordable.
  * create explicit "gap" terms (`gapsFor`), especially for asymptotics
    with exponents known strictly ordered. E.g., with a < b, this can
    help show that b log x beats a log x by a lot.
-/


/-!
# Distributivity

The diagram already supports scale-separated inequalities through
logs even without using distributivity explicitly. Here we target
tighter ones and exact cancellation, by lifting linear relations
to products. A particularly important case: the law of exponents
`L(x^(a+b)) = (a+b)*Lx = a*Lx + b*Lx`.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Monomial

section

namespace Proof

theorem rfl' (x : ℝ) : x = x := rfl

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Price_Budget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Price
open ABC
open Real (log)

variable (p : Params)

private theorem ec59007_541_1_369 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313

private theorem ec59007_541_1_372 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313

private theorem ec59007_541_1_374 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313

private theorem ec59007_541_1_375 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 ec59007_541_1_66 ec59007_541_1_313 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313

private theorem ec59007_541_1_379 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_370 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_370 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_541_1_370

private theorem ec59007_541_1_381 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_370 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_541_1_370

private theorem ec59007_541_1_382 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_541_1_370

private theorem ec59007_541_1_431 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_122 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394

private theorem ec59007_541_1_435 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394

private theorem ec59007_541_1_438 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 ec59007_541_1_122 ec59007_541_1_394 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394

private theorem ec59007_541_1_439 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_122 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394

private theorem ec59007_541_1_440 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_437

private theorem ec59007_541_1_441 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_541_1_437

private theorem ec59007_541_1_442 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_437

private theorem ec59007_541_1_443 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_541_1_437

private theorem ec59007_541_1_444 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_541_1_437

private theorem ec59007_541_1_447 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410

private theorem ec59007_541_1_448 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409

private theorem ec59007_541_1_449 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409

private theorem ec59007_541_1_450 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 ec59007_541_1_67 ec59007_541_1_409 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409

private theorem ec59007_541_1_452 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410

private theorem ec59007_541_1_453 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410

private theorem ec59007_541_1_455 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 ec59007_541_1_73 ec59007_541_1_410 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410

private theorem ec59007_541_1_458 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409

private theorem ec59007_541_1_462 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_460 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_460 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_541_1_460

private theorem ec59007_541_1_463 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_461 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_461 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_541_1_461

private theorem ec59007_541_1_464 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_460 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_460 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_541_1_460

private theorem ec59007_541_1_465 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_541_1_461

private theorem ec59007_541_1_466 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_461 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_541_1_461

private theorem ec59007_541_1_474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_541_1_473 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_541_1_473 p))) (ec59007_541_1_473 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_541_1_473 p)

private theorem ec59007_541_1_493 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_541_1_52) ec59007_541_1_158 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_541_1_52)) (Nat.mul n ec59007_541_1_158) :=
  ec59007_541_1_443 ec59007_541_1_52 ec59007_541_1_158

private theorem ec59007_541_1_565 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 ec59007_541_1_37 ec59007_541_1_240 :=
  ec59007_541_1_369 ec59007_541_1_37 ec59007_541_1_26 ec59007_541_1_240 ec59007_541_1_375

private theorem ec59007_541_1_589 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 ec59007_541_1_74 ec59007_541_1_308 :=
  ec59007_541_1_435 ec59007_541_1_74 ec59007_541_1_25 ec59007_541_1_308 ec59007_541_1_438

private theorem ec59007_541_1_592 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 ec59007_541_1_39 ec59007_541_1_358 :=
  ec59007_541_1_453 ec59007_541_1_39 ec59007_541_1_25 ec59007_541_1_358 ec59007_541_1_455

private theorem ec59007_541_1_593 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 ec59007_541_1_42 ec59007_541_1_239 :=
  ec59007_541_1_449 ec59007_541_1_42 ec59007_541_1_245 ec59007_541_1_239 ec59007_541_1_450

private theorem ec59007_541_1_594 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 ec59007_541_1_18 ec59007_541_1_160 :=
  ec59007_541_1_369 ec59007_541_1_18 ec59007_541_1_27 ec59007_541_1_160 ec59007_541_1_565

private theorem ec59007_541_1_613 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 ec59007_541_1_20 ec59007_541_1_125 :=
  ec59007_541_1_449 ec59007_541_1_20 ec59007_541_1_52 ec59007_541_1_125 ec59007_541_1_593

private theorem ec59007_541_1_614 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 ec59007_541_1_40 ec59007_541_1_242 :=
  ec59007_541_1_435 ec59007_541_1_40 ec59007_541_1_26 ec59007_541_1_242 ec59007_541_1_589

private theorem ec59007_541_1_616 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 ec59007_541_1_0 ec59007_541_1_163 :=
  ec59007_541_1_453 ec59007_541_1_0 ec59007_541_1_245 ec59007_541_1_163 ec59007_541_1_592

private theorem ec59007_541_1_624 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 ec59007_541_1_7 ec59007_541_1_140 :=
  ec59007_541_1_435 ec59007_541_1_7 ec59007_541_1_28 ec59007_541_1_140 ec59007_541_1_614

private theorem ec59007_541_1_629 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_541_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_122 (nat_lit 1)) :=
  ec59007_541_1_439 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_541_1_624

private theorem ec59007_541_1_666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)

private theorem ec59007_541_1_667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)

private theorem ec59007_541_1_668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_307 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)

private theorem ec59007_541_1_670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_307 (ec59007_541_1_665 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)

private theorem ec59007_541_1_676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_541_1_669 p)

private theorem ec59007_541_1_678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_541_1_669 p)

private theorem ec59007_541_1_686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_296 (ec59007_541_1_663 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_296 ec59007_541_1_25 (ec59007_541_1_663 p) (ec59007_541_1_670 p)

private theorem ec59007_541_1_690 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_283 (ec59007_541_1_661 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_283 (ec59007_541_1_29 p) (ec59007_541_1_661 p) (ec59007_541_1_686 p)

private theorem ec59007_541_1_692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_278 (ec59007_541_1_659 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_278 (ec59007_541_1_250 p) (ec59007_541_1_659 p) (ec59007_541_1_690 p)

private theorem ec59007_541_1_696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_258 (ec59007_541_1_642 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_258 (ec59007_541_1_276 p) (ec59007_541_1_642 p) (ec59007_541_1_692 p)

private theorem ec59007_541_1_699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_244 (ec59007_541_1_639 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_244 (ec59007_541_1_248 p) (ec59007_541_1_639 p) (ec59007_541_1_696 p)

private theorem ec59007_541_1_702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_238 (ec59007_541_1_633 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_238 (ec59007_541_1_273 p) (ec59007_541_1_633 p) (ec59007_541_1_699 p)

private theorem ec59007_541_1_705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_226 (ec59007_541_1_627 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_226 (ec59007_541_1_473 p) (ec59007_541_1_627 p) (ec59007_541_1_702 p)

private theorem ec59007_541_1_714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (ec59007_541_1_478 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307 ec59007_541_1_211) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_666 p ec59007_541_1_211 (ec59007_541_1_478 p) (ec59007_541_1_617 p) (ec59007_541_1_705 p)

private theorem ec59007_541_1_716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_211 (ec59007_541_1_617 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_211 (ec59007_541_1_478 p) (ec59007_541_1_617 p) (ec59007_541_1_705 p)

private theorem ec59007_541_1_726 :
    @LT.lt Real Real.instLT ec59007_541_1_95 ec59007_541_1_58 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 (Nat.add ec59007_541_1_349 ec59007_541_1_519) ec59007_541_1_95 ec59007_541_1_58 (Nat.mul (nat_lit 5865) ec59007_541_1_138) (Nat.mul (nat_lit 256) ec59007_541_1_189) (ec59007_541_1_444 ec59007_541_1_52 ec59007_541_1_138 (nat_lit 5865) (ec59007_541_1_431 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_541_1_624)) (ec59007_541_1_443 ec59007_541_1_28 ec59007_541_1_189 (nat_lit 256) (ec59007_541_1_439 ec59007_541_1_7 ec59007_541_1_28 ec59007_541_1_140 ec59007_541_1_614)) (nat_lit 499) ((by decide +kernel)) (ec59007_541_1_440 ec59007_541_1_349 ec59007_541_1_519 Bool.true Bool.true (ec59007_541_1_441 ec59007_541_1_319 Bool.true (nat_lit 12799) (ec59007_541_1_442 ec59007_541_1_85 ec59007_541_1_57 ec59007_541_1_187 ec59007_541_1_234 (ec59007_541_1_493 (nat_lit 69) ec59007_541_1_629) (ec59007_541_1_444 ec59007_541_1_25 ec59007_541_1_223 (nat_lit 100) (ec59007_541_1_431 ec59007_541_1_74 ec59007_541_1_25 ec59007_541_1_308 ec59007_541_1_438)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 (Nat.add ec59007_541_1_274 ec59007_541_1_293) ec59007_541_1_85 ec59007_541_1_57 (Nat.mul (nat_lit 69) ec59007_541_1_120) (Nat.mul (nat_lit 100) ec59007_541_1_181) (ec59007_541_1_462 ec59007_541_1_52 ec59007_541_1_120 (nat_lit 69) (ec59007_541_1_452 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_541_1_616)) (ec59007_541_1_464 ec59007_541_1_25 ec59007_541_1_181 (nat_lit 100) (ec59007_541_1_447 ec59007_541_1_39 ec59007_541_1_25 ec59007_541_1_358 ec59007_541_1_455)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_460 ec59007_541_1_274 ec59007_541_1_293 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_460 ec59007_541_1_85 ec59007_541_1_254 ec59007_541_1_162 ec59007_541_1_194 (ec59007_541_1_464 ec59007_541_1_52 ec59007_541_1_124 (nat_lit 69) (ec59007_541_1_447 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_541_1_616)) (ec59007_541_1_462 ec59007_541_1_245 ec59007_541_1_159 (nat_lit 100) (ec59007_541_1_452 ec59007_541_1_0 ec59007_541_1_245 ec59007_541_1_163 ec59007_541_1_592)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_541_1_460 ec59007_541_1_281 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_541_1_460 ec59007_541_1_245 ec59007_541_1_25 ec59007_541_1_156 ec59007_541_1_192 (ec59007_541_1_447 ec59007_541_1_0 ec59007_541_1_245 ec59007_541_1_163 ec59007_541_1_592) (ec59007_541_1_452 ec59007_541_1_39 ec59007_541_1_25 ec59007_541_1_358 ec59007_541_1_455) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec59007_541_1_440 ec59007_541_1_332 ec59007_541_1_422 Bool.true Bool.false (ec59007_541_1_441 ec59007_541_1_309 Bool.true (nat_lit 99) (ec59007_541_1_442 ec59007_541_1_96 ec59007_541_1_62 ec59007_541_1_199 ec59007_541_1_221 (ec59007_541_1_493 (nat_lit 20493) ec59007_541_1_629) (ec59007_541_1_444 ec59007_541_1_26 ec59007_541_1_210 (nat_lit 1280) (ec59007_541_1_431 ec59007_541_1_40 ec59007_541_1_26 ec59007_541_1_242 ec59007_541_1_589)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 (Nat.add ec59007_541_1_294 ec59007_541_1_301) ec59007_541_1_96 ec59007_541_1_62 (Nat.mul (nat_lit 20493) ec59007_541_1_105) (Nat.mul (nat_lit 1280) ec59007_541_1_198) (ec59007_541_1_381 ec59007_541_1_52 ec59007_541_1_105 (nat_lit 20493) (ec59007_541_1_374 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_541_1_594)) (ec59007_541_1_382 ec59007_541_1_26 ec59007_541_1_198 (nat_lit 1280) (ec59007_541_1_372 ec59007_541_1_37 ec59007_541_1_26 ec59007_541_1_240 ec59007_541_1_375)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_370 ec59007_541_1_294 ec59007_541_1_301 Bool.true Bool.false (ec59007_541_1_379 ec59007_541_1_279 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_370 ec59007_541_1_96 ec59007_541_1_53 ec59007_541_1_147 ec59007_541_1_197 (ec59007_541_1_382 ec59007_541_1_52 ec59007_541_1_108 (nat_lit 20493) (ec59007_541_1_372 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_541_1_594)) (ec59007_541_1_381 ec59007_541_1_27 ec59007_541_1_151 (nat_lit 12800) (ec59007_541_1_374 ec59007_541_1_18 ec59007_541_1_27 ec59007_541_1_160 ec59007_541_1_565)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 (Nat.add ec59007_541_1_317 ec59007_541_1_304) ec59007_541_1_96 ec59007_541_1_53 (Nat.mul (nat_lit 20493) ec59007_541_1_157) (Nat.mul (nat_lit 12800) ec59007_541_1_130) (ec59007_541_1_466 ec59007_541_1_52 ec59007_541_1_157 (nat_lit 20493) (ec59007_541_1_448 ec59007_541_1_20 ec59007_541_1_52 ec59007_541_1_125 ec59007_541_1_593)) (ec59007_541_1_465 ec59007_541_1_27 ec59007_541_1_130 (nat_lit 12800) (ec59007_541_1_458 (nat_lit 1) ec59007_541_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_541_1_613)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_461 ec59007_541_1_317 ec59007_541_1_304 Bool.true Bool.false (ec59007_541_1_463 ec59007_541_1_298 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_461 ec59007_541_1_85 ec59007_541_1_254 ec59007_541_1_188 ec59007_541_1_202 (ec59007_541_1_465 ec59007_541_1_52 ec59007_541_1_165 (nat_lit 69) (ec59007_541_1_458 ec59007_541_1_20 ec59007_541_1_52 ec59007_541_1_125 ec59007_541_1_593)) (ec59007_541_1_466 ec59007_541_1_245 ec59007_541_1_176 (nat_lit 100) (ec59007_541_1_448 ec59007_541_1_42 ec59007_541_1_245 ec59007_541_1_239 ec59007_541_1_450)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec59007_541_1_463 ec59007_541_1_284 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_541_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec59007_541_1_245) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_541_1_27) ec59007_541_1_205 ec59007_541_1_145 (ec59007_541_1_465 ec59007_541_1_245 ec59007_541_1_191 (nat_lit 594) (ec59007_541_1_458 ec59007_541_1_42 ec59007_541_1_245 ec59007_541_1_239 ec59007_541_1_450)) (ec59007_541_1_466 ec59007_541_1_27 ec59007_541_1_126 (nat_lit 256) (ec59007_541_1_448 (nat_lit 1) ec59007_541_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_541_1_613)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)))))) (ec59007_541_1_379 ec59007_541_1_285 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_541_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_541_1_27) ec59007_541_1_26 ec59007_541_1_186 ec59007_541_1_184 (ec59007_541_1_382 ec59007_541_1_27 ec59007_541_1_169 (nat_lit 10) (ec59007_541_1_372 ec59007_541_1_18 ec59007_541_1_27 ec59007_541_1_160 ec59007_541_1_565)) (ec59007_541_1_374 ec59007_541_1_37 ec59007_541_1_26 ec59007_541_1_240 ec59007_541_1_375) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))))))))) (ec59007_541_1_441 ec59007_541_1_412 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_541_1_60 ec59007_541_1_26) ec59007_541_1_28 ec59007_541_1_344 ec59007_541_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec59007_541_1_437 ec59007_541_1_60 ec59007_541_1_26 ec59007_541_1_232 ec59007_541_1_206 (ec59007_541_1_443 ec59007_541_1_25 ec59007_541_1_220 (nat_lit 10) (ec59007_541_1_439 ec59007_541_1_74 ec59007_541_1_25 ec59007_541_1_308 ec59007_541_1_438)) (ec59007_541_1_439 ec59007_541_1_40 ec59007_541_1_26 ec59007_541_1_242 ec59007_541_1_589)) (ec59007_541_1_431 ec59007_541_1_7 ec59007_541_1_28 ec59007_541_1_140 ec59007_541_1_614) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))))))

private theorem ec59007_541_1_727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) ec59007_541_1_25 ec59007_541_1_476 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) (Nat.add ec59007_541_1_407 ec59007_541_1_476) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_678 p (ec59007_541_1_478 p) ec59007_541_1_25 ec59007_541_1_407 ec59007_541_1_476 (ec59007_541_1_714 p)

private theorem ec59007_541_1_731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_541_1_521 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_307 ec59007_541_1_193) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_668 p ec59007_541_1_193 (ec59007_541_1_521 p) (ec59007_541_1_588 p) (ec59007_541_1_716 p)

private theorem ec59007_541_1_753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) ec59007_541_1_566 → @Eq Real (ec59007_541_1_521 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_396 ec59007_541_1_566) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_676 p (ec59007_541_1_521 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) ec59007_541_1_396 ec59007_541_1_566 (ec59007_541_1_731 p)

private theorem ec59007_541_1_763 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) (Nat.add ec59007_541_1_407 ec59007_541_1_476) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_727 p (ec59007_541_1_666 p ec59007_541_1_296 ec59007_541_1_25 (ec59007_541_1_663 p) (ec59007_541_1_670 p))

private theorem ec59007_541_1_855 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_521 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_396 ec59007_541_1_566) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_753 p (ec59007_541_1_763 p)

private theorem ec59007_541_1_858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_396 ec59007_541_1_566) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_855 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec59007_541_1_516 p) (ec59007_541_1_475 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec59007_541_1_235 (ec59007_541_1_475 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))) ((by decide +kernel))).1 (ec59007_541_1_474 p).1)

private theorem ec59007_951_1_6 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec59007_951_1_65 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

private theorem ec59007_951_1_86 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_6 p).1

private theorem ec59007_951_1_88 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec59007_951_1_32 p))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec59007_951_1_32 p)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec59007_951_1_32 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (ec59007_951_1_32 p)

private theorem ec59007_951_1_96 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) n)) (@LT.lt Real Real.instLT (ec59007_951_1_1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) n)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec59007_951_1_1 p)

private theorem ec59007_951_1_100 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec59007_951_1_12 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (ec59007_951_1_12 p)).1

private theorem ec59007_951_1_101 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec59007_951_1_32 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_88 p).1

private theorem ec59007_951_1_124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LE.le Real Real.instLE (ec59007_951_1_1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_951_1_1 p)

private theorem ec59007_951_1_126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_951_1_1 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_951_1_1 p))) (And (@LT.lt Real Real.instLT (ec59007_951_1_1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec59007_951_1_1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_951_1_1 p))) (@LE.le Real Real.instLE (ec59007_951_1_1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec59007_951_1_1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec59007_951_1_1 p)

private theorem ec59007_951_1_143 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec59007_951_1_165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_6 p).2.2.2.2.2

private theorem ec59007_951_1_166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_951_1_1 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_126 p).1

private theorem ec59007_951_1_184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_165 p).1

private theorem ec59007_951_1_191 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec59007_951_1_142 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec59007_951_1_142) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec59007_951_1_142) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt_q842 ec59007_951_1_142

private theorem ec59007_951_1_268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) b → @Eq Real x y → @Eq Real a b :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec59007_951_1_167 p)

private theorem ec59007_951_1_273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) x y)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) a b) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add_q842 (ec59007_951_1_167 p)

private theorem ec59007_951_1_278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_114 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_114 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_114 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_114 p) → @LE.le Real Real.instLE (ec59007_951_1_114 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_951_1_114 p)

private theorem ec59007_951_1_285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_951_1_167 p)

private theorem ec59007_951_1_286 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

private theorem ec59007_951_1_287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) ec59007_951_1_139)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) ec59007_951_1_139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow_q842 (OAI.NumberTheory.ABC.Effective.Params.k p) ec59007_951_1_139

private theorem ec59007_951_1_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_951_1_194 p)

private theorem ec59007_951_1_346 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 8) (nat_lit 3) (nat_lit 2) ((by decide +kernel))

private theorem ec59007_951_1_354 :
    ∀ (y : Real), @LE.le Real Real.instLE ec59007_951_1_168 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec59007_951_1_168 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_951_1_168) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec59007_951_1_168

private theorem ec59007_951_1_359 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_951_1_246), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 s ec59007_951_1_246 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec59007_951_1_246

private theorem ec59007_951_1_364 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec59007_951_1_256) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_256 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 12) ec59007_951_1_256

private theorem ec59007_951_1_375 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_951_1_246) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec59007_951_1_246

private theorem ec59007_951_1_411 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_951_1_246) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_246 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec59007_951_1_246

private theorem ec59007_951_1_418 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec59007_951_1_256) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 12) ec59007_951_1_256

private theorem ec59007_951_1_435 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec59007_951_1_256) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec59007_951_1_256 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 12) ec59007_951_1_256

private theorem ec59007_951_1_441 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_951_1_246) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_246 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec59007_951_1_246

private theorem ec59007_951_1_458 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec59007_951_1_256) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_256 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 12) ec59007_951_1_256

private theorem ec59007_951_1_463 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_951_1_246) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec59007_951_1_246 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec59007_951_1_246

private theorem ec59007_951_1_466 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec59007_951_1_256), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 s ec59007_951_1_256 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 12) ec59007_951_1_256

private theorem ec59007_951_1_470 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_324 → @LT.lt Real Real.instLT ec59007_951_1_324 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_324

private theorem ec59007_951_1_482 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_310 → @LE.le Real Real.instLE ec59007_951_1_310 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_310

private theorem ec59007_951_1_631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_152) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_96 p ec59007_951_1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 100))).1

private theorem ec59007_951_1_633 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_310 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec59007_951_1_310 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)

private theorem ec59007_951_1_647 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec59007_951_1_649 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec59007_951_1_650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_951_1_103)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_951_1_103)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_951_1_103) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_951_1_103 ((by decide +kernel))).2

private theorem ec59007_951_1_745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_119)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_119)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LE.le Real Real.instLE (ec59007_951_1_1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_119) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_124 p ec59007_951_1_119 ((by decide +kernel))).2

private theorem ec59007_951_1_747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_104 p) ec59007_951_1_103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec59007_951_1_104 p) ec59007_951_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1

private theorem ec59007_951_1_748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_152)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_152)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LE.le Real Real.instLE (ec59007_951_1_1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_152) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_124 p ec59007_951_1_152 ((by decide +kernel))).2

private theorem ec59007_951_1_752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_285 p (ec59007_951_1_194 p)

private theorem ec59007_951_1_757 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_119)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_745 p).2.1

private theorem ec59007_951_1_811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_104 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_104 p) ec59007_951_1_103)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_104 p) ec59007_951_1_103)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_104 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_104 p) → @LE.le Real Real.instLE (ec59007_951_1_104 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_104 p) ec59007_951_1_103) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_951_1_104 p) ec59007_951_1_103 ((by decide +kernel))).2

private theorem ec59007_951_1_812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_114 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) ec59007_951_1_139)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) ec59007_951_1_139)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_114 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_114 p) → @LE.le Real Real.instLE (ec59007_951_1_114 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) ec59007_951_1_139) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_278 p ec59007_951_1_139 ((by decide +kernel))).2

private theorem ec59007_951_1_814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_752 p).2.2.2.2

private theorem ec59007_951_1_816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_104 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_951_1_1 p) (ec59007_951_1_104 p) (ec59007_951_1_184 p)

private theorem ec59007_951_1_817 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) ec59007_951_1_139)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_114 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_812 p).2.1

private theorem ec59007_951_1_818 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_104 p) ec59007_951_1_103)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_104 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_811 p).2.1

private theorem ec59007_951_1_889 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec59007_951_1_317 (ec59007_951_1_194 p)) (ec59007_951_1_194 p) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec59007_951_1_317 (ec59007_951_1_194 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))

private theorem ec59007_951_1_890 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_951_1_859 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_859 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_859 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_951_1_859 p))) (And (@LT.lt Real Real.instLT (ec59007_951_1_859 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec59007_951_1_859 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_859 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_951_1_859 p))) (@LE.le Real Real.instLE (ec59007_951_1_859 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec59007_951_1_859 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec59007_951_1_859 p)

private theorem ec59007_951_1_896 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec59007_951_1_302) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 16) ec59007_951_1_168)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec59007_951_1_302 ec59007_951_1_168 Bool.false (nat_lit 16) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 16))

private theorem ec59007_951_1_899 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_951_1_859 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_859 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_890 p).1

private theorem ec59007_951_1_934 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_951_1_921 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_951_1_921 p))) (ec59007_951_1_921 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_951_1_921 p)

private theorem ec59007_951_1_940 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_951_1_922 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_951_1_922 p))) (ec59007_951_1_922 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_951_1_922 p)

private theorem ec59007_951_1_959 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_951_1_922 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_940 p).1

private theorem ec59007_951_1_961 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_951_1_921 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_934 p).1

private theorem ec59007_951_1_962 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_951_1_922 p))) (ec59007_951_1_922 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_940 p).2

private theorem ec59007_951_1_988 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_150 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853

private theorem ec59007_951_1_1003 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853 ec59007_951_1_150 ec59007_951_1_853 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853

private theorem ec59007_951_1_1006 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_150 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853

private theorem ec59007_951_1_1051 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LT.lt Real Real.instLT (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_291 p (ec59007_951_1_895 p)

private theorem ec59007_951_1_1062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_243 p) (ec59007_951_1_102 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_951_1_102 p) (ec59007_951_1_243 p) (ec59007_951_1_816 p)

private theorem ec59007_951_1_1072 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec59007_951_1_875 ec59007_951_1_113) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec59007_951_1_113) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec59007_951_1_113) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec59007_951_1_875 ec59007_951_1_113 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec59007_951_1_1074 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_918 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT (ec59007_951_1_918 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_918 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_951_1_918 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_918 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_918 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_918 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_918 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_918 p) → @LE.le Real Real.instLE (ec59007_951_1_918 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_918 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_918 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_285 p (ec59007_951_1_918 p)

private theorem ec59007_951_1_1076 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (ec59007_951_1_12 p)) (@Nat.cast Real Real.instNatCast (ec59007_951_1_864 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natEq_q842 (ec59007_951_1_12 p) (ec59007_951_1_864 p) (ec59007_951_1_165 p).2.1

private theorem ec59007_951_1_1078 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1051 p).2.2.2.2

private theorem ec59007_951_1_1094 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_918 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_918 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_918 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_918 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_918 p) → @LE.le Real Real.instLE (ec59007_951_1_918 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_918 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_918 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1074 p).2.2.2.2

private theorem ec59007_951_1_1119 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_324 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec59007_951_1_324 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear_q842 ec59007_951_1_324 ec59007_951_1_168 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 ec59007_951_1_142))

private theorem ec59007_951_1_1154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1134 p) (ec59007_951_1_1134 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_951_1_1134 p)

private theorem ec59007_951_1_1183 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_235 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065

private theorem ec59007_951_1_1189 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065

private theorem ec59007_951_1_1190 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 ec59007_951_1_235 ec59007_951_1_1065 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065

private theorem ec59007_951_1_1194 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_235 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065

private theorem ec59007_951_1_1197 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_921 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_921 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_951_1_921 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec59007_951_1_114 p) ec59007_951_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

private theorem ec59007_951_1_1198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_922 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_922 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_951_1_922 p)).2.1 (ec59007_951_1_747 p)

private theorem ec59007_951_1_1202 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1179 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1179 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1179 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1179

private theorem ec59007_951_1_1209 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1179 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_951_1_1179

private theorem ec59007_951_1_1217 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_260 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090

private theorem ec59007_951_1_1218 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_260 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090

private theorem ec59007_951_1_1220 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 ec59007_951_1_260 ec59007_951_1_1090 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090

private theorem ec59007_951_1_1221 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090

private theorem ec59007_951_1_1227 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1224 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1224 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1224

private theorem ec59007_951_1_1228 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1224 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1224 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1224

private theorem ec59007_951_1_1235 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1224 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1224 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1224

private theorem ec59007_951_1_1238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec59007_951_1_1129 p) (ec59007_951_1_240 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1129 p) (ec59007_951_1_240 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec59007_951_1_1129 p) (ec59007_951_1_240 p)

private theorem ec59007_951_1_1245 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151

private theorem ec59007_951_1_1247 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151 ec59007_951_1_148 ec59007_951_1_1151 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151

private theorem ec59007_951_1_1254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LT.lt Real Real.instLT (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LE.le Real Real.instLE (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_897 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_897 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_951_1_897 p) (ec59007_951_1_895 p)

private theorem ec59007_951_1_1258 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151

private theorem ec59007_951_1_1271 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_951_1_159 ec59007_951_1_1174 ec59007_951_1_159 ec59007_951_1_1174 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec59007_951_1_159 ec59007_951_1_1174

private theorem ec59007_951_1_1278 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_951_1_159 ec59007_951_1_1174 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec59007_951_1_159 ec59007_951_1_1174) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_159 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec59007_951_1_159 ec59007_951_1_1174

private theorem ec59007_951_1_1281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LE.le Real Real.instLE (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_897 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_897 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1254 p).2.2.2.2

private theorem ec59007_951_1_1284 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173 ec59007_951_1_117 ec59007_951_1_1173 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173

private theorem ec59007_951_1_1285 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_117 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173

private theorem ec59007_951_1_1286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_156 (ec59007_951_1_1162 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_156 (ec59007_951_1_1162 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_156 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 12) ec59007_951_1_156 (ec59007_951_1_1162 p)

private theorem ec59007_951_1_1288 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_951_1_159 ec59007_951_1_1174 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec59007_951_1_159 ec59007_951_1_1174) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_159 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec59007_951_1_159 ec59007_951_1_1174

private theorem ec59007_951_1_1290 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_117 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173

private theorem ec59007_951_1_1291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_156 (ec59007_951_1_1162 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_156 (ec59007_951_1_1162 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_156 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 12) ec59007_951_1_156 (ec59007_951_1_1162 p)

private theorem ec59007_951_1_1292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_156 (ec59007_951_1_1162 p) ec59007_951_1_156 (ec59007_951_1_1162 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 12) ec59007_951_1_156 (ec59007_951_1_1162 p)

private theorem ec59007_951_1_1298 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1274 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1274 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1274

private theorem ec59007_951_1_1304 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1274 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1274 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1274

private theorem ec59007_951_1_1310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1270 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_951_1_1270 p)

private theorem ec59007_951_1_1311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1270 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_1270 p)

private theorem ec59007_951_1_1313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec59007_951_1_872 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec59007_951_1_169 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec59007_951_1_872 p) (ec59007_951_1_169 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec59007_951_1_168 (ec59007_951_1_169 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

private theorem ec59007_951_1_1315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1078 p).1 (ec59007_951_1_100 p) (ec59007_951_1_631 p)

private theorem ec59007_951_1_1387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec59007_951_1_918 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec59007_951_1_194 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec59007_951_1_918 p) (ec59007_951_1_194 p) Bool.false (nat_lit 2) (nat_lit 0) (ec59007_951_1_889 p)

private theorem ec59007_951_1_1401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec59007_951_1_1316 p) (ec59007_951_1_91 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1316 p) (ec59007_951_1_91 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec59007_951_1_1316 p) (ec59007_951_1_91 p)

private theorem ec59007_951_1_1424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1270 p) ec59007_951_1_385 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1270 p) (Nat.mul (Nat.succ n) ec59007_951_1_385) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_1270 p) ec59007_951_1_385

private theorem ec59007_951_1_1425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_958 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_951_1_958 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_951_1_86 p) (ec59007_951_1_961 p)

private theorem ec59007_951_1_1430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_930 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_929 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_951_1_930 p) (ec59007_951_1_929 p) (ec59007_951_1_287 p)

private theorem ec59007_951_1_1445 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283

private theorem ec59007_951_1_1446 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_369 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283

private theorem ec59007_951_1_1448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LT.lt Real Real.instLT (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LE.le Real Real.instLE (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1333 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1333 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_291 p (ec59007_951_1_1333 p)

private theorem ec59007_951_1_1453 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_369 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283

private theorem ec59007_951_1_1456 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 ec59007_951_1_369 ec59007_951_1_1283 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283

private theorem ec59007_951_1_1460 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1442 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1442 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1442 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1442

private theorem ec59007_951_1_1461 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1442 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1442

private theorem ec59007_951_1_1463 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1442 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1442 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1442

private theorem ec59007_951_1_1464 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1442

private theorem ec59007_951_1_1465 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1442

private theorem ec59007_951_1_1467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_941 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_114 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_951_1_941 p) (ec59007_951_1_114 p) (ec59007_951_1_65 p) (ec59007_951_1_959 p)

private theorem ec59007_951_1_1470 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_279 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346

private theorem ec59007_951_1_1471 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 ec59007_951_1_279 ec59007_951_1_1346 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346

private theorem ec59007_951_1_1473 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 ec59007_951_1_239 ec59007_951_1_1338 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338

private theorem ec59007_951_1_1478 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_279 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346

private theorem ec59007_951_1_1483 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338

private theorem ec59007_951_1_1484 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_239 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338

private theorem ec59007_951_1_1485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LE.le Real Real.instLE (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1333 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1333 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1448 p).2.2.2.2

private theorem ec59007_951_1_1490 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_239 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338

private theorem ec59007_951_1_1493 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346

private theorem ec59007_951_1_1498 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1469 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1469 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1469

private theorem ec59007_951_1_1502 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1488 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1488 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1488

private theorem ec59007_951_1_1504 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1488 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1488 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1488

private theorem ec59007_951_1_1505 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1488 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1488 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1488

private theorem ec59007_951_1_1508 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1469 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1469 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1469

private theorem ec59007_951_1_1510 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399 ec59007_951_1_163 ec59007_951_1_1399 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399

private theorem ec59007_951_1_1535 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_163 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399

private theorem ec59007_951_1_1536 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_163 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399

private theorem ec59007_951_1_1544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_930 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_951_1_194 p) (ec59007_951_1_930 p) (ec59007_951_1_1076 p)

private theorem ec59007_951_1_1554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1547 p) (ec59007_951_1_1547 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_951_1_1547 p)

private theorem ec59007_951_1_1576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_167 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_470 (ec59007_951_1_167 p) ec59007_951_1_1119 (ec59007_951_1_191 (ec59007_951_1_32 p) (OAI.NumberTheory.ABC.Scale.mstar_pos_q842 (OAI.NumberTheory.ABC.Effective.Params.σ p))).1

private theorem ec59007_951_1_1584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) ec59007_951_1_226 (ec59007_951_1_1422 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p)

private theorem ec59007_951_1_1588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_226 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p)

private theorem ec59007_951_1_1596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p)

private theorem ec59007_951_1_1600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_226 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p)

private theorem ec59007_951_1_1613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1604 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1604 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_1604 p)

private theorem ec59007_951_1_1614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1604 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1604 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_1604 p)

private theorem ec59007_951_1_1617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1604 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1604 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_1604 p)

private theorem ec59007_951_1_1648 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853 ec59007_951_1_68 ec59007_951_1_398 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853 ec59007_951_1_68 ec59007_951_1_92 ec59007_951_1_398 ec59007_951_1_1003

private theorem ec59007_951_1_1667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LE.le Real Real.instLE (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1551 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1551 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_285 p (ec59007_951_1_1551 p)

private theorem ec59007_951_1_1686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LE.le Real Real.instLE (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1551 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1551 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1667 p).2.2.2.2

private theorem ec59007_951_1_1687 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_951_1_1158) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec59007_951_1_1158 Bool.false (nat_lit 10000000000) (nat_lit 1) ec59007_951_1_1072

private theorem ec59007_951_1_1706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1694 p) (ec59007_951_1_1694 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_951_1_1694 p)

private theorem ec59007_951_1_1721 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_168) ec59007_951_1_518 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_951_1_168)) (Nat.mul n ec59007_951_1_518) :=
  ec59007_951_1_1465 ec59007_951_1_168 ec59007_951_1_518

private theorem ec59007_951_1_1729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_872 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_169 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_951_1_872 p) (ec59007_951_1_169 p) (ec59007_951_1_1313 p)

private theorem ec59007_951_1_1739 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624 d t :=
  ec59007_951_1_375 ec59007_951_1_1624

private theorem ec59007_951_1_1741 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624 ec59007_951_1_246 ec59007_951_1_1624 :=
  ec59007_951_1_359 ec59007_951_1_1624

private theorem ec59007_951_1_1742 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_246 d) :=
  ec59007_951_1_411 ec59007_951_1_1624

private theorem ec59007_951_1_1743 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_246 d) :=
  ec59007_951_1_441 ec59007_951_1_1624

private theorem ec59007_951_1_1757 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1745 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1745 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1745

private theorem ec59007_951_1_1760 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1745 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1745 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1745

private theorem ec59007_951_1_1765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1270 p) ec59007_951_1_645 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1270 p) ec59007_951_1_879 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1270 p) (Nat.add ec59007_951_1_645 ec59007_951_1_879) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_1270 p) ec59007_951_1_645 ec59007_951_1_879

private theorem ec59007_951_1_1771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_246 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_441 (ec59007_951_1_1669 p)

private theorem ec59007_951_1_1775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p) ec59007_951_1_246 (ec59007_951_1_1669 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_359 (ec59007_951_1_1669 p)

private theorem ec59007_951_1_1779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_375 (ec59007_951_1_1669 p)

private theorem ec59007_951_1_1783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_246 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_411 (ec59007_951_1_1669 p)

private theorem ec59007_951_1_1789 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1780 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1780 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_1780 p)

private theorem ec59007_951_1_1790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1780 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1780 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_1780 p)

private theorem ec59007_951_1_1956 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_421 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p)

private theorem ec59007_951_1_1958 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p) ec59007_951_1_421 (ec59007_951_1_1860 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p)

private theorem ec59007_951_1_1959 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_421 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p)

private theorem ec59007_951_1_1960 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p)

private theorem ec59007_951_1_1961 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1957 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1957 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_1957 p)

private theorem ec59007_951_1_1965 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1957 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1957 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_1957 p)

private theorem ec59007_951_1_1966 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_1957 p)

private theorem ec59007_951_1_1969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1957 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1957 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_1957 p)

private theorem ec59007_951_1_1976 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_1957 p)

private theorem ec59007_951_1_2014 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 ec59007_951_1_107 ec59007_951_1_858 :=
  ec59007_951_1_1189 ec59007_951_1_107 ec59007_951_1_97 ec59007_951_1_858 ec59007_951_1_1190

private theorem ec59007_951_1_2051 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 ec59007_951_1_161 ec59007_951_1_898 :=
  ec59007_951_1_1221 ec59007_951_1_161 ec59007_951_1_92 ec59007_951_1_898 ec59007_951_1_1220

private theorem ec59007_951_1_2061 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_288 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_482 (ec59007_951_1_288 p) ec59007_951_1_633 (ec59007_951_1_354 (ec59007_951_1_178 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (ec59007_951_1_50 p)).2 (ec59007_951_1_470 (ec59007_951_1_178 p) ec59007_951_1_1119 (ec59007_951_1_191 (ec59007_951_1_50 p) (OAI.NumberTheory.ABC.Scale.N_pos_q842 (OAI.NumberTheory.ABC.Effective.Params.σ p))).1)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)

private theorem ec59007_951_1_2070 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2016 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2016 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_418 (ec59007_951_1_2016 p)

private theorem ec59007_951_1_2072 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2016 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2016 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_256 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_458 (ec59007_951_1_2016 p)

private theorem ec59007_951_1_2073 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2016 p) ec59007_951_1_256 (ec59007_951_1_2016 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_466 (ec59007_951_1_2016 p)

private theorem ec59007_951_1_2075 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2016 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2016 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_256 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_364 (ec59007_951_1_2016 p)

private theorem ec59007_951_1_2078 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2074 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2074 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2074 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_2074 p)

private theorem ec59007_951_1_2081 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2074 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_2074 p)

private theorem ec59007_951_1_2082 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2074 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2074 p) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2074 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_2074 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec59007_951_1_2089 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151 ec59007_951_1_45 ec59007_951_1_1014 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151 ec59007_951_1_45 ec59007_951_1_92 ec59007_951_1_1014 ec59007_951_1_1247

private theorem ec59007_951_1_2096 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec59007_951_1_1501 p) (ec59007_951_1_1551 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1501 p) (ec59007_951_1_1551 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec59007_951_1_1501 p) (ec59007_951_1_1551 p)

private theorem ec59007_951_1_2104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_156 (ec59007_951_1_1162 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_918 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_156 ec59007_951_1_19) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1291 p ec59007_951_1_19 (ec59007_951_1_918 p) (ec59007_951_1_601 p) (ec59007_951_1_1292 p)

private theorem ec59007_951_1_2106 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173 ec59007_951_1_61 ec59007_951_1_521 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173 ec59007_951_1_61 ec59007_951_1_910 ec59007_951_1_521 ec59007_951_1_1284

private theorem ec59007_951_1_2108 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_156 (ec59007_951_1_1162 p) ec59007_951_1_19 (ec59007_951_1_601 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 12) ec59007_951_1_156 (ec59007_951_1_1162 p) ec59007_951_1_19 (ec59007_951_1_918 p) (ec59007_951_1_601 p) (ec59007_951_1_1292 p)

private theorem ec59007_951_1_2113 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_951_1_159 ec59007_951_1_1174 ec59007_951_1_85 ec59007_951_1_545 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec59007_951_1_159 ec59007_951_1_1174 ec59007_951_1_85 ec59007_951_1_910 ec59007_951_1_545 ec59007_951_1_1271

private theorem ec59007_951_1_2151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1485 p).1 (ec59007_951_1_100 p) ((ec59007_951_1_1281 p).1 (ec59007_951_1_96 p ec59007_951_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 10))).1 (ec59007_951_1_631 p))

private theorem ec59007_951_1_2187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2133 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2133 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_418 (ec59007_951_1_2133 p)

private theorem ec59007_951_1_2193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2133 p) ec59007_951_1_256 (ec59007_951_1_2133 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_466 (ec59007_951_1_2133 p)

private theorem ec59007_951_1_2194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2133 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2133 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_256 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_458 (ec59007_951_1_2133 p)

private theorem ec59007_951_1_2197 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2133 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2133 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_256 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_364 (ec59007_951_1_2133 p)

private theorem ec59007_951_1_2204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2199 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_2199 p)

private theorem ec59007_951_1_2206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2199 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2199 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2199 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_2199 p)

private theorem ec59007_951_1_2217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_2212 p) (ec59007_951_1_2212 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_951_1_2212 p)

private theorem ec59007_951_1_2249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec59007_951_1_2121 p) (ec59007_951_1_918 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2121 p) (ec59007_951_1_918 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec59007_951_1_2121 p) (ec59007_951_1_918 p)

private theorem ec59007_951_1_2268 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 ec59007_951_1_245 ec59007_951_1_1103 :=
  ec59007_951_1_1445 ec59007_951_1_245 ec59007_951_1_97 ec59007_951_1_1103 ec59007_951_1_1456

private theorem ec59007_951_1_2285 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 ec59007_951_1_75 ec59007_951_1_397 :=
  ec59007_951_1_1189 ec59007_951_1_75 ec59007_951_1_94 ec59007_951_1_397 ec59007_951_1_2014

private theorem ec59007_951_1_2295 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 ec59007_951_1_151 ec59007_951_1_1170 :=
  ec59007_951_1_1493 ec59007_951_1_151 ec59007_951_1_92 ec59007_951_1_1170 ec59007_951_1_1471

private theorem ec59007_951_1_2296 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 ec59007_951_1_118 ec59007_951_1_1167 :=
  ec59007_951_1_1483 ec59007_951_1_118 ec59007_951_1_97 ec59007_951_1_1167 ec59007_951_1_1473

private theorem ec59007_951_1_2337 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 ec59007_951_1_37 ec59007_951_1_507 :=
  ec59007_951_1_1221 ec59007_951_1_37 ec59007_951_1_94 ec59007_951_1_507 ec59007_951_1_2051

private theorem ec59007_951_1_2344 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399 ec59007_951_1_22 ec59007_951_1_534 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399 ec59007_951_1_22 ec59007_951_1_1158 ec59007_951_1_534 ec59007_951_1_1510

private theorem ec59007_951_1_2377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec59007_951_1_275 p) (ec59007_951_1_2335 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_275 p) (ec59007_951_1_2335 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec59007_951_1_275 p) (ec59007_951_1_2335 p)

private theorem ec59007_951_1_2389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_156 (ec59007_951_1_1162 p)) (ec59007_951_1_194 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_156 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1286 p (nat_lit 1) (ec59007_951_1_194 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec59007_951_1_2108 p)

private theorem ec59007_951_1_2398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) ec59007_951_1_110 (ec59007_951_1_1216 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1596 p ec59007_951_1_110 (ec59007_951_1_243 p) (ec59007_951_1_1216 p) (ec59007_951_1_1584 p)

private theorem ec59007_951_1_2486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec59007_951_1_311 (ec59007_951_1_2417 p)) (ec59007_951_1_2417 p) Bool.false (nat_lit 8) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec59007_951_1_311 (ec59007_951_1_2417 p) Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 8))

private theorem ec59007_951_1_2507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec59007_951_1_302 (ec59007_951_1_2489 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_951_1_302 (ec59007_951_1_2489 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 ec59007_951_1_302 (ec59007_951_1_2489 p)

private theorem ec59007_951_1_2523 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624 ec59007_951_1_134 ec59007_951_1_894 :=
  ec59007_951_1_1739 ec59007_951_1_134 ec59007_951_1_1181 ec59007_951_1_894 ec59007_951_1_1741

private theorem ec59007_951_1_2527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (b : Real), (@LE.le Real Real.instLE (ec59007_951_1_2522 p) b → False) → @LT.lt Real Real.instLT b (ec59007_951_1_2522 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_951_1_2522 p)

private theorem ec59007_951_1_2550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p) ec59007_951_1_134 (ec59007_951_1_949 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1779 p ec59007_951_1_134 ec59007_951_1_1181 (ec59007_951_1_949 p) (ec59007_951_1_1775 p)

private theorem ec59007_951_1_2563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1134 p) (ec59007_951_1_903 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_268 p (ec59007_951_1_918 p) (ec59007_951_1_292 p) (ec59007_951_1_1134 p) (ec59007_951_1_903 p) (ec59007_951_1_1154 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale_q842 (ec59007_951_1_167 p) (nat_lit 2) (ec59007_951_1_194 p) (ec59007_951_1_882 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_951_1_882 p))) (ec59007_951_1_1387 p)

private theorem ec59007_951_1_2578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (ec59007_951_1_2522 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_902 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_2522 p) (ec59007_951_1_902 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_2522 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_902 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_2522 p) (ec59007_951_1_902 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_2522 p) → @LE.le Real Real.instLE (ec59007_951_1_2522 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_2522 p) (ec59007_951_1_902 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_902 p) → @LE.le Real Real.instLE (ec59007_951_1_902 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_2522 p) (ec59007_951_1_902 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_2522 p) (ec59007_951_1_902 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_2522 p) (ec59007_951_1_902 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_2522 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_902 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_2522 p) (ec59007_951_1_902 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_2522 p) (ec59007_951_1_902 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_2522 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_902 p)))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_951_1_2522 p) (ec59007_951_1_902 p)).2.2.2.2.2.2

private theorem ec59007_951_1_2580 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 ec59007_951_1_108 ec59007_951_1_891 :=
  ec59007_951_1_1445 ec59007_951_1_108 ec59007_951_1_94 ec59007_951_1_891 ec59007_951_1_2268

private theorem ec59007_951_1_2615 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 ec59007_951_1_29 ec59007_951_1_492 :=
  ec59007_951_1_1483 ec59007_951_1_29 ec59007_951_1_910 ec59007_951_1_492 ec59007_951_1_2296

private theorem ec59007_951_1_2618 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 ec59007_951_1_54 ec59007_951_1_621 :=
  ec59007_951_1_1493 ec59007_951_1_54 ec59007_951_1_910 ec59007_951_1_621 ec59007_951_1_2295

private theorem ec59007_951_1_2628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_194 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_930 p) (ec59007_951_1_194 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_929 p) (ec59007_951_1_930 p) ((ec59007_951_1_812 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_941 p) (ec59007_951_1_114 p) (ec59007_951_1_959 p) (ec59007_951_1_65 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_951_1_930 p) (ec59007_951_1_929 p) (ec59007_951_1_287 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_951_1_194 p) (ec59007_951_1_930 p) (ec59007_951_1_1076 p))

private theorem ec59007_951_1_2639 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2627 p) ec59007_951_1_256 (ec59007_951_1_2627 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_466 (ec59007_951_1_2627 p)

private theorem ec59007_951_1_2640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2627 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2627 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_256 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_458 (ec59007_951_1_2627 p)

private theorem ec59007_951_1_2641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2627 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2627 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_256 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_364 (ec59007_951_1_2627 p)

private theorem ec59007_951_1_2643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2627 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2627 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_418 (ec59007_951_1_2627 p)

private theorem ec59007_951_1_2645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2644 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2644 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2644 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_2644 p)

private theorem ec59007_951_1_2646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2644 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_2644 p)

private theorem ec59007_951_1_2651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p) ec59007_951_1_227 ec59007_951_1_1395 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1960 p ec59007_951_1_227 (ec59007_951_1_971 p) ec59007_951_1_1395 (ec59007_951_1_1958 p)

private theorem ec59007_951_1_2657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) ec59007_951_1_27 ec59007_951_1_579 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1596 p ec59007_951_1_27 (ec59007_951_1_971 p) ec59007_951_1_579 (ec59007_951_1_2398 p)

private theorem ec59007_951_1_2672 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624 ec59007_951_1_11 ec59007_951_1_538 :=
  ec59007_951_1_1739 ec59007_951_1_11 ec59007_951_1_90 ec59007_951_1_538 ec59007_951_1_2523

private theorem ec59007_951_1_2678 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 ec59007_951_1_66 ec59007_951_1_584 :=
  ec59007_951_1_1445 ec59007_951_1_66 ec59007_951_1_90 ec59007_951_1_584 ec59007_951_1_2580

private theorem ec59007_951_1_2687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p) ec59007_951_1_11 ec59007_951_1_538 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1779 p ec59007_951_1_11 (ec59007_951_1_243 p) ec59007_951_1_538 (ec59007_951_1_2550 p)

private theorem ec59007_951_1_2689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2685 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2685 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_256 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_458 (ec59007_951_1_2685 p)

private theorem ec59007_951_1_2694 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2685 p) ec59007_951_1_256 (ec59007_951_1_2685 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_466 (ec59007_951_1_2685 p)

private theorem ec59007_951_1_2696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2685 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2685 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_418 (ec59007_951_1_2685 p)

private theorem ec59007_951_1_2697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2685 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2685 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_256 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_364 (ec59007_951_1_2685 p)

private theorem ec59007_951_1_2701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2690 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2690 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2690 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_2690 p)

private theorem ec59007_951_1_2702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2690 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_2690 p)

private theorem ec59007_951_1_2709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2016 p) ec59007_951_1_156 (ec59007_951_1_1634 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2070 p ec59007_951_1_156 (ec59007_951_1_1129 p) (ec59007_951_1_1634 p) (ec59007_951_1_2073 p)

private theorem ec59007_951_1_2726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_814 p).2.2.2.2.2.2.1 ((ec59007_951_1_752 p).1 (ec59007_951_1_1576 p) (ec59007_951_1_2628 p))

private theorem ec59007_951_1_2741 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_168) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_369 (nat_lit 1)) :=
  ec59007_951_1_1446 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_951_1_2678

private theorem ec59007_951_1_2772 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2133 p) ec59007_951_1_156 (ec59007_951_1_2077 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2187 p ec59007_951_1_156 (ec59007_951_1_102 p) (ec59007_951_1_2077 p) (ec59007_951_1_2193 p)

private theorem ec59007_951_1_2792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p) ec59007_951_1_140 ec59007_951_1_974 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1960 p ec59007_951_1_140 ec59007_951_1_910 ec59007_951_1_974 (ec59007_951_1_2651 p)

private theorem ec59007_951_1_2838 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1270 p) (Nat.add ec59007_951_1_406 ec59007_951_1_357) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_1270 p) (ec59007_951_1_292 p) (ec59007_951_1_918 p) ec59007_951_1_406 ec59007_951_1_357 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_1270 p) (ec59007_951_1_194 p) ec59007_951_1_228 (nat_lit 2) (ec59007_951_1_1291 p (nat_lit 1) (ec59007_951_1_194 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec59007_951_1_2108 p))) (ec59007_951_1_1286 p ec59007_951_1_19 (ec59007_951_1_918 p) (ec59007_951_1_601 p) (ec59007_951_1_1292 p)) (ec59007_951_1_1387 p)

private theorem ec59007_951_1_2841 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2016 p) ec59007_951_1_19 (ec59007_951_1_1393 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2070 p ec59007_951_1_19 (ec59007_951_1_288 p) (ec59007_951_1_1393 p) (ec59007_951_1_2709 p)

private theorem ec59007_951_1_2843 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1547 p) (ec59007_951_1_1668 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_268 p (ec59007_951_1_1316 p) (ec59007_951_1_1252 p) (ec59007_951_1_1547 p) (ec59007_951_1_1668 p) (ec59007_951_1_1554 p) (ec59007_951_1_273 p (ec59007_951_1_1129 p) (ec59007_951_1_288 p) (ec59007_951_1_1314 p) (ec59007_951_1_912 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_951_1_1314 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_951_1_912 p))) (ec59007_951_1_1238 p)

private theorem ec59007_951_1_2851 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p) ec59007_951_1_83 ec59007_951_1_533 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1960 p ec59007_951_1_83 ec59007_951_1_310 ec59007_951_1_533 (ec59007_951_1_2792 p)

private theorem ec59007_951_1_2866 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec59007_951_1_2489 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 8) (ec59007_951_1_2417 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec59007_951_1_2489 p) (ec59007_951_1_2417 p) Bool.false (nat_lit 8) (nat_lit 0) (ec59007_951_1_2486 p)

private theorem ec59007_951_1_2875 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1694 p) (ec59007_951_1_1804 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_268 p (ec59007_951_1_1501 p) (ec59007_951_1_1409 p) (ec59007_951_1_1694 p) (ec59007_951_1_1804 p) (ec59007_951_1_1706 p) (ec59007_951_1_273 p (ec59007_951_1_1316 p) (ec59007_951_1_102 p) (ec59007_951_1_1547 p) (ec59007_951_1_854 p) (ec59007_951_1_1554 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_951_1_854 p))) (ec59007_951_1_1401 p)

private theorem ec59007_951_1_2885 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p)) ec59007_951_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_421 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1959 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec59007_951_1_2851 p)

private theorem ec59007_951_1_2887 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2133 p) ec59007_951_1_19 (ec59007_951_1_1585 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2187 p ec59007_951_1_19 (ec59007_951_1_1316 p) (ec59007_951_1_1585 p) (ec59007_951_1_2772 p)

private theorem ec59007_951_1_2925 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2627 p) ec59007_951_1_156 (ec59007_951_1_2483 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2643 p ec59007_951_1_156 (ec59007_951_1_1551 p) (ec59007_951_1_2483 p) (ec59007_951_1_2639 p)

private theorem ec59007_951_1_2963 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2685 p) ec59007_951_1_156 (ec59007_951_1_2668 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2696 p ec59007_951_1_156 (ec59007_951_1_918 p) (ec59007_951_1_2668 p) (ec59007_951_1_2694 p)

private theorem ec59007_951_1_3021 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_918 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 12) ec59007_951_1_156 (ec59007_951_1_1162 p) ec59007_951_1_1108 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_918 p) (nat_lit 0) ec59007_951_1_460 (ec59007_951_1_1310 p) (ec59007_951_1_2104 p) (nat_lit 0) ((by decide +kernel)) Bool.false (ec59007_951_1_1765 p Bool.false Bool.false (ec59007_951_1_1424 p Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_1270 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_194 p) (nat_lit 0) ec59007_951_1_253 (ec59007_951_1_1311 p) (ec59007_951_1_2389 p) (ec59007_951_1_100 p))) (ec59007_951_1_2838 p))

private theorem ec59007_951_1_3022 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_2212 p) (ec59007_951_1_2248 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_268 p (ec59007_951_1_2121 p) (ec59007_951_1_2095 p) (ec59007_951_1_2212 p) (ec59007_951_1_2248 p) (ec59007_951_1_2217 p) (ec59007_951_1_273 p (ec59007_951_1_1501 p) (ec59007_951_1_1551 p) (ec59007_951_1_1694 p) (ec59007_951_1_1726 p) (ec59007_951_1_1706 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_951_1_1726 p))) (ec59007_951_1_2096 p)

private theorem ec59007_951_1_3025 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_918 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1094 p).1 (ec59007_951_1_101 p) (ec59007_951_1_3021 p)

private theorem ec59007_951_1_3026 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_910 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173 (Nat.add ec59007_951_1_641 ec59007_951_1_914) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_910 (nat_lit 0) (ec59007_951_1_200 ec59007_951_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_951_1_1289) (ec59007_951_1_1290 ec59007_951_1_61 ec59007_951_1_910 ec59007_951_1_521 ec59007_951_1_1284) (nat_lit 99) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1289 ec59007_951_1_641 ec59007_951_1_914 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1289 ec59007_951_1_417 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_951_1_1289 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_168 (nat_lit 0) ec59007_951_1_250 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_951_1_1289) (ec59007_951_1_1285 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec59007_951_1_2106) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_168 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1289 ec59007_951_1_327 ec59007_951_1_950 ec59007_951_1_394 ec59007_951_1_586 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1289 ec59007_951_1_168 ec59007_951_1_214 (nat_lit 69) (ec59007_951_1_1290 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec59007_951_1_2106)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1289 ec59007_951_1_910 ec59007_951_1_423 (nat_lit 100) (ec59007_951_1_1285 ec59007_951_1_61 ec59007_951_1_910 ec59007_951_1_521 ec59007_951_1_1284)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1))

private theorem ec59007_951_1_3027 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2627 p) ec59007_951_1_19 (ec59007_951_1_2152 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2643 p ec59007_951_1_19 (ec59007_951_1_1501 p) (ec59007_951_1_2152 p) (ec59007_951_1_2925 p)

private theorem ec59007_951_1_3046 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_2335 p) (ec59007_951_1_2374 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_268 p (ec59007_951_1_2273 p) (ec59007_951_1_2252 p) (ec59007_951_1_2335 p) (ec59007_951_1_2374 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_951_1_2335 p)) (ec59007_951_1_273 p (ec59007_951_1_2121 p) (ec59007_951_1_918 p) (ec59007_951_1_2212 p) (ec59007_951_1_1134 p) (ec59007_951_1_2217 p) (ec59007_951_1_1154 p)) (ec59007_951_1_2249 p)

private theorem ec59007_951_1_3058 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2685 p) ec59007_951_1_19 (ec59007_951_1_2289 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2696 p ec59007_951_1_19 (ec59007_951_1_2121 p) (ec59007_951_1_2289 p) (ec59007_951_1_2963 p)

private theorem ec59007_951_1_3059 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_1158 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399 (Nat.add ec59007_951_1_646 ec59007_951_1_876) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_1158 (nat_lit 0) (ec59007_951_1_183 ec59007_951_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_951_1_1523) (ec59007_951_1_1535 ec59007_951_1_22 ec59007_951_1_1158 ec59007_951_1_534 ec59007_951_1_1510) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1523 ec59007_951_1_646 ec59007_951_1_876 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1523 ec59007_951_1_429 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1523 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_168 (nat_lit 0) ec59007_951_1_219 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_951_1_1523) (ec59007_951_1_1536 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_951_1_2344) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_951_1_1523 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec59007_951_1_168) ec59007_951_1_1158 ec59007_951_1_376 ec59007_951_1_393 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1523 ec59007_951_1_168 ec59007_951_1_217 (nat_lit 10000000000) (ec59007_951_1_1535 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_951_1_2344)) (ec59007_951_1_1536 ec59007_951_1_22 ec59007_951_1_1158 ec59007_951_1_534 ec59007_951_1_1510) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec59007_951_1_1158 ec59007_951_1_168 Bool.false (nat_lit 10000000000) (nat_lit 0) ec59007_951_1_1072)))

private theorem ec59007_951_1_3063 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_951_1_1158) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_104 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec59007_951_1_1158 (ec59007_951_1_104 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec59007_951_1_3059

private theorem ec59007_951_1_3064 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_104 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_1158 (ec59007_951_1_104 p) ec59007_951_1_3059 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec59007_951_1_3067 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_104 p) ec59007_951_1_103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_811 p).1 (ec59007_951_1_3064 p)

private theorem ec59007_951_1_3068 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_1 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_104 p) (ec59007_951_1_1 p) (ec59007_951_1_3064 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_951_1_1 p) (ec59007_951_1_104 p) (ec59007_951_1_184 p))

private theorem ec59007_951_1_3070 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_152) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_748 p).1 (ec59007_951_1_3068 p)

private theorem ec59007_951_1_3082 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1447 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)

private theorem ec59007_951_1_3083 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_1447 (ec59007_951_1_3078 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)

private theorem ec59007_951_1_3084 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1447 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)

private theorem ec59007_951_1_3086 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476161123721171702997319680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476161123721171702997319680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476161123721171702997319680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)

private theorem ec59007_951_1_3087 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_3085 p)

private theorem ec59007_951_1_3088 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_3085 p)

private theorem ec59007_951_1_3089 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_951_1_3085 p)

private theorem ec59007_951_1_3090 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_3085 p)

private theorem ec59007_951_1_3091 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_951_1_3085 p)

private theorem ec59007_951_1_3092 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_3085 p)

private theorem ec59007_951_1_3093 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_3085 p)

private theorem ec59007_951_1_3094 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_3085 p)

private theorem ec59007_951_1_3095 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_3085 p)

private theorem ec59007_951_1_3099 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) ec59007_951_1_168 ec59007_951_1_1540 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_951_1_168) (Nat.mul n ec59007_951_1_1540) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3087 p ec59007_951_1_168 ec59007_951_1_1540

private theorem ec59007_951_1_3102 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (ec59007_951_1_102 p) ec59007_951_1_2048 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec59007_951_1_102 p)) (Nat.mul n ec59007_951_1_2048) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3087 p (ec59007_951_1_102 p) ec59007_951_1_2048

private theorem ec59007_951_1_3119 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1377 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)

private theorem ec59007_951_1_3121 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)

private theorem ec59007_951_1_3122 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 285221356037131944558258240305009789280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 285221356037131944558258240305009789280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 285221356037131944558258240305009789280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1377 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)

private theorem ec59007_951_1_3123 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_1377 (ec59007_951_1_3116 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)

private theorem ec59007_951_1_3124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_3120 p)

private theorem ec59007_951_1_3125 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_951_1_3120 p)

private theorem ec59007_951_1_3126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_3120 p)

private theorem ec59007_951_1_3127 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_3120 p)

private theorem ec59007_951_1_3128 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_3120 p)

private theorem ec59007_951_1_3129 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_951_1_3120 p)

private theorem ec59007_951_1_3130 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_3120 p)

private theorem ec59007_951_1_3131 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_3120 p)

private theorem ec59007_951_1_3132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_3120 p)

private theorem ec59007_951_1_3135 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)

private theorem ec59007_951_1_3136 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)

private theorem ec59007_951_1_3138 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1408 (ec59007_951_1_3118 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)

private theorem ec59007_951_1_3139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)

private theorem ec59007_951_1_3140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_3137 p)

private theorem ec59007_951_1_3141 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_3137 p)

private theorem ec59007_951_1_3142 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_3137 p)

private theorem ec59007_951_1_3143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_3137 p)

private theorem ec59007_951_1_3144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_3137 p)

private theorem ec59007_951_1_3145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_3137 p)

private theorem ec59007_951_1_3146 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_951_1_3137 p)

private theorem ec59007_951_1_3147 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_3137 p)

private theorem ec59007_951_1_3148 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_3137 p)

private theorem ec59007_951_1_3149 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_951_1_3137 p)

private theorem ec59007_951_1_3150 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_951_1_3137 p)

private theorem ec59007_951_1_3151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) ec59007_951_1_168 ec59007_951_1_1415 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_951_1_168) (Nat.mul n ec59007_951_1_1415) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3126 p ec59007_951_1_168 ec59007_951_1_1415

private theorem ec59007_951_1_3152 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1476 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)

private theorem ec59007_951_1_3153 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_1476 (ec59007_951_1_3133 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)

private theorem ec59007_951_1_3154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1476 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)

private theorem ec59007_951_1_3155 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284270647092476177356855956533213921280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284270647092476177356855956533213921280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284270647092476177356855956533213921280) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)

private theorem ec59007_951_1_3157 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_3156 p)

private theorem ec59007_951_1_3158 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_951_1_3156 p)

private theorem ec59007_951_1_3159 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_3156 p)

private theorem ec59007_951_1_3160 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_951_1_3156 p)

private theorem ec59007_951_1_3161 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_3156 p)

private theorem ec59007_951_1_3162 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_3156 p)

private theorem ec59007_951_1_3163 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_3156 p)

private theorem ec59007_951_1_3164 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_3156 p)

private theorem ec59007_951_1_3165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_3156 p)

private theorem ec59007_951_1_3166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) ec59007_951_1_168 ec59007_951_1_1486 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_951_1_168) (Nat.mul n ec59007_951_1_1486) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3140 p ec59007_951_1_168 ec59007_951_1_1486

private theorem ec59007_951_1_3167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_168) ec59007_951_1_1472 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_951_1_168)) (Nat.mul n ec59007_951_1_1472) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3143 p ec59007_951_1_168 ec59007_951_1_1472

private theorem ec59007_951_1_3168 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) ec59007_951_1_168 ec59007_951_1_1556 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_951_1_168) (Nat.mul n ec59007_951_1_1556) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3161 p ec59007_951_1_168 ec59007_951_1_1556

private theorem ec59007_951_1_3170 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) ec59007_951_1_910 ec59007_951_1_1589 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_951_1_910) (Nat.mul n ec59007_951_1_1589) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3161 p ec59007_951_1_910 ec59007_951_1_1589

private theorem ec59007_951_1_3184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1254 p).1 ((ec59007_951_1_745 p).1 (ec59007_951_1_3068 p)) (ec59007_951_1_3070 p)

private theorem ec59007_951_1_3185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_897 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1281 p).2.2.2.2.2.2.1 (ec59007_951_1_3184 p)

private theorem ec59007_951_1_3187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1448 p).1 (ec59007_951_1_2628 p) (ec59007_951_1_3184 p)

private theorem ec59007_951_1_3188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1333 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1485 p).2.2.2.2.2.2.1 (ec59007_951_1_3187 p)

private theorem ec59007_951_1_3189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1667 p).1 (ec59007_951_1_1576 p) (ec59007_951_1_3187 p)

private theorem ec59007_951_1_3190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1551 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1686 p).2.2.2.2.2.2.1 (ec59007_951_1_3189 p)

private theorem ec59007_951_1_3195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (ec59007_951_1_102 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1447 ec59007_951_1_1421) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3084 p ec59007_951_1_1421 (ec59007_951_1_102 p) (ec59007_951_1_3074 p) (ec59007_951_1_3083 p)

private theorem ec59007_951_1_3196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_1421 (ec59007_951_1_3074 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_1421 (ec59007_951_1_102 p) (ec59007_951_1_3074 p) (ec59007_951_1_3083 p)

private theorem ec59007_951_1_3197 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_1365 (ec59007_951_1_3112 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_1365 (ec59007_951_1_102 p) (ec59007_951_1_3112 p) (ec59007_951_1_3123 p)

private theorem ec59007_951_1_3198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1383 (ec59007_951_1_3113 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_1383 (ec59007_951_1_975 p) (ec59007_951_1_3113 p) (ec59007_951_1_3138 p)

private theorem ec59007_951_1_3199 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_1444 (ec59007_951_1_3115 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_1444 (ec59007_951_1_904 p) (ec59007_951_1_3115 p) (ec59007_951_1_3153 p)

private theorem ec59007_951_1_3203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_102 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_243 p) (ec59007_951_1_102 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_1181 (ec59007_951_1_243 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_90 ec59007_951_1_1181 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 (Nat.add ec59007_951_1_855 ec59007_951_1_1386) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_90 (nat_lit 0) (ec59007_951_1_326 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_951_1_1179) (ec59007_951_1_1194 (nat_lit 1) ec59007_951_1_90 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) ec59007_951_1_2285) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_1202 ec59007_951_1_855 ec59007_951_1_1386 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1179 ec59007_951_1_785 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1179 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_97 (nat_lit 0) ec59007_951_1_734 ec59007_951_1_1209 (ec59007_951_1_1183 ec59007_951_1_107 ec59007_951_1_97 ec59007_951_1_858 ec59007_951_1_1190) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_910 ec59007_951_1_97 ec59007_951_1_3026 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec59007_951_1_97 ec59007_951_1_910 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))) (ec59007_951_1_1202 ec59007_951_1_733 ec59007_951_1_1166 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_951_1_1179 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_94 (nat_lit 0) ec59007_951_1_547 ec59007_951_1_1209 (ec59007_951_1_1183 ec59007_951_1_75 ec59007_951_1_94 ec59007_951_1_397 ec59007_951_1_2014) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853 (Nat.add ec59007_951_1_751 ec59007_951_1_868) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_94 (nat_lit 0) (ec59007_951_1_177 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_951_1_1009) (ec59007_951_1_1006 (nat_lit 1) ec59007_951_1_94 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec59007_951_1_1648) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1009 ec59007_951_1_751 ec59007_951_1_868 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1009 ec59007_951_1_508 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1009 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_92 (nat_lit 0) ec59007_951_1_443 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_951_1_1009) (ec59007_951_1_988 ec59007_951_1_68 ec59007_951_1_92 ec59007_951_1_398 ec59007_951_1_1003) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151 (Nat.add ec59007_951_1_637 ec59007_951_1_916) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_92 (nat_lit 0) (ec59007_951_1_209 ec59007_951_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_951_1_1253) (ec59007_951_1_1245 ec59007_951_1_45 ec59007_951_1_92 ec59007_951_1_1014 ec59007_951_1_1247) (nat_lit 255) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1253 ec59007_951_1_637 ec59007_951_1_916 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1253 ec59007_951_1_447 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1253 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_910 (nat_lit 0) ec59007_951_1_234 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_951_1_1253) (ec59007_951_1_1258 (nat_lit 1) ec59007_951_1_910 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec59007_951_1_2089) ec59007_951_1_3026)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_951_1_1253 ec59007_951_1_931 ec59007_951_1_204 ec59007_951_1_452 ec59007_951_1_589 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1253 ec59007_951_1_910 ec59007_951_1_267 (nat_lit 594) (ec59007_951_1_1245 (nat_lit 1) ec59007_951_1_910 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec59007_951_1_2089)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1253 ec59007_951_1_92 ec59007_951_1_408 (nat_lit 256) (ec59007_951_1_1258 ec59007_951_1_45 ec59007_951_1_92 ec59007_951_1_1014 ec59007_951_1_1247)) ec59007_951_1_649))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_951_1_1009 ec59007_951_1_181 ec59007_951_1_94 ec59007_951_1_569 ec59007_951_1_251 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1009 ec59007_951_1_92 ec59007_951_1_459 (nat_lit 10) (ec59007_951_1_1006 ec59007_951_1_68 ec59007_951_1_92 ec59007_951_1_398 ec59007_951_1_1003)) (ec59007_951_1_988 (nat_lit 1) ec59007_951_1_94 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec59007_951_1_1648) ec59007_951_1_286))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_951_1_1179 ec59007_951_1_573 ec59007_951_1_90 ec59007_951_1_1025 ec59007_951_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec59007_951_1_1179 ec59007_951_1_173 ec59007_951_1_94 ec59007_951_1_787 ec59007_951_1_512 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1179 ec59007_951_1_97 ec59007_951_1_693 (nat_lit 10) (ec59007_951_1_1194 ec59007_951_1_107 ec59007_951_1_97 ec59007_951_1_858 ec59007_951_1_1190)) (ec59007_951_1_1194 ec59007_951_1_75 ec59007_951_1_94 ec59007_951_1_397 ec59007_951_1_2014)) (ec59007_951_1_1183 (nat_lit 1) ec59007_951_1_90 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) ec59007_951_1_2285) ec59007_951_1_647)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec59007_951_1_1181 ec59007_951_1_90 ec59007_951_1_1687)) (ec59007_951_1_3063 p)) (ec59007_951_1_1062 p)

private theorem ec59007_951_1_3206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_1391 (ec59007_951_1_3060 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_1391 (ec59007_951_1_1755 p) (ec59007_951_1_3060 p) (ec59007_951_1_3196 p)

private theorem ec59007_951_1_3210 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1442 (Nat.add ec59007_951_1_1160 ec59007_951_1_1887) (Bool.or Bool.true Bool.true) :=
  ec59007_951_1_1460 ec59007_951_1_1160 ec59007_951_1_1887 Bool.true Bool.true (ec59007_951_1_1463 ec59007_951_1_1124 Bool.true (nat_lit 12799) (ec59007_951_1_1461 ec59007_951_1_327 ec59007_951_1_186 ec59007_951_1_738 ec59007_951_1_860 (ec59007_951_1_1721 (nat_lit 69) ec59007_951_1_2741) (ec59007_951_1_1464 ec59007_951_1_97 ec59007_951_1_824 (nat_lit 100) (ec59007_951_1_1453 ec59007_951_1_245 ec59007_951_1_97 ec59007_951_1_1103 ec59007_951_1_1456)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 (Nat.add ec59007_951_1_998 ec59007_951_1_1052) ec59007_951_1_327 ec59007_951_1_186 (Nat.mul (nat_lit 69) ec59007_951_1_383) (Nat.mul (nat_lit 100) ec59007_951_1_722) (ec59007_951_1_1508 ec59007_951_1_168 ec59007_951_1_383 (nat_lit 69) (ec59007_951_1_1484 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_951_1_2615)) (ec59007_951_1_1498 ec59007_951_1_97 ec59007_951_1_722 (nat_lit 100) (ec59007_951_1_1490 ec59007_951_1_118 ec59007_951_1_97 ec59007_951_1_1167 ec59007_951_1_1473)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1469 ec59007_951_1_998 ec59007_951_1_1052 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1469 ec59007_951_1_327 ec59007_951_1_950 ec59007_951_1_500 ec59007_951_1_702 (ec59007_951_1_1498 ec59007_951_1_168 ec59007_951_1_438 (nat_lit 69) (ec59007_951_1_1490 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_951_1_2615)) (ec59007_951_1_1508 ec59007_951_1_910 ec59007_951_1_595 (nat_lit 100) (ec59007_951_1_1484 ec59007_951_1_29 ec59007_951_1_910 ec59007_951_1_492 ec59007_951_1_2296)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1469 ec59007_951_1_999 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_951_1_1469 ec59007_951_1_910 ec59007_951_1_97 ec59007_951_1_555 ec59007_951_1_717 (ec59007_951_1_1490 ec59007_951_1_29 ec59007_951_1_910 ec59007_951_1_492 ec59007_951_1_2296) (ec59007_951_1_1484 ec59007_951_1_118 ec59007_951_1_97 ec59007_951_1_1167 ec59007_951_1_1473) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec59007_951_1_1460 ec59007_951_1_1135 ec59007_951_1_1402 Bool.true Bool.false (ec59007_951_1_1463 ec59007_951_1_1092 Bool.true (nat_lit 99) (ec59007_951_1_1461 ec59007_951_1_318 ec59007_951_1_199 ec59007_951_1_701 ec59007_951_1_838 (ec59007_951_1_1721 (nat_lit 20493) ec59007_951_1_2741) (ec59007_951_1_1464 ec59007_951_1_94 ec59007_951_1_804 (nat_lit 1280) (ec59007_951_1_1453 ec59007_951_1_108 ec59007_951_1_94 ec59007_951_1_891 ec59007_951_1_2268)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 (Nat.add ec59007_951_1_1080 ec59007_951_1_1084) ec59007_951_1_318 ec59007_951_1_199 (Nat.mul (nat_lit 20493) ec59007_951_1_382) (Nat.mul (nat_lit 1280) ec59007_951_1_624) (ec59007_951_1_1235 ec59007_951_1_168 ec59007_951_1_382 (nat_lit 20493) (ec59007_951_1_1218 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_951_1_2337)) (ec59007_951_1_1228 ec59007_951_1_94 ec59007_951_1_624 (nat_lit 1280) (ec59007_951_1_1217 ec59007_951_1_37 ec59007_951_1_94 ec59007_951_1_507 ec59007_951_1_2051)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1224 ec59007_951_1_1080 ec59007_951_1_1084 Bool.true Bool.false (ec59007_951_1_1227 ec59007_951_1_1027 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1224 ec59007_951_1_318 ec59007_951_1_196 ec59007_951_1_564 ec59007_951_1_777 (ec59007_951_1_1228 ec59007_951_1_168 ec59007_951_1_448 (nat_lit 20493) (ec59007_951_1_1217 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_951_1_2337)) (ec59007_951_1_1235 ec59007_951_1_92 ec59007_951_1_696 (nat_lit 12800) (ec59007_951_1_1218 ec59007_951_1_161 ec59007_951_1_92 ec59007_951_1_898 ec59007_951_1_1220)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 (Nat.add ec59007_951_1_1044 ec59007_951_1_1109) ec59007_951_1_318 ec59007_951_1_196 (Nat.mul (nat_lit 20493) ec59007_951_1_388) (Nat.mul (nat_lit 12800) ec59007_951_1_664) (ec59007_951_1_1502 ec59007_951_1_168 ec59007_951_1_388 (nat_lit 20493) (ec59007_951_1_1478 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_951_1_2618)) (ec59007_951_1_1505 ec59007_951_1_92 ec59007_951_1_664 (nat_lit 12800) (ec59007_951_1_1470 ec59007_951_1_151 ec59007_951_1_92 ec59007_951_1_1170 ec59007_951_1_1471)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1488 ec59007_951_1_1044 ec59007_951_1_1109 Bool.true Bool.false (ec59007_951_1_1504 ec59007_951_1_997 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1488 ec59007_951_1_327 ec59007_951_1_950 ec59007_951_1_613 ec59007_951_1_690 (ec59007_951_1_1505 ec59007_951_1_168 ec59007_951_1_462 (nat_lit 69) (ec59007_951_1_1470 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_951_1_2618)) (ec59007_951_1_1502 ec59007_951_1_910 ec59007_951_1_622 (nat_lit 100) (ec59007_951_1_1478 ec59007_951_1_54 ec59007_951_1_910 ec59007_951_1_621 ec59007_951_1_2295)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec59007_951_1_1504 ec59007_951_1_1056 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_951_1_1488 ec59007_951_1_931 ec59007_951_1_204 ec59007_951_1_713 ec59007_951_1_794 (ec59007_951_1_1505 ec59007_951_1_910 ec59007_951_1_522 (nat_lit 594) (ec59007_951_1_1470 ec59007_951_1_54 ec59007_951_1_910 ec59007_951_1_621 ec59007_951_1_2295)) (ec59007_951_1_1502 ec59007_951_1_92 ec59007_951_1_698 (nat_lit 256) (ec59007_951_1_1478 ec59007_951_1_151 ec59007_951_1_92 ec59007_951_1_1170 ec59007_951_1_1471)) ec59007_951_1_649)))))) (ec59007_951_1_1227 ec59007_951_1_1021 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_951_1_1224 ec59007_951_1_181 ec59007_951_1_94 ec59007_951_1_776 ec59007_951_1_607 (ec59007_951_1_1228 ec59007_951_1_92 ec59007_951_1_725 (nat_lit 10) (ec59007_951_1_1217 ec59007_951_1_161 ec59007_951_1_92 ec59007_951_1_898 ec59007_951_1_1220)) (ec59007_951_1_1218 ec59007_951_1_37 ec59007_951_1_94 ec59007_951_1_507 ec59007_951_1_2051) ec59007_951_1_286)))))) (ec59007_951_1_1463 ec59007_951_1_1358 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_951_1_1442 ec59007_951_1_573 ec59007_951_1_90 ec59007_951_1_1149 ec59007_951_1_679 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec59007_951_1_1442 ec59007_951_1_173 ec59007_951_1_94 ec59007_951_1_883 ec59007_951_1_763 (ec59007_951_1_1465 ec59007_951_1_97 ec59007_951_1_833 (nat_lit 10) (ec59007_951_1_1446 ec59007_951_1_245 ec59007_951_1_97 ec59007_951_1_1103 ec59007_951_1_1456)) (ec59007_951_1_1446 ec59007_951_1_108 ec59007_951_1_94 ec59007_951_1_891 ec59007_951_1_2268)) (ec59007_951_1_1453 ec59007_951_1_66 ec59007_951_1_90 ec59007_951_1_584 ec59007_951_1_2580) ec59007_951_1_647)))

private theorem ec59007_951_1_3217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_1321 (ec59007_951_1_3081 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_1321 (ec59007_951_1_2426 p) (ec59007_951_1_3081 p) (ec59007_951_1_3197 p)

private theorem ec59007_951_1_3223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_242 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 ec59007_951_1_1354) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p ec59007_951_1_1354 (ec59007_951_1_242 p) (ec59007_951_1_3110 p) (ec59007_951_1_3198 p)

private theorem ec59007_951_1_3224 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1354 (ec59007_951_1_3110 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_1354 (ec59007_951_1_242 p) (ec59007_951_1_3110 p) (ec59007_951_1_3198 p)

private theorem ec59007_951_1_3225 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (ec59007_951_1_242 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_1354) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_1354 (ec59007_951_1_242 p) (ec59007_951_1_3110 p) (ec59007_951_1_3198 p)

private theorem ec59007_951_1_3228 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (ec59007_951_1_102 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1476 ec59007_951_1_1404) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3154 p ec59007_951_1_1404 (ec59007_951_1_102 p) (ec59007_951_1_3111 p) (ec59007_951_1_3199 p)

private theorem ec59007_951_1_3229 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_1404 (ec59007_951_1_3111 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_1404 (ec59007_951_1_102 p) (ec59007_951_1_3111 p) (ec59007_951_1_3199 p)

private theorem ec59007_951_1_3234 :
    @LT.lt Real Real.instLT ec59007_951_1_290 ec59007_951_1_195 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 (Nat.add ec59007_951_1_1160 ec59007_951_1_1887) ec59007_951_1_290 ec59007_951_1_195 (Nat.mul (nat_lit 5865) ec59007_951_1_505) (Nat.mul (nat_lit 256) ec59007_951_1_681) (ec59007_951_1_1464 ec59007_951_1_168 ec59007_951_1_505 (nat_lit 5865) (ec59007_951_1_1453 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_951_1_2678)) (ec59007_951_1_1465 ec59007_951_1_90 ec59007_951_1_681 (nat_lit 256) (ec59007_951_1_1446 ec59007_951_1_66 ec59007_951_1_90 ec59007_951_1_584 ec59007_951_1_2580)) (nat_lit 499) ((by decide +kernel)) ec59007_951_1_3210

private theorem ec59007_951_1_3237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (ec59007_951_1_315 p) ec59007_951_1_1639 → @Eq Real (ec59007_951_1_315 p) (ec59007_951_1_175 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1993 ec59007_951_1_1639) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3127 p (ec59007_951_1_175 p) (ec59007_951_1_315 p) ec59007_951_1_1993 ec59007_951_1_1639 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec59007_951_1_3120 p) (ec59007_951_1_102 p) ec59007_951_1_1993 (ec59007_951_1_3119 p ec59007_951_1_1365 (ec59007_951_1_102 p) (ec59007_951_1_3112 p) (ec59007_951_1_3123 p)))

private theorem ec59007_951_1_3239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) ec59007_951_1_954 ec59007_951_1_1607 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1755 p) ec59007_951_1_954) (Nat.add ec59007_951_1_2037 ec59007_951_1_1607) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3091 p (ec59007_951_1_1755 p) ec59007_951_1_954 ec59007_951_1_2037 ec59007_951_1_1607 (ec59007_951_1_3084 p ec59007_951_1_1391 (ec59007_951_1_1755 p) (ec59007_951_1_3060 p) (ec59007_951_1_3196 p))

private theorem ec59007_951_1_3243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (ec59007_951_1_1697 p) ec59007_951_1_2222 → @Eq Real (ec59007_951_1_1755 p) (ec59007_951_1_1697 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2032 ec59007_951_1_2222) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3089 p (ec59007_951_1_1755 p) (ec59007_951_1_1697 p) ec59007_951_1_2032 ec59007_951_1_2222 (ec59007_951_1_3082 p ec59007_951_1_1391 (ec59007_951_1_1755 p) (ec59007_951_1_3060 p) (ec59007_951_1_3196 p))

private theorem ec59007_951_1_3244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2199 p) (Nat.add ec59007_951_1_764 ec59007_951_1_1157) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2206 p ec59007_951_1_764 ec59007_951_1_1157 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_2199 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_102 p) (nat_lit 0) ec59007_951_1_731 (ec59007_951_1_2204 p) (ec59007_951_1_2197 p ec59007_951_1_156 (ec59007_951_1_102 p) (ec59007_951_1_2077 p) (ec59007_951_1_2193 p)) (ec59007_951_1_3203 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_2199 p) (ec59007_951_1_1409 p) (ec59007_951_1_1501 p) ec59007_951_1_992 ec59007_951_1_399 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_951_1_2199 p) (ec59007_951_1_1316 p) (ec59007_951_1_102 p) ec59007_951_1_554 ec59007_951_1_684 (ec59007_951_1_2194 p ec59007_951_1_19 (ec59007_951_1_1316 p) (ec59007_951_1_1585 p) (ec59007_951_1_2772 p)) (ec59007_951_1_2194 p ec59007_951_1_156 (ec59007_951_1_102 p) (ec59007_951_1_2077 p) (ec59007_951_1_2193 p))) (ec59007_951_1_2197 p (nat_lit 1) (ec59007_951_1_1501 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec59007_951_1_2887 p)) (ec59007_951_1_1401 p))

private theorem ec59007_951_1_3250 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1745 (Nat.add ec59007_951_1_502 ec59007_951_1_737) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1745 ec59007_951_1_290 ec59007_951_1_195 ec59007_951_1_502 ec59007_951_1_737 (ec59007_951_1_1760 ec59007_951_1_168 ec59007_951_1_374 (nat_lit 5865) (ec59007_951_1_1742 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec59007_951_1_2672)) (ec59007_951_1_1757 ec59007_951_1_90 ec59007_951_1_516 (nat_lit 256) (ec59007_951_1_1743 ec59007_951_1_11 ec59007_951_1_90 ec59007_951_1_538 ec59007_951_1_2523)) ec59007_951_1_3234

private theorem ec59007_951_1_3251 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1745 ec59007_951_1_1049 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1745 (Nat.add ec59007_951_1_983 ec59007_951_1_1049) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1745 ec59007_951_1_983 ec59007_951_1_1049 Bool.true Bool.false ec59007_951_1_3250

private theorem ec59007_951_1_3257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_1360 (ec59007_951_1_3053 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_1360 (ec59007_951_1_975 p) (ec59007_951_1_3053 p) (ec59007_951_1_3206 p)

private theorem ec59007_951_1_3266 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1745 (Nat.add ec59007_951_1_983 ec59007_951_1_1049) (Bool.or Bool.true Bool.false) :=
  ec59007_951_1_3251 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1745 ec59007_951_1_994 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_951_1_1745 ec59007_951_1_90 ec59007_951_1_1181 ec59007_951_1_515 ec59007_951_1_715 (ec59007_951_1_1742 ec59007_951_1_11 ec59007_951_1_90 ec59007_951_1_538 ec59007_951_1_2523) (ec59007_951_1_1743 ec59007_951_1_134 ec59007_951_1_1181 ec59007_951_1_894 ec59007_951_1_1741) ec59007_951_1_1687))

private theorem ec59007_951_1_3272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec59007_951_1_242 p))) (Nat.mul (nat_lit 6) ec59007_951_1_2010) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3143 p (ec59007_951_1_242 p) ec59007_951_1_2010 (nat_lit 6) (ec59007_951_1_3223 p)

private theorem ec59007_951_1_3274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_102 p))) ec59007_951_1_2058 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec59007_951_1_3156 p) (ec59007_951_1_102 p) ec59007_951_1_2058 (ec59007_951_1_3228 p)

private theorem ec59007_951_1_3279 :
    @LT.lt Real Real.instLT ec59007_951_1_290 ec59007_951_1_1219 :=
  ec59007_951_1_463 ec59007_951_1_1624 ec59007_951_1_1431 ec59007_951_1_290 ec59007_951_1_1219 ec59007_951_1_606 ec59007_951_1_810 (ec59007_951_1_1757 ec59007_951_1_168 ec59007_951_1_405 (nat_lit 5865) (ec59007_951_1_1743 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec59007_951_1_2672)) (ec59007_951_1_1760 ec59007_951_1_1181 ec59007_951_1_699 (nat_lit 256) (ec59007_951_1_1742 ec59007_951_1_134 ec59007_951_1_1181 ec59007_951_1_894 ec59007_951_1_1741)) (nat_lit 0) ((by decide +kernel)) ec59007_951_1_3266

private theorem ec59007_951_1_3291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (ec59007_951_1_242 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1377 ec59007_951_1_1294) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3119 p ec59007_951_1_1294 (ec59007_951_1_242 p) (ec59007_951_1_3077 p) (ec59007_951_1_3217 p)

private theorem ec59007_951_1_3292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_1294 (ec59007_951_1_3077 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_1294 (ec59007_951_1_242 p) (ec59007_951_1_3077 p) (ec59007_951_1_3217 p)

private theorem ec59007_951_1_3294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1780 p) (Nat.add ec59007_951_1_502 ec59007_951_1_784) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_1780 p) ec59007_951_1_290 ec59007_951_1_1219 ec59007_951_1_502 ec59007_951_1_784 (ec59007_951_1_1790 p ec59007_951_1_168 ec59007_951_1_374 (nat_lit 5865) (ec59007_951_1_1783 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_951_1_2687 p))) (ec59007_951_1_1789 p ec59007_951_1_1181 ec59007_951_1_715 (nat_lit 256) (ec59007_951_1_1771 p ec59007_951_1_134 ec59007_951_1_1181 (ec59007_951_1_949 p) (ec59007_951_1_1775 p))) ec59007_951_1_3279

private theorem ec59007_951_1_3299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1780 p) ec59007_951_1_1054 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1780 p) (Nat.add ec59007_951_1_1038 ec59007_951_1_1054) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_1780 p) ec59007_951_1_1038 ec59007_951_1_1054 Bool.true Bool.false (ec59007_951_1_3294 p)

private theorem ec59007_951_1_3300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (ec59007_951_1_942 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_1323) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_1323 (ec59007_951_1_942 p) (ec59007_951_1_3104 p) (ec59007_951_1_3224 p)

private theorem ec59007_951_1_3301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1323 (ec59007_951_1_3104 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_1323 (ec59007_951_1_942 p) (ec59007_951_1_3104 p) (ec59007_951_1_3224 p)

private theorem ec59007_951_1_3302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_942 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 ec59007_951_1_1323) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p ec59007_951_1_1323 (ec59007_951_1_942 p) (ec59007_951_1_3104 p) (ec59007_951_1_3224 p)

private theorem ec59007_951_1_3303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_1374 (ec59007_951_1_3106 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_1374 (ec59007_951_1_975 p) (ec59007_951_1_3106 p) (ec59007_951_1_3229 p)

private theorem ec59007_951_1_3306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_975 p) ec59007_951_1_2021 → @Eq Real (ec59007_951_1_975 p) (ec59007_951_1_431 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2027 ec59007_951_1_2021) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3145 p (ec59007_951_1_431 p) (ec59007_951_1_975 p) ec59007_951_1_2027 ec59007_951_1_2021 (ec59007_951_1_3272 p)

private theorem ec59007_951_1_3309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (ec59007_951_1_315 p) ec59007_951_1_1693 → @Eq Real (ec59007_951_1_315 p) (ec59007_951_1_175 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_2058 ec59007_951_1_1693) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3162 p (ec59007_951_1_175 p) (ec59007_951_1_315 p) ec59007_951_1_2058 ec59007_951_1_1693 (ec59007_951_1_3274 p)

private theorem ec59007_951_1_3311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (ec59007_951_1_242 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1447 ec59007_951_1_1328) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3084 p ec59007_951_1_1328 (ec59007_951_1_242 p) (ec59007_951_1_3047 p) (ec59007_951_1_3257 p)

private theorem ec59007_951_1_3312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_1328 (ec59007_951_1_3047 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_1328 (ec59007_951_1_242 p) (ec59007_951_1_3047 p) (ec59007_951_1_3257 p)

private theorem ec59007_951_1_3331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2199 p) (Nat.add ec59007_951_1_739 ec59007_951_1_1389) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2206 p ec59007_951_1_739 ec59007_951_1_1389 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_2199 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_1316 p) (nat_lit 0) ec59007_951_1_519 (ec59007_951_1_2204 p) (ec59007_951_1_2197 p ec59007_951_1_19 (ec59007_951_1_1316 p) (ec59007_951_1_1585 p) (ec59007_951_1_2772 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2016 p) (ec59007_951_1_813 ec59007_951_1_1357) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_1316 p) (nat_lit 0) ec59007_951_1_442 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_951_1_2074 p)) (ec59007_951_1_2072 p (nat_lit 1) (ec59007_951_1_1316 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec59007_951_1_2841 p)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec59007_951_1_2078 p ec59007_951_1_764 ec59007_951_1_1357 Bool.false Bool.false (ec59007_951_1_2082 p (ec59007_951_1_1129 p) (nat_lit 0) ec59007_951_1_731 (ec59007_951_1_2081 p) (ec59007_951_1_2075 p ec59007_951_1_156 (ec59007_951_1_1129 p) (ec59007_951_1_1634 p) (ec59007_951_1_2073 p)) (ec59007_951_1_1315 p)) (ec59007_951_1_2078 p ec59007_951_1_739 ec59007_951_1_1153 Bool.false Bool.false (ec59007_951_1_2082 p (ec59007_951_1_288 p) (nat_lit 0) ec59007_951_1_519 (ec59007_951_1_2081 p) (ec59007_951_1_2075 p ec59007_951_1_19 (ec59007_951_1_288 p) (ec59007_951_1_1393 p) (ec59007_951_1_2709 p)) (ec59007_951_1_2061 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_2074 p) (ec59007_951_1_1252 p) (ec59007_951_1_1316 p) ec59007_951_1_993 ec59007_951_1_399 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_951_1_2074 p) (ec59007_951_1_1129 p) (ec59007_951_1_288 p) ec59007_951_1_684 ec59007_951_1_554 (ec59007_951_1_2072 p ec59007_951_1_156 (ec59007_951_1_1129 p) (ec59007_951_1_1634 p) (ec59007_951_1_2073 p)) (ec59007_951_1_2072 p ec59007_951_1_19 (ec59007_951_1_288 p) (ec59007_951_1_1393 p) (ec59007_951_1_2709 p))) (ec59007_951_1_2075 p (nat_lit 1) (ec59007_951_1_1316 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec59007_951_1_2841 p)) (ec59007_951_1_1238 p)))))) (ec59007_951_1_3244 p)

private theorem ec59007_951_1_3334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1780 p) (Nat.add ec59007_951_1_1038 ec59007_951_1_1054) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3299 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_1780 p) ec59007_951_1_1008 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_1780 p) ec59007_951_1_1181 (ec59007_951_1_243 p) ec59007_951_1_699 ec59007_951_1_516 (ec59007_951_1_1783 p ec59007_951_1_134 ec59007_951_1_1181 (ec59007_951_1_949 p) (ec59007_951_1_1775 p)) (ec59007_951_1_1771 p ec59007_951_1_11 (ec59007_951_1_243 p) ec59007_951_1_538 (ec59007_951_1_2550 p)) (ec59007_951_1_3063 p)))

private theorem ec59007_951_1_3350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_1501 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_435 (ec59007_951_1_2133 p) ec59007_951_1_1628 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_1501 p) (nat_lit 0) ec59007_951_1_442 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_951_1_2199 p)) (ec59007_951_1_2194 p (nat_lit 1) (ec59007_951_1_1501 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec59007_951_1_2887 p)) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_3331 p)

private theorem ec59007_951_1_3351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_290 (ec59007_951_1_381 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_463 (ec59007_951_1_1669 p) (Nat.add ec59007_951_1_1038 ec59007_951_1_1054) ec59007_951_1_290 (ec59007_951_1_381 p) ec59007_951_1_606 (Nat.mul (nat_lit 256) ec59007_951_1_515) (ec59007_951_1_1789 p ec59007_951_1_168 ec59007_951_1_405 (nat_lit 5865) (ec59007_951_1_1771 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_951_1_2687 p))) (ec59007_951_1_1790 p (ec59007_951_1_243 p) ec59007_951_1_515 (nat_lit 256) (ec59007_951_1_1783 p ec59007_951_1_11 (ec59007_951_1_243 p) ec59007_951_1_538 (ec59007_951_1_2550 p))) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_3334 p)

private theorem ec59007_951_1_3353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_1262 (ec59007_951_1_3073 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_1262 (ec59007_951_1_964 p) (ec59007_951_1_3073 p) (ec59007_951_1_3292 p)

private theorem ec59007_951_1_3354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_964 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1377 ec59007_951_1_1262) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3122 p ec59007_951_1_1262 (ec59007_951_1_964 p) (ec59007_951_1_3073 p) (ec59007_951_1_3292 p)

private theorem ec59007_951_1_3360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_964 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1447 ec59007_951_1_1303) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3082 p ec59007_951_1_1303 (ec59007_951_1_964 p) (ec59007_951_1_3043 p) (ec59007_951_1_3312 p)

private theorem ec59007_951_1_3361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_1303 (ec59007_951_1_3043 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_1303 (ec59007_951_1_964 p) (ec59007_951_1_3043 p) (ec59007_951_1_3312 p)

private theorem ec59007_951_1_3364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_1159 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 ec59007_951_1_1312) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p ec59007_951_1_1312 (ec59007_951_1_1159 p) (ec59007_951_1_3098 p) (ec59007_951_1_3301 p)

private theorem ec59007_951_1_3365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (ec59007_951_1_1159 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_1312) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_1312 (ec59007_951_1_1159 p) (ec59007_951_1_3098 p) (ec59007_951_1_3301 p)

private theorem ec59007_951_1_3366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1312 (ec59007_951_1_3098 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_1312 (ec59007_951_1_1159 p) (ec59007_951_1_3098 p) (ec59007_951_1_3301 p)

private theorem ec59007_951_1_3372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1604 p) (Nat.add ec59007_951_1_616 ec59007_951_1_778) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_1604 p) ec59007_951_1_290 (ec59007_951_1_381 p) ec59007_951_1_616 ec59007_951_1_778 (ec59007_951_1_1613 p ec59007_951_1_168 ec59007_951_1_451 (nat_lit 5865) (ec59007_951_1_1600 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec59007_951_1_2657 p))) (ec59007_951_1_1614 p (ec59007_951_1_243 p) ec59007_951_1_714 (nat_lit 256) (ec59007_951_1_1588 p ec59007_951_1_110 (ec59007_951_1_243 p) (ec59007_951_1_1216 p) (ec59007_951_1_1584 p))) (ec59007_951_1_3351 p)

private theorem ec59007_951_1_3373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1604 p) (Nat.mul (Nat.succ (nat_lit 299)) ec59007_951_1_1028) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1617 p ec59007_951_1_1028 Bool.true (nat_lit 299) (ec59007_951_1_3372 p)

private theorem ec59007_951_1_3378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_2426 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1476 ec59007_951_1_1356) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3152 p ec59007_951_1_1356 (ec59007_951_1_2426 p) (ec59007_951_1_3075 p) (ec59007_951_1_3303 p)

private theorem ec59007_951_1_3380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_1356 (ec59007_951_1_3075 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_1356 (ec59007_951_1_2426 p) (ec59007_951_1_3075 p) (ec59007_951_1_3303 p)

private theorem ec59007_951_1_3381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1604 p) ec59007_951_1_1079 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1604 p) (Nat.add ec59007_951_1_1082 ec59007_951_1_1079) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_1604 p) ec59007_951_1_1082 ec59007_951_1_1079 Bool.true Bool.false (ec59007_951_1_3373 p)

private theorem ec59007_951_1_3389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1604 p) (Nat.add ec59007_951_1_1082 ec59007_951_1_1079) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3381 p (ec59007_951_1_1617 p ec59007_951_1_1043 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_1604 p) (ec59007_951_1_455 p) (ec59007_951_1_971 p) ec59007_951_1_765 ec59007_951_1_529 (ec59007_951_1_1613 p (ec59007_951_1_243 p) ec59007_951_1_732 (nat_lit 300) (ec59007_951_1_1600 p ec59007_951_1_110 (ec59007_951_1_243 p) (ec59007_951_1_1216 p) (ec59007_951_1_1584 p))) (ec59007_951_1_1588 p ec59007_951_1_27 (ec59007_951_1_971 p) ec59007_951_1_579 (ec59007_951_1_2398 p)) (ec59007_951_1_818 p)))

private theorem ec59007_951_1_3391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2644 p) (Nat.add (nat_lit 0) ec59007_951_1_519) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_2644 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_1501 p) (nat_lit 0) ec59007_951_1_519 (ec59007_951_1_2646 p) (ec59007_951_1_2641 p ec59007_951_1_19 (ec59007_951_1_1501 p) (ec59007_951_1_2152 p) (ec59007_951_1_2925 p)) (ec59007_951_1_3350 p)

private theorem ec59007_951_1_3401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2644 p) ec59007_951_1_1389 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2644 p) (Nat.add ec59007_951_1_739 ec59007_951_1_1389) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2645 p ec59007_951_1_739 ec59007_951_1_1389 Bool.true Bool.false (ec59007_951_1_3391 p)

private theorem ec59007_951_1_3405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_951_1_964 p))) (Nat.mul (nat_lit 65536) ec59007_951_1_1946) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3130 p (ec59007_951_1_964 p) ec59007_951_1_1946 (nat_lit 65536) (ec59007_951_1_3354 p)

private theorem ec59007_951_1_3410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_951_1_964 p))) (Nat.mul (nat_lit 65536) ec59007_951_1_1998) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3095 p (ec59007_951_1_964 p) ec59007_951_1_1998 (nat_lit 65536) (ec59007_951_1_3360 p)

private theorem ec59007_951_1_3416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_332 (ec59007_951_1_1013 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) (Nat.add ec59007_951_1_1082 ec59007_951_1_1079) ec59007_951_1_332 (ec59007_951_1_1013 p) (Nat.mul (nat_lit 439875) ec59007_951_1_428) (Nat.mul (nat_lit 64) ec59007_951_1_498) (ec59007_951_1_1614 p ec59007_951_1_168 ec59007_951_1_428 (nat_lit 439875) (ec59007_951_1_1588 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec59007_951_1_2657 p))) (ec59007_951_1_1613 p (ec59007_951_1_971 p) ec59007_951_1_498 (nat_lit 64) (ec59007_951_1_1600 p ec59007_951_1_27 (ec59007_951_1_971 p) ec59007_951_1_579 (ec59007_951_1_2398 p))) (nat_lit 3) ((by decide +kernel)) (ec59007_951_1_3389 p)

private theorem ec59007_951_1_3424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_951_1_1159 p))) (Nat.mul (nat_lit 65536) ec59007_951_1_1980) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3143 p (ec59007_951_1_1159 p) ec59007_951_1_1980 (nat_lit 65536) (ec59007_951_1_3364 p)

private theorem ec59007_951_1_3436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_975 p) (ec59007_951_1_431 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2027 ec59007_951_1_2021) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3306 p (ec59007_951_1_3139 p ec59007_951_1_1383 (ec59007_951_1_975 p) (ec59007_951_1_3113 p) (ec59007_951_1_3138 p))

private theorem ec59007_951_1_3437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2027 ec59007_951_1_2021) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3436 p (ec59007_951_1_817 p)

private theorem ec59007_951_1_3440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_1267 (ec59007_951_1_3039 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_1267 (ec59007_951_1_243 p) (ec59007_951_1_3039 p) (ec59007_951_1_3361 p)

private theorem ec59007_951_1_3443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2346 p) ec59007_951_1_947) ec59007_951_1_2230 → @LE.le Real Real.instLE (ec59007_951_1_2426 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2346 p) ec59007_951_1_947) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_2036 ec59007_951_1_2230) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3157 p (ec59007_951_1_2426 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2346 p) ec59007_951_1_947) ec59007_951_1_2036 ec59007_951_1_2230 (ec59007_951_1_3378 p)

private theorem ec59007_951_1_3452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_1229 (ec59007_951_1_3071 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_1229 (ec59007_951_1_243 p) (ec59007_951_1_3071 p) (ec59007_951_1_3353 p)

private theorem ec59007_951_1_3457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) (Nat.add ec59007_951_1_716 ec59007_951_1_863) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1969 p ec59007_951_1_332 (ec59007_951_1_1013 p) ec59007_951_1_716 ec59007_951_1_863 (ec59007_951_1_1965 p ec59007_951_1_168 ec59007_951_1_567 (nat_lit 439875) (ec59007_951_1_1956 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec59007_951_1_2851 p))) (ec59007_951_1_1961 p (ec59007_951_1_971 p) ec59007_951_1_830 (nat_lit 64) (ec59007_951_1_1959 p ec59007_951_1_227 (ec59007_951_1_971 p) ec59007_951_1_1395 (ec59007_951_1_1958 p))) (ec59007_951_1_3416 p)

private theorem ec59007_951_1_3459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) (Nat.mul (Nat.succ (nat_lit 9)) ec59007_951_1_1122) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1976 p ec59007_951_1_1122 Bool.true (nat_lit 9) (ec59007_951_1_3457 p)

private theorem ec59007_951_1_3462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) ec59007_951_1_815 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) (Nat.add ec59007_951_1_1161 ec59007_951_1_815) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1966 p ec59007_951_1_1161 ec59007_951_1_815 Bool.true Bool.true (ec59007_951_1_3459 p)

private theorem ec59007_951_1_3467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (ec59007_951_1_1089 p) ec59007_951_1_2242 → @LT.lt Real Real.instLT (ec59007_951_1_1016 p) (ec59007_951_1_1089 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2007 ec59007_951_1_2242) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3088 p (ec59007_951_1_1016 p) (ec59007_951_1_1089 p) ec59007_951_1_2007 ec59007_951_1_2242 (ec59007_951_1_3410 p)

private theorem ec59007_951_1_3469 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (ec59007_951_1_2522 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_1263) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_1263 (ec59007_951_1_2522 p) (ec59007_951_1_3066 p) (ec59007_951_1_3366 p)

private theorem ec59007_951_1_3470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1263 (ec59007_951_1_3066 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_1263 (ec59007_951_1_2522 p) (ec59007_951_1_3066 p) (ec59007_951_1_3366 p)

private theorem ec59007_951_1_3471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_2522 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 ec59007_951_1_1263) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p ec59007_951_1_1263 (ec59007_951_1_2522 p) (ec59007_951_1_3066 p) (ec59007_951_1_3366 p)

private theorem ec59007_951_1_3472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (ec59007_951_1_1089 p) ec59007_951_1_2168 → @LT.lt Real Real.instLT (ec59007_951_1_1016 p) (ec59007_951_1_1089 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1974 ec59007_951_1_2168) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3131 p (ec59007_951_1_1016 p) (ec59007_951_1_1089 p) ec59007_951_1_1974 ec59007_951_1_2168 (ec59007_951_1_3405 p)

private theorem ec59007_951_1_3473 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (ec59007_951_1_242 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1476 ec59007_951_1_1326) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3154 p ec59007_951_1_1326 (ec59007_951_1_242 p) (ec59007_951_1_3072 p) (ec59007_951_1_3380 p)

private theorem ec59007_951_1_3474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_1326 (ec59007_951_1_3072 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_1326 (ec59007_951_1_242 p) (ec59007_951_1_3072 p) (ec59007_951_1_3380 p)

private theorem ec59007_951_1_3486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) (Nat.add ec59007_951_1_1161 ec59007_951_1_815) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3462 p (ec59007_951_1_1976 p ec59007_951_1_727 Bool.true (nat_lit 4370077) (ec59007_951_1_1969 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_168 (nat_lit 0) ec59007_951_1_560 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_1957 p)) (ec59007_951_1_2885 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec59007_951_1_3489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1134 p) ec59007_951_1_284) ec59007_951_1_2221 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_951_1_1159 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1134 p) ec59007_951_1_284) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1996 ec59007_951_1_2221) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3141 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_951_1_1159 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1134 p) ec59007_951_1_284) ec59007_951_1_1996 ec59007_951_1_2221 (ec59007_951_1_3424 p)

private theorem ec59007_951_1_3493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec59007_951_1_2529) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_2529 Bool.false (nat_lit 1638399) (ec59007_951_1_3437 p)

private theorem ec59007_951_1_3516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_971 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1447 ec59007_951_1_1241) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3082 p ec59007_951_1_1241 (ec59007_951_1_971 p) (ec59007_951_1_3030 p) (ec59007_951_1_3440 p)

private theorem ec59007_951_1_3518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_1241 (ec59007_951_1_3030 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_1241 (ec59007_951_1_971 p) (ec59007_951_1_3030 p) (ec59007_951_1_3440 p)

private theorem ec59007_951_1_3524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_2506 p) ec59007_951_1_2100 → @Eq Real (ec59007_951_1_2522 p) (ec59007_951_1_2506 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1973 ec59007_951_1_2100) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3146 p (ec59007_951_1_2522 p) (ec59007_951_1_2506 p) ec59007_951_1_1973 ec59007_951_1_2100 (ec59007_951_1_3471 p)

private theorem ec59007_951_1_3530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_971 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1377 ec59007_951_1_1204) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3122 p ec59007_951_1_1204 (ec59007_951_1_971 p) (ec59007_951_1_3061 p) (ec59007_951_1_3452 p)

private theorem ec59007_951_1_3531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_1204 (ec59007_951_1_3061 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_1204 (ec59007_951_1_971 p) (ec59007_951_1_3061 p) (ec59007_951_1_3452 p)

private theorem ec59007_951_1_3542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1234 (ec59007_951_1_3055 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_1234 (ec59007_951_1_912 p) (ec59007_951_1_3055 p) (ec59007_951_1_3470 p)

private theorem ec59007_951_1_3543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (ec59007_951_1_912 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_1234) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_1234 (ec59007_951_1_912 p) (ec59007_951_1_3055 p) (ec59007_951_1_3470 p)

private theorem ec59007_951_1_3544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2644 p) (Nat.add ec59007_951_1_739 ec59007_951_1_1389) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3401 p (ec59007_951_1_2645 p ec59007_951_1_764 ec59007_951_1_1157 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_2644 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_1551 p) (nat_lit 0) ec59007_951_1_731 (ec59007_951_1_2646 p) (ec59007_951_1_2641 p ec59007_951_1_156 (ec59007_951_1_1551 p) (ec59007_951_1_2483 p) (ec59007_951_1_2639 p)) (ec59007_951_1_2151 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_2644 p) (ec59007_951_1_2095 p) (ec59007_951_1_2121 p) ec59007_951_1_992 ec59007_951_1_399 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_951_1_2644 p) (ec59007_951_1_1501 p) (ec59007_951_1_1551 p) ec59007_951_1_554 ec59007_951_1_684 (ec59007_951_1_2640 p ec59007_951_1_19 (ec59007_951_1_1501 p) (ec59007_951_1_2152 p) (ec59007_951_1_2925 p)) (ec59007_951_1_2640 p ec59007_951_1_156 (ec59007_951_1_1551 p) (ec59007_951_1_2483 p) (ec59007_951_1_2639 p))) (ec59007_951_1_2641 p (nat_lit 1) (ec59007_951_1_2121 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec59007_951_1_3027 p)) (ec59007_951_1_2096 p)))

private theorem ec59007_951_1_3546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_1295 (ec59007_951_1_3062 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_1295 (ec59007_951_1_964 p) (ec59007_951_1_3062 p) (ec59007_951_1_3474 p)

private theorem ec59007_951_1_3547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_964 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1476 ec59007_951_1_1295) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3152 p ec59007_951_1_1295 (ec59007_951_1_964 p) (ec59007_951_1_3062 p) (ec59007_951_1_3474 p)

private theorem ec59007_951_1_3548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) ec59007_951_1_2718 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2537 ec59007_951_1_2718) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3144 p ec59007_951_1_2537 ec59007_951_1_2718 Bool.false Bool.false (ec59007_951_1_3493 p)

private theorem ec59007_951_1_3549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_951_1_971 p))) (Nat.mul (nat_lit 65536) ec59007_951_1_1962) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3095 p (ec59007_951_1_971 p) ec59007_951_1_1962 (nat_lit 65536) (ec59007_951_1_3516 p)

private theorem ec59007_951_1_3560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) (Nat.add ec59007_951_1_1412 ec59007_951_1_1414) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1966 p ec59007_951_1_1412 ec59007_951_1_1414 Bool.true Bool.true (ec59007_951_1_1966 p ec59007_951_1_852 ec59007_951_1_1132 Bool.false Bool.true (ec59007_951_1_1976 p ec59007_951_1_782 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_1957 p) ec59007_951_1_310 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_655 (nat_lit 0) (ec59007_951_1_1956 p ec59007_951_1_83 ec59007_951_1_310 ec59007_951_1_533 (ec59007_951_1_2792 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_951_1_1957 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec59007_951_1_310 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)))) (ec59007_951_1_1976 p ec59007_951_1_1100 Bool.true (nat_lit 4095) (ec59007_951_1_1969 p ec59007_951_1_936 ec59007_951_1_312 ec59007_951_1_840 ec59007_951_1_675 (ec59007_951_1_1965 p ec59007_951_1_910 ec59007_951_1_790 (nat_lit 10) (ec59007_951_1_1956 p ec59007_951_1_140 ec59007_951_1_910 ec59007_951_1_974 (ec59007_951_1_2651 p))) (ec59007_951_1_1961 p ec59007_951_1_168 ec59007_951_1_560 (nat_lit 7) (ec59007_951_1_2885 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec59007_951_1_159 ec59007_951_1_1174 (Nat.add ec59007_951_1_504 ec59007_951_1_415) ec59007_951_1_936 ec59007_951_1_312 (Nat.mul (nat_lit 10) ec59007_951_1_437) (Nat.mul (nat_lit 7) ec59007_951_1_272) (ec59007_951_1_1304 ec59007_951_1_910 ec59007_951_1_437 (nat_lit 10) (ec59007_951_1_1278 ec59007_951_1_85 ec59007_951_1_910 ec59007_951_1_545 ec59007_951_1_1271)) (ec59007_951_1_1298 ec59007_951_1_168 ec59007_951_1_272 (nat_lit 7) (ec59007_951_1_1288 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec59007_951_1_2113)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1274 ec59007_951_1_950 ec59007_951_1_341 ec59007_951_1_504 ec59007_951_1_415 (ec59007_951_1_1298 ec59007_951_1_910 ec59007_951_1_367 (nat_lit 100) (ec59007_951_1_1288 ec59007_951_1_85 ec59007_951_1_910 ec59007_951_1_545 ec59007_951_1_1271)) (ec59007_951_1_1304 ec59007_951_1_168 ec59007_951_1_232 (nat_lit 70) (ec59007_951_1_1278 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec59007_951_1_2113)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2))))) (ec59007_951_1_3486 p)

private theorem ec59007_951_1_3569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_932 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1447 ec59007_951_1_1211) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3082 p ec59007_951_1_1211 (ec59007_951_1_932 p) (ec59007_951_1_3024 p) (ec59007_951_1_3518 p)

private theorem ec59007_951_1_3570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_1211 (ec59007_951_1_3024 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_1211 (ec59007_951_1_932 p) (ec59007_951_1_3024 p) (ec59007_951_1_3518 p)

private theorem ec59007_951_1_3571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (ec59007_951_1_932 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1447 ec59007_951_1_1211) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3084 p ec59007_951_1_1211 (ec59007_951_1_932 p) (ec59007_951_1_3024 p) (ec59007_951_1_3518 p)

private theorem ec59007_951_1_3572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_951_1_971 p))) (Nat.mul (nat_lit 65536) ec59007_951_1_1922) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3130 p (ec59007_951_1_971 p) ec59007_951_1_1922 (nat_lit 65536) (ec59007_951_1_3530 p)

private theorem ec59007_951_1_3591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (ec59007_951_1_1098 p) ec59007_951_1_2213 → @LT.lt Real Real.instLT (ec59007_951_1_1017 p) (ec59007_951_1_1098 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1982 ec59007_951_1_2213) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3088 p (ec59007_951_1_1017 p) (ec59007_951_1_1098 p) ec59007_951_1_1982 ec59007_951_1_2213 (ec59007_951_1_3549 p)

private theorem ec59007_951_1_3592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_1114 (ec59007_951_1_971 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p) (Nat.add ec59007_951_1_1412 ec59007_951_1_1414) ec59007_951_1_1114 (ec59007_951_1_971 p) (Nat.add ec59007_951_1_680 ec59007_951_1_832) (ec59007_951_1_478 ec59007_951_1_227) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_951_1_1957 p) ec59007_951_1_310 ec59007_951_1_946 ec59007_951_1_680 ec59007_951_1_832 (ec59007_951_1_1959 p ec59007_951_1_83 ec59007_951_1_310 ec59007_951_1_533 (ec59007_951_1_2792 p)) (ec59007_951_1_1961 p ec59007_951_1_910 ec59007_951_1_791 (nat_lit 64) (ec59007_951_1_1959 p ec59007_951_1_140 ec59007_951_1_910 ec59007_951_1_974 (ec59007_951_1_2651 p)))) (ec59007_951_1_1956 p ec59007_951_1_227 (ec59007_951_1_971 p) ec59007_951_1_1395 (ec59007_951_1_1958 p)) (nat_lit 639) ((by decide +kernel)) (ec59007_951_1_3560 p)

private theorem ec59007_951_1_3594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_2121 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_435 (ec59007_951_1_2627 p) ec59007_951_1_1628 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_2121 p) (nat_lit 0) ec59007_951_1_442 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_951_1_2644 p)) (ec59007_951_1_2640 p (nat_lit 1) (ec59007_951_1_2121 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec59007_951_1_3027 p)) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_3544 p)

private theorem ec59007_951_1_3595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_951_1_964 p))) (Nat.mul (nat_lit 65536) ec59007_951_1_2012) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3164 p (ec59007_951_1_964 p) ec59007_951_1_2012 (nat_lit 65536) (ec59007_951_1_3547 p)

private theorem ec59007_951_1_3604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (ec59007_951_1_932 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1377 ec59007_951_1_1169) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3119 p ec59007_951_1_1169 (ec59007_951_1_932 p) (ec59007_951_1_3054 p) (ec59007_951_1_3531 p)

private theorem ec59007_951_1_3605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_1169 (ec59007_951_1_3054 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_1169 (ec59007_951_1_932 p) (ec59007_951_1_3054 p) (ec59007_951_1_3531 p)

private theorem ec59007_951_1_3617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (ec59007_951_1_925 p) ec59007_951_1_1593 → @Eq Real (ec59007_951_1_932 p) (ec59007_951_1_925 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1948 ec59007_951_1_1593) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3089 p (ec59007_951_1_932 p) (ec59007_951_1_925 p) ec59007_951_1_1948 ec59007_951_1_1593 (ec59007_951_1_3569 p)

private theorem ec59007_951_1_3622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (ec59007_951_1_1314 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_1213) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_1213 (ec59007_951_1_1314 p) (ec59007_951_1_3048 p) (ec59007_951_1_3542 p)

private theorem ec59007_951_1_3624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1213 (ec59007_951_1_3048 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_1213 (ec59007_951_1_1314 p) (ec59007_951_1_3048 p) (ec59007_951_1_3542 p)

private theorem ec59007_951_1_3626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (ec59007_951_1_1098 p) ec59007_951_1_2150 → @LT.lt Real Real.instLT (ec59007_951_1_1017 p) (ec59007_951_1_1098 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1935 ec59007_951_1_2150) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3131 p (ec59007_951_1_1017 p) (ec59007_951_1_1098 p) ec59007_951_1_1935 ec59007_951_1_2150 (ec59007_951_1_3572 p)

private theorem ec59007_951_1_3631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_1260 (ec59007_951_1_3057 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_1260 (ec59007_951_1_243 p) (ec59007_951_1_3057 p) (ec59007_951_1_3546 p)

private theorem ec59007_951_1_3644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_951_1_922 p) ec59007_951_1_283 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_951_1_922 p) ec59007_951_1_283) (ec59007_951_1_971 p) ec59007_951_1_1114 (ec59007_951_1_143 (nat_lit 64) (ec59007_951_1_922 p) ec59007_951_1_168 (ec59007_951_1_3067 p)) (ec59007_951_1_3592 p)

private theorem ec59007_951_1_3645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_283 (ec59007_951_1_922 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_951_1_922 p) ec59007_951_1_283 (ec59007_951_1_3644 p)

private theorem ec59007_951_1_3649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (ec59007_951_1_2531 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1447 ec59007_951_1_1164) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3084 p ec59007_951_1_1164 (ec59007_951_1_2531 p) (ec59007_951_1_2965 p) (ec59007_951_1_3570 p)

private theorem ec59007_951_1_3650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_1164 (ec59007_951_1_2965 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_1164 (ec59007_951_1_2531 p) (ec59007_951_1_2965 p) (ec59007_951_1_3570 p)

private theorem ec59007_951_1_3651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_2531 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1447 ec59007_951_1_1164) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3082 p ec59007_951_1_1164 (ec59007_951_1_2531 p) (ec59007_951_1_2965 p) (ec59007_951_1_3570 p)

private theorem ec59007_951_1_3659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2690 p) (Nat.add (nat_lit 0) ec59007_951_1_519) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_2690 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_2121 p) (nat_lit 0) ec59007_951_1_519 (ec59007_951_1_2702 p) (ec59007_951_1_2697 p ec59007_951_1_19 (ec59007_951_1_2121 p) (ec59007_951_1_2289 p) (ec59007_951_1_2963 p)) (ec59007_951_1_3594 p)

private theorem ec59007_951_1_3665 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (ec59007_951_1_1089 p) ec59007_951_1_2260 → @LT.lt Real Real.instLT (ec59007_951_1_1016 p) (ec59007_951_1_1089 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_2028 ec59007_951_1_2260) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3165 p (ec59007_951_1_1016 p) (ec59007_951_1_1089 p) ec59007_951_1_2028 ec59007_951_1_2260 (ec59007_951_1_3595 p)

private theorem ec59007_951_1_3671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2690 p) ec59007_951_1_1389 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2690 p) (Nat.add ec59007_951_1_739 ec59007_951_1_1389) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2701 p ec59007_951_1_739 ec59007_951_1_1389 Bool.true Bool.false (ec59007_951_1_3659 p)

private theorem ec59007_951_1_3688 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_912 p) ec59007_951_1_1952 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1314 p) (ec59007_951_1_912 p)) (Nat.add ec59007_951_1_1937 ec59007_951_1_1952) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3149 p (ec59007_951_1_1314 p) (ec59007_951_1_912 p) ec59007_951_1_1937 ec59007_951_1_1952 (ec59007_951_1_3622 p)

private theorem ec59007_951_1_3708 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_1156 (ec59007_951_1_3031 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_1156 (ec59007_951_1_2531 p) (ec59007_951_1_3031 p) (ec59007_951_1_3605 p)

private theorem ec59007_951_1_3709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_2531 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1377 ec59007_951_1_1156) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3122 p ec59007_951_1_1156 (ec59007_951_1_2531 p) (ec59007_951_1_3031 p) (ec59007_951_1_3605 p)

private theorem ec59007_951_1_3710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (ec59007_951_1_2531 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1377 ec59007_951_1_1156) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3119 p ec59007_951_1_1156 (ec59007_951_1_2531 p) (ec59007_951_1_3031 p) (ec59007_951_1_3605 p)

private theorem ec59007_951_1_3711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (ec59007_951_1_932 p) ec59007_951_1_1943 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2531 p) (ec59007_951_1_932 p)) (Nat.add ec59007_951_1_1930 ec59007_951_1_1943) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3091 p (ec59007_951_1_2531 p) (ec59007_951_1_932 p) ec59007_951_1_1930 ec59007_951_1_1943 (ec59007_951_1_3649 p)

private theorem ec59007_951_1_3719 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (ec59007_951_1_2589 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1447 ec59007_951_1_1138) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3084 p ec59007_951_1_1138 (ec59007_951_1_2589 p) (ec59007_951_1_2900 p) (ec59007_951_1_3650 p)

private theorem ec59007_951_1_3720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_2589 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1447 ec59007_951_1_1138) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3082 p ec59007_951_1_1138 (ec59007_951_1_2589 p) (ec59007_951_1_2900 p) (ec59007_951_1_3650 p)

private theorem ec59007_951_1_3721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_1138 (ec59007_951_1_2900 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_1138 (ec59007_951_1_2589 p) (ec59007_951_1_2900 p) (ec59007_951_1_3650 p)

private theorem ec59007_951_1_3726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1172 (ec59007_951_1_3044 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_1172 (ec59007_951_1_854 p) (ec59007_951_1_3044 p) (ec59007_951_1_3624 p)

private theorem ec59007_951_1_3727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (ec59007_951_1_854 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_1172) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_1172 (ec59007_951_1_854 p) (ec59007_951_1_3044 p) (ec59007_951_1_3624 p)

private theorem ec59007_951_1_3738 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_1236 (ec59007_951_1_3049 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_1236 (ec59007_951_1_971 p) (ec59007_951_1_3049 p) (ec59007_951_1_3631 p)

private theorem ec59007_951_1_3740 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_971 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1476 ec59007_951_1_1236) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3152 p ec59007_951_1_1236 (ec59007_951_1_971 p) (ec59007_951_1_3049 p) (ec59007_951_1_3631 p)

private theorem ec59007_951_1_3757 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (ec59007_951_1_932 p) ec59007_951_1_1897 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2531 p) (ec59007_951_1_932 p)) (Nat.add ec59007_951_1_1888 ec59007_951_1_1897) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3125 p (ec59007_951_1_2531 p) (ec59007_951_1_932 p) ec59007_951_1_1888 ec59007_951_1_1897 (ec59007_951_1_3710 p)

private theorem ec59007_951_1_3762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (ec59007_951_1_2551 p) ec59007_951_1_2236 → @LE.le Real Real.instLE (ec59007_951_1_2531 p) (ec59007_951_1_2551 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1883 ec59007_951_1_2236) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3128 p (ec59007_951_1_2531 p) (ec59007_951_1_2551 p) ec59007_951_1_1883 ec59007_951_1_2236 (ec59007_951_1_3709 p)

private theorem ec59007_951_1_3768 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_906 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1447 ec59007_951_1_1125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3082 p ec59007_951_1_1125 (ec59007_951_1_906 p) (ec59007_951_1_2884 p) (ec59007_951_1_3721 p)

private theorem ec59007_951_1_3770 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_1125 (ec59007_951_1_2884 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_1125 (ec59007_951_1_906 p) (ec59007_951_1_2884 p) (ec59007_951_1_3721 p)

private theorem ec59007_951_1_3773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (ec59007_951_1_2577 p) ec59007_951_1_2466 → @Eq Real (ec59007_951_1_2589 p) (ec59007_951_1_2577 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1916 ec59007_951_1_2466) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3089 p (ec59007_951_1_2589 p) (ec59007_951_1_2577 p) ec59007_951_1_1916 ec59007_951_1_2466 (ec59007_951_1_3720 p)

private theorem ec59007_951_1_3778 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_1121 (ec59007_951_1_2979 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_1121 (ec59007_951_1_2492 p) (ec59007_951_1_2979 p) (ec59007_951_1_3708 p)

private theorem ec59007_951_1_3780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (ec59007_951_1_2492 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1377 ec59007_951_1_1121) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3119 p ec59007_951_1_1121 (ec59007_951_1_2492 p) (ec59007_951_1_2979 p) (ec59007_951_1_3708 p)

private theorem ec59007_951_1_3782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_951_1_971 p))) (Nat.mul (nat_lit 65536) ec59007_951_1_1979) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3164 p (ec59007_951_1_971 p) ec59007_951_1_1979 (nat_lit 65536) (ec59007_951_1_3740 p)

private theorem ec59007_951_1_3793 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1140 (ec59007_951_1_3037 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_1140 (ec59007_951_1_1547 p) (ec59007_951_1_3037 p) (ec59007_951_1_3726 p)

private theorem ec59007_951_1_3794 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_1547 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 ec59007_951_1_1140) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p ec59007_951_1_1140 (ec59007_951_1_1547 p) (ec59007_951_1_3037 p) (ec59007_951_1_3726 p)

private theorem ec59007_951_1_3795 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (ec59007_951_1_1547 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_1140) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_1140 (ec59007_951_1_1547 p) (ec59007_951_1_3037 p) (ec59007_951_1_3726 p)

private theorem ec59007_951_1_3797 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (ec59007_951_1_932 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1476 ec59007_951_1_1203) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3154 p ec59007_951_1_1203 (ec59007_951_1_932 p) (ec59007_951_1_3045 p) (ec59007_951_1_3738 p)

private theorem ec59007_951_1_3799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_1203 (ec59007_951_1_3045 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_1203 (ec59007_951_1_932 p) (ec59007_951_1_3045 p) (ec59007_951_1_3738 p)

private theorem ec59007_951_1_3806 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (ec59007_951_1_2589 p) ec59007_951_1_1924 → @LT.lt Real Real.instLT (ec59007_951_1_906 p) (ec59007_951_1_2589 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1899 ec59007_951_1_1924) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3088 p (ec59007_951_1_906 p) (ec59007_951_1_2589 p) ec59007_951_1_1899 ec59007_951_1_1924 (ec59007_951_1_3768 p)

private theorem ec59007_951_1_3807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (ec59007_951_1_926 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1447 ec59007_951_1_1105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3084 p ec59007_951_1_1105 (ec59007_951_1_926 p) (ec59007_951_1_2870 p) (ec59007_951_1_3770 p)

private theorem ec59007_951_1_3809 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_1105 (ec59007_951_1_2870 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_1105 (ec59007_951_1_926 p) (ec59007_951_1_2870 p) (ec59007_951_1_3770 p)

private theorem ec59007_951_1_3811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) ec59007_951_1_947 ec59007_951_1_1479 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2492 p) ec59007_951_1_947) (Nat.add ec59007_951_1_1862 ec59007_951_1_1479) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3125 p (ec59007_951_1_2492 p) ec59007_951_1_947 ec59007_951_1_1862 ec59007_951_1_1479 (ec59007_951_1_3780 p)

private theorem ec59007_951_1_3814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (ec59007_951_1_1098 p) ec59007_951_1_2247 → @LT.lt Real Real.instLT (ec59007_951_1_1017 p) (ec59007_951_1_1098 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_1992 ec59007_951_1_2247) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3165 p (ec59007_951_1_1017 p) (ec59007_951_1_1098 p) ec59007_951_1_1992 ec59007_951_1_2247 (ec59007_951_1_3782 p)

private theorem ec59007_951_1_3822 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_1106 (ec59007_951_1_2922 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_1106 (ec59007_951_1_2589 p) (ec59007_951_1_2922 p) (ec59007_951_1_3778 p)

private theorem ec59007_951_1_3823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (ec59007_951_1_2589 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1377 ec59007_951_1_1106) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3119 p ec59007_951_1_1106 (ec59007_951_1_2589 p) (ec59007_951_1_2922 p) (ec59007_951_1_3778 p)

private theorem ec59007_951_1_3824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_2589 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1377 ec59007_951_1_1106) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3122 p ec59007_951_1_1106 (ec59007_951_1_2589 p) (ec59007_951_1_2922 p) (ec59007_951_1_3778 p)

private theorem ec59007_951_1_3826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_854 p) ec59007_951_1_1923 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1547 p) (ec59007_951_1_854 p)) (Nat.add ec59007_951_1_1901 ec59007_951_1_1923) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3149 p (ec59007_951_1_1547 p) (ec59007_951_1_854 p) ec59007_951_1_1901 ec59007_951_1_1923 (ec59007_951_1_3795 p)

private theorem ec59007_951_1_3828 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_1668 p) ec59007_951_1_2463 → @Eq Real (ec59007_951_1_1547 p) (ec59007_951_1_1668 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1900 ec59007_951_1_2463) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3146 p (ec59007_951_1_1547 p) (ec59007_951_1_1668 p) ec59007_951_1_1900 ec59007_951_1_2463 (ec59007_951_1_3794 p)

private theorem ec59007_951_1_3836 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2690 p) (Nat.add ec59007_951_1_739 ec59007_951_1_1389) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3671 p (ec59007_951_1_2701 p ec59007_951_1_764 ec59007_951_1_1157 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_2690 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_918 p) (nat_lit 0) ec59007_951_1_731 (ec59007_951_1_2702 p) (ec59007_951_1_2697 p ec59007_951_1_156 (ec59007_951_1_918 p) (ec59007_951_1_2668 p) (ec59007_951_1_2694 p)) (ec59007_951_1_3021 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_2690 p) (ec59007_951_1_2252 p) (ec59007_951_1_2273 p) ec59007_951_1_992 ec59007_951_1_399 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_951_1_2690 p) (ec59007_951_1_2121 p) (ec59007_951_1_918 p) ec59007_951_1_554 ec59007_951_1_684 (ec59007_951_1_2689 p ec59007_951_1_19 (ec59007_951_1_2121 p) (ec59007_951_1_2289 p) (ec59007_951_1_2963 p)) (ec59007_951_1_2689 p ec59007_951_1_156 (ec59007_951_1_918 p) (ec59007_951_1_2668 p) (ec59007_951_1_2694 p))) (ec59007_951_1_2697 p (nat_lit 1) (ec59007_951_1_2273 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec59007_951_1_3058 p)) (ec59007_951_1_2249 p)))

private theorem ec59007_951_1_3840 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (ec59007_951_1_882 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_1130) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_1130 (ec59007_951_1_882 p) (ec59007_951_1_3029 p) (ec59007_951_1_3793 p)

private theorem ec59007_951_1_3841 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_882 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 ec59007_951_1_1130) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p ec59007_951_1_1130 (ec59007_951_1_882 p) (ec59007_951_1_3029 p) (ec59007_951_1_3793 p)

private theorem ec59007_951_1_3842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1130 (ec59007_951_1_3029 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_1130 (ec59007_951_1_882 p) (ec59007_951_1_3029 p) (ec59007_951_1_3793 p)

private theorem ec59007_951_1_3845 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (ec59007_951_1_89 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1447 ec59007_951_1_1061) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3084 p ec59007_951_1_1061 (ec59007_951_1_89 p) (ec59007_951_1_2855 p) (ec59007_951_1_3809 p)

private theorem ec59007_951_1_3846 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_1061 (ec59007_951_1_2855 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_1061 (ec59007_951_1_89 p) (ec59007_951_1_2855 p) (ec59007_951_1_3809 p)

private theorem ec59007_951_1_3847 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (ec59007_951_1_2531 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1476 ec59007_951_1_1165) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3154 p ec59007_951_1_1165 (ec59007_951_1_2531 p) (ec59007_951_1_3018 p) (ec59007_951_1_3799 p)

private theorem ec59007_951_1_3848 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_2531 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1476 ec59007_951_1_1165) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3152 p ec59007_951_1_1165 (ec59007_951_1_2531 p) (ec59007_951_1_3018 p) (ec59007_951_1_3799 p)

private theorem ec59007_951_1_3849 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_1165 (ec59007_951_1_3018 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_1165 (ec59007_951_1_2531 p) (ec59007_951_1_3018 p) (ec59007_951_1_3799 p)

private theorem ec59007_951_1_3854 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (ec59007_951_1_2577 p) ec59007_951_1_2395 → @Eq Real (ec59007_951_1_2589 p) (ec59007_951_1_2577 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1851 ec59007_951_1_2395) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3129 p (ec59007_951_1_2589 p) (ec59007_951_1_2577 p) ec59007_951_1_1851 ec59007_951_1_2395 (ec59007_951_1_3824 p)

private theorem ec59007_951_1_3858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_1070 (ec59007_951_1_2912 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_1070 (ec59007_951_1_906 p) (ec59007_951_1_2912 p) (ec59007_951_1_3822 p)

private theorem ec59007_951_1_3859 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_906 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1377 ec59007_951_1_1070) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3122 p ec59007_951_1_1070 (ec59007_951_1_906 p) (ec59007_951_1_2912 p) (ec59007_951_1_3822 p)

private theorem ec59007_951_1_3871 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_951_1_882 p)) (Nat.mul (nat_lit 2) ec59007_951_1_1890) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3140 p (ec59007_951_1_882 p) ec59007_951_1_1890 (nat_lit 2) (ec59007_951_1_3840 p)

private theorem ec59007_951_1_3872 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec59007_951_1_882 p))) (Nat.mul (nat_lit 16) ec59007_951_1_1891) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3143 p (ec59007_951_1_882 p) ec59007_951_1_1891 (nat_lit 16) (ec59007_951_1_3841 p)

private theorem ec59007_951_1_3874 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (ec59007_951_1_921 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1447 ec59007_951_1_1036) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3084 p ec59007_951_1_1036 (ec59007_951_1_921 p) (ec59007_951_1_2837 p) (ec59007_951_1_3846 p)

private theorem ec59007_951_1_3876 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_1036 (ec59007_951_1_2837 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_1036 (ec59007_951_1_921 p) (ec59007_951_1_2837 p) (ec59007_951_1_3846 p)

private theorem ec59007_951_1_3878 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_2273 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_435 (ec59007_951_1_2685 p) ec59007_951_1_1628 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_2273 p) (nat_lit 0) ec59007_951_1_442 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_951_1_2690 p)) (ec59007_951_1_2689 p (nat_lit 1) (ec59007_951_1_2273 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec59007_951_1_3058 p)) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_3836 p)

private theorem ec59007_951_1_3882 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_2273 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_285 p (ec59007_951_1_2273 p)).1 (ec59007_951_1_1576 p) (ec59007_951_1_3878 p)

private theorem ec59007_951_1_3886 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec59007_951_1_2335 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec59007_951_1_882 p))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec59007_951_1_2335 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 4) (ec59007_951_1_882 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_143 (nat_lit 4) (ec59007_951_1_2335 p) (ec59007_951_1_882 p) (ec59007_951_1_3882 p)

private theorem ec59007_951_1_3889 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (ec59007_951_1_932 p) ec59007_951_1_1964 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2531 p) (ec59007_951_1_932 p)) (Nat.add ec59007_951_1_1944 ec59007_951_1_1964) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3160 p (ec59007_951_1_2531 p) (ec59007_951_1_932 p) ec59007_951_1_1944 ec59007_951_1_1964 (ec59007_951_1_3847 p)

private theorem ec59007_951_1_3891 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_951_1_1300 p) (ec59007_951_1_2346 p) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_951_1_2335 p) (ec59007_951_1_917 p) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_951_1_2335 p) (ec59007_951_1_917 p)) (ec59007_951_1_2346 p) (ec59007_951_1_1300 p) (ec59007_951_1_3886 p)

private theorem ec59007_951_1_3892 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1102 (ec59007_951_1_3013 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_1102 (ec59007_951_1_1726 p) (ec59007_951_1_3013 p) (ec59007_951_1_3842 p)

private theorem ec59007_951_1_3893 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (ec59007_951_1_1726 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_1102) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_1102 (ec59007_951_1_1726 p) (ec59007_951_1_3013 p) (ec59007_951_1_3842 p)

private theorem ec59007_951_1_3894 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_1726 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 ec59007_951_1_1102) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p ec59007_951_1_1102 (ec59007_951_1_1726 p) (ec59007_951_1_3013 p) (ec59007_951_1_3842 p)

private theorem ec59007_951_1_3896 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (ec59007_951_1_2551 p) ec59007_951_1_2284 → @LE.le Real Real.instLE (ec59007_951_1_2531 p) (ec59007_951_1_2551 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_1951 ec59007_951_1_2284) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3157 p (ec59007_951_1_2531 p) (ec59007_951_1_2551 p) ec59007_951_1_1951 ec59007_951_1_2284 (ec59007_951_1_3848 p)

private theorem ec59007_951_1_3903 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (ec59007_951_1_2589 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1476 ec59007_951_1_1148) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3154 p ec59007_951_1_1148 (ec59007_951_1_2589 p) (ec59007_951_1_2957 p) (ec59007_951_1_3849 p)

private theorem ec59007_951_1_3904 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_1148 (ec59007_951_1_2957 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_1148 (ec59007_951_1_2589 p) (ec59007_951_1_2957 p) (ec59007_951_1_3849 p)

private theorem ec59007_951_1_3905 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_2589 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1476 ec59007_951_1_1148) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3152 p ec59007_951_1_1148 (ec59007_951_1_2589 p) (ec59007_951_1_2957 p) (ec59007_951_1_3849 p)

private theorem ec59007_951_1_3909 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (ec59007_951_1_2589 p) ec59007_951_1_1850 → @LT.lt Real Real.instLT (ec59007_951_1_906 p) (ec59007_951_1_2589 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1827 ec59007_951_1_1850) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3131 p (ec59007_951_1_906 p) (ec59007_951_1_2589 p) ec59007_951_1_1827 ec59007_951_1_1850 (ec59007_951_1_3859 p)

private theorem ec59007_951_1_3911 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) ec59007_951_1_284 ec59007_951_1_1573 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_921 p) ec59007_951_1_284) (Nat.add ec59007_951_1_1845 ec59007_951_1_1573) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3091 p (ec59007_951_1_921 p) ec59007_951_1_284 ec59007_951_1_1845 ec59007_951_1_1573 (ec59007_951_1_3874 p)

private theorem ec59007_951_1_3913 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_1018 (ec59007_951_1_2901 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_1018 (ec59007_951_1_89 p) (ec59007_951_1_2901 p) (ec59007_951_1_3858 p)

private theorem ec59007_951_1_3914 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (ec59007_951_1_89 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1377 ec59007_951_1_1018) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3119 p ec59007_951_1_1018 (ec59007_951_1_89 p) (ec59007_951_1_2901 p) (ec59007_951_1_3858 p)

private theorem ec59007_951_1_3919 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_981 (ec59007_951_1_2810 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_981 (ec59007_951_1_991 p) (ec59007_951_1_2810 p) (ec59007_951_1_3876 p)

private theorem ec59007_951_1_3921 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_991 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1447 ec59007_951_1_981) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3082 p ec59007_951_1_981 (ec59007_951_1_991 p) (ec59007_951_1_2810 p) (ec59007_951_1_3876 p)

private theorem ec59007_951_1_3924 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_2335 p) ec59007_951_1_1737 → @LT.lt Real Real.instLT (ec59007_951_1_917 p) (ec59007_951_1_2335 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1907 ec59007_951_1_1737) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3141 p (ec59007_951_1_917 p) (ec59007_951_1_2335 p) ec59007_951_1_1907 ec59007_951_1_1737 (ec59007_951_1_3872 p)

private theorem ec59007_951_1_3929 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec59007_951_1_1726 p))) (Nat.mul (nat_lit 64) ec59007_951_1_1858) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3143 p (ec59007_951_1_1726 p) ec59007_951_1_1858 (nat_lit 64) (ec59007_951_1_3894 p)

private theorem ec59007_951_1_3937 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (ec59007_951_1_89 p) ec59007_951_1_1874 → @LE.le Real Real.instLE (ec59007_951_1_991 p) (ec59007_951_1_89 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1822 ec59007_951_1_1874) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3094 p (ec59007_951_1_991 p) (ec59007_951_1_89 p) ec59007_951_1_1822 ec59007_951_1_1874 (ec59007_951_1_3921 p)

private theorem ec59007_951_1_3938 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (ec59007_951_1_1694 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_1060) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_1060 (ec59007_951_1_1694 p) (ec59007_951_1_2978 p) (ec59007_951_1_3892 p)

private theorem ec59007_951_1_3939 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_1694 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 ec59007_951_1_1060) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p ec59007_951_1_1060 (ec59007_951_1_1694 p) (ec59007_951_1_2978 p) (ec59007_951_1_3892 p)

private theorem ec59007_951_1_3940 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1060 (ec59007_951_1_2978 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_1060 (ec59007_951_1_1694 p) (ec59007_951_1_2978 p) (ec59007_951_1_3892 p)

private theorem ec59007_951_1_3943 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (ec59007_951_1_2577 p) ec59007_951_1_2482 → @Eq Real (ec59007_951_1_2589 p) (ec59007_951_1_2577 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_1938 ec59007_951_1_2482) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3158 p (ec59007_951_1_2589 p) (ec59007_951_1_2577 p) ec59007_951_1_1938 ec59007_951_1_2482 (ec59007_951_1_3905 p)

private theorem ec59007_951_1_3944 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (ec59007_951_1_927 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1447 ec59007_951_1_957) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3084 p ec59007_951_1_957 (ec59007_951_1_927 p) (ec59007_951_1_2777 p) (ec59007_951_1_3919 p)

private theorem ec59007_951_1_3945 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_927 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1447 ec59007_951_1_957) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3082 p ec59007_951_1_957 (ec59007_951_1_927 p) (ec59007_951_1_2777 p) (ec59007_951_1_3919 p)

private theorem ec59007_951_1_3946 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_957 (ec59007_951_1_2777 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_957 (ec59007_951_1_927 p) (ec59007_951_1_2777 p) (ec59007_951_1_3919 p)

private theorem ec59007_951_1_3951 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (ec59007_951_1_2492 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1476 ec59007_951_1_1116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3154 p ec59007_951_1_1116 (ec59007_951_1_2492 p) (ec59007_951_1_2894 p) (ec59007_951_1_3904 p)

private theorem ec59007_951_1_3952 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_1116 (ec59007_951_1_2894 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_1116 (ec59007_951_1_2492 p) (ec59007_951_1_2894 p) (ec59007_951_1_3904 p)

private theorem ec59007_951_1_3953 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_1004 (ec59007_951_1_2889 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_1004 (ec59007_951_1_921 p) (ec59007_951_1_2889 p) (ec59007_951_1_3913 p)

private theorem ec59007_951_1_3954 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (ec59007_951_1_921 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1377 ec59007_951_1_1004) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3119 p ec59007_951_1_1004 (ec59007_951_1_921 p) (ec59007_951_1_2889 p) (ec59007_951_1_3913 p)

private theorem ec59007_951_1_3962 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_2522 p) ec59007_951_1_1977 → @LT.lt Real Real.instLT (ec59007_951_1_1751 p) (ec59007_951_1_2522 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1886 ec59007_951_1_1977) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3141 p (ec59007_951_1_1751 p) (ec59007_951_1_2522 p) ec59007_951_1_1886 ec59007_951_1_1977 (ec59007_951_1_3929 p)

private theorem ec59007_951_1_3964 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (ec59007_951_1_926 p) ec59007_951_1_1884 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_927 p) (ec59007_951_1_926 p)) (Nat.add ec59007_951_1_1806 ec59007_951_1_1884) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3091 p (ec59007_951_1_927 p) (ec59007_951_1_926 p) ec59007_951_1_1806 ec59007_951_1_1884 (ec59007_951_1_3944 p)

private theorem ec59007_951_1_3965 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (ec59007_951_1_255 p) ec59007_951_1_2063 → @Eq Real (ec59007_951_1_927 p) (ec59007_951_1_255 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1808 ec59007_951_1_2063) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3089 p (ec59007_951_1_927 p) (ec59007_951_1_255 p) ec59007_951_1_1808 ec59007_951_1_2063 (ec59007_951_1_3945 p)

private theorem ec59007_951_1_3968 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_911 (ec59007_951_1_2724 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_911 (ec59007_951_1_922 p) (ec59007_951_1_2724 p) (ec59007_951_1_3946 p)

private theorem ec59007_951_1_3969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (ec59007_951_1_922 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1447 ec59007_951_1_911) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3084 p ec59007_951_1_911 (ec59007_951_1_922 p) (ec59007_951_1_2724 p) (ec59007_951_1_3946 p)

private theorem ec59007_951_1_3972 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_1726 p) ec59007_951_1_1866 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1694 p) (ec59007_951_1_1726 p)) (Nat.add ec59007_951_1_1849 ec59007_951_1_1866) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3149 p (ec59007_951_1_1694 p) (ec59007_951_1_1726 p) ec59007_951_1_1849 ec59007_951_1_1866 (ec59007_951_1_3938 p)

private theorem ec59007_951_1_3973 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_1804 p) ec59007_951_1_2425 → @Eq Real (ec59007_951_1_1694 p) (ec59007_951_1_1804 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1848 ec59007_951_1_2425) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3146 p (ec59007_951_1_1694 p) (ec59007_951_1_1804 p) ec59007_951_1_1848 ec59007_951_1_2425 (ec59007_951_1_3939 p)

private theorem ec59007_951_1_3975 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) ec59007_951_1_284 ec59007_951_1_1435 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_921 p) ec59007_951_1_284) (Nat.add ec59007_951_1_1772 ec59007_951_1_1435) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3125 p (ec59007_951_1_921 p) ec59007_951_1_284 ec59007_951_1_1772 ec59007_951_1_1435 (ec59007_951_1_3954 p)

private theorem ec59007_951_1_3977 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) ec59007_951_1_947 ec59007_951_1_1643 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2492 p) ec59007_951_1_947) (Nat.add ec59007_951_1_1921 ec59007_951_1_1643) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3160 p (ec59007_951_1_2492 p) ec59007_951_1_947 ec59007_951_1_1921 ec59007_951_1_1643 (ec59007_951_1_3951 p)

private theorem ec59007_951_1_3983 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_906 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1476 ec59007_951_1_1087) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3152 p ec59007_951_1_1087 (ec59007_951_1_906 p) (ec59007_951_1_2882 p) (ec59007_951_1_3952 p)

private theorem ec59007_951_1_3984 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_1087 (ec59007_951_1_2882 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_1087 (ec59007_951_1_906 p) (ec59007_951_1_2882 p) (ec59007_951_1_3952 p)

private theorem ec59007_951_1_3986 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_1134 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 ec59007_951_1_1019) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p ec59007_951_1_1019 (ec59007_951_1_1134 p) (ec59007_951_1_2970 p) (ec59007_951_1_3940 p)

private theorem ec59007_951_1_3987 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (ec59007_951_1_1134 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_1019) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_1019 (ec59007_951_1_1134 p) (ec59007_951_1_2970 p) (ec59007_951_1_3940 p)

private theorem ec59007_951_1_3988 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1019 (ec59007_951_1_2970 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_1019 (ec59007_951_1_1134 p) (ec59007_951_1_2970 p) (ec59007_951_1_3940 p)

private theorem ec59007_951_1_3989 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_945 (ec59007_951_1_2876 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_945 (ec59007_951_1_991 p) (ec59007_951_1_2876 p) (ec59007_951_1_3953 p)

private theorem ec59007_951_1_3991 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_991 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1377 ec59007_951_1_945) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3122 p ec59007_951_1_945 (ec59007_951_1_991 p) (ec59007_951_1_2876 p) (ec59007_951_1_3953 p)

private theorem ec59007_951_1_3999 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) ec59007_951_1_284 ec59007_951_1_1573 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_922 p) ec59007_951_1_284) (Nat.add ec59007_951_1_1769 ec59007_951_1_1573) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3091 p (ec59007_951_1_922 p) ec59007_951_1_284 ec59007_951_1_1769 ec59007_951_1_1573 (ec59007_951_1_3969 p)

private theorem ec59007_951_1_4002 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_869 (ec59007_951_1_2677 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_869 (ec59007_951_1_984 p) (ec59007_951_1_2677 p) (ec59007_951_1_3968 p)

private theorem ec59007_951_1_4003 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_984 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1447 ec59007_951_1_869) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3082 p ec59007_951_1_869 (ec59007_951_1_984 p) (ec59007_951_1_2677 p) (ec59007_951_1_3968 p)

private theorem ec59007_951_1_4015 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) ec59007_951_1_284 ec59007_951_1_1539 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1134 p) ec59007_951_1_284) (Nat.add ec59007_951_1_1833 ec59007_951_1_1539) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3149 p (ec59007_951_1_1134 p) ec59007_951_1_284 ec59007_951_1_1833 ec59007_951_1_1539 (ec59007_951_1_3987 p)

private theorem ec59007_951_1_4016 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_903 p) ec59007_951_1_1906 → @Eq Real (ec59007_951_1_1134 p) (ec59007_951_1_903 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1837 ec59007_951_1_1906) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3146 p (ec59007_951_1_1134 p) (ec59007_951_1_903 p) ec59007_951_1_1837 ec59007_951_1_1906 (ec59007_951_1_3986 p)

private theorem ec59007_951_1_4017 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (ec59007_951_1_89 p) ec59007_951_1_1805 → @LE.le Real Real.instLE (ec59007_951_1_991 p) (ec59007_951_1_89 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1764 ec59007_951_1_1805) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3128 p (ec59007_951_1_991 p) (ec59007_951_1_89 p) ec59007_951_1_1764 ec59007_951_1_1805 (ec59007_951_1_3991 p)

private theorem ec59007_951_1_4018 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (ec59007_951_1_2589 p) ec59007_951_1_1929 → @LT.lt Real Real.instLT (ec59007_951_1_906 p) (ec59007_951_1_2589 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_1895 ec59007_951_1_1929) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3165 p (ec59007_951_1_906 p) (ec59007_951_1_2589 p) ec59007_951_1_1895 ec59007_951_1_1929 (ec59007_951_1_3983 p)

private theorem ec59007_951_1_4020 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_1073 (ec59007_951_1_2872 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_1073 (ec59007_951_1_89 p) (ec59007_951_1_2872 p) (ec59007_951_1_3984 p)

private theorem ec59007_951_1_4021 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (ec59007_951_1_89 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1476 ec59007_951_1_1073) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3154 p ec59007_951_1_1073 (ec59007_951_1_89 p) (ec59007_951_1_2872 p) (ec59007_951_1_3984 p)

private theorem ec59007_951_1_4023 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_913 (ec59007_951_1_2865 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_913 (ec59007_951_1_922 p) (ec59007_951_1_2865 p) (ec59007_951_1_3989 p)

private theorem ec59007_951_1_4024 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (ec59007_951_1_922 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1377 ec59007_951_1_913) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3119 p ec59007_951_1_913 (ec59007_951_1_922 p) (ec59007_951_1_2865 p) (ec59007_951_1_3989 p)

private theorem ec59007_951_1_4027 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_980 (ec59007_951_1_2947 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_980 (ec59007_951_1_2212 p) (ec59007_951_1_2947 p) (ec59007_951_1_3988 p)

private theorem ec59007_951_1_4028 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (ec59007_951_1_2212 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_980) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_980 (ec59007_951_1_2212 p) (ec59007_951_1_2947 p) (ec59007_951_1_3988 p)

private theorem ec59007_951_1_4029 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_2212 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 ec59007_951_1_980) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p ec59007_951_1_980 (ec59007_951_1_2212 p) (ec59007_951_1_2947 p) (ec59007_951_1_3988 p)

private theorem ec59007_951_1_4031 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (ec59007_951_1_242 p) ec59007_951_1_2004 → @LE.le Real Real.instLE (ec59007_951_1_984 p) (ec59007_951_1_242 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1759 ec59007_951_1_2004) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3094 p (ec59007_951_1_984 p) (ec59007_951_1_242 p) ec59007_951_1_1759 ec59007_951_1_2004 (ec59007_951_1_4003 p)

private theorem ec59007_951_1_4033 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_850 (ec59007_951_1_2590 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_850 (ec59007_951_1_1352 p) (ec59007_951_1_2590 p) (ec59007_951_1_4002 p)

private theorem ec59007_951_1_4034 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (ec59007_951_1_1352 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1447 ec59007_951_1_850) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3084 p ec59007_951_1_850 (ec59007_951_1_1352 p) (ec59007_951_1_2590 p) (ec59007_951_1_4002 p)

private theorem ec59007_951_1_4035 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_1352 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1447 ec59007_951_1_850) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3082 p ec59007_951_1_850 (ec59007_951_1_1352 p) (ec59007_951_1_2590 p) (ec59007_951_1_4002 p)

private theorem ec59007_951_1_4041 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_1134 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add (nat_lit 0) ec59007_951_1_1833) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3148 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_1134 p) (nat_lit 0) ec59007_951_1_1833 (ec59007_951_1_3147 p) (ec59007_951_1_3987 p)

private theorem ec59007_951_1_4046 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) ec59007_951_1_284 ec59007_951_1_1435 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_922 p) ec59007_951_1_284) (Nat.add ec59007_951_1_1732 ec59007_951_1_1435) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3125 p (ec59007_951_1_922 p) ec59007_951_1_284 ec59007_951_1_1732 ec59007_951_1_1435 (ec59007_951_1_4024 p)

private theorem ec59007_951_1_4048 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (ec59007_951_1_1578 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1447 ec59007_951_1_761) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3084 p ec59007_951_1_761 (ec59007_951_1_1578 p) (ec59007_951_1_2299 p) (ec59007_951_1_4033 p)

private theorem ec59007_951_1_4049 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_761 (ec59007_951_1_2299 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_761 (ec59007_951_1_1578 p) (ec59007_951_1_2299 p) (ec59007_951_1_4033 p)

private theorem ec59007_951_1_4050 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_1578 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1447 ec59007_951_1_761) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3082 p ec59007_951_1_761 (ec59007_951_1_1578 p) (ec59007_951_1_2299 p) (ec59007_951_1_4033 p)

private theorem ec59007_951_1_4053 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_880 (ec59007_951_1_2847 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_880 (ec59007_951_1_984 p) (ec59007_951_1_2847 p) (ec59007_951_1_4023 p)

private theorem ec59007_951_1_4054 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_984 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1377 ec59007_951_1_880) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3122 p ec59007_951_1_880 (ec59007_951_1_984 p) (ec59007_951_1_2847 p) (ec59007_951_1_4023 p)

private theorem ec59007_951_1_4055 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (ec59007_951_1_921 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1476 ec59007_951_1_1034) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3154 p ec59007_951_1_1034 (ec59007_951_1_921 p) (ec59007_951_1_2852 p) (ec59007_951_1_4020 p)

private theorem ec59007_951_1_4057 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_1034 (ec59007_951_1_2852 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_1034 (ec59007_951_1_921 p) (ec59007_951_1_2852 p) (ec59007_951_1_4020 p)

private theorem ec59007_951_1_4058 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (ec59007_951_1_1302 p) ec59007_951_1_2340 → @Eq Real (ec59007_951_1_1352 p) (ec59007_951_1_1302 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1720 ec59007_951_1_2340) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3089 p (ec59007_951_1_1352 p) (ec59007_951_1_1302 p) ec59007_951_1_1720 ec59007_951_1_2340 (ec59007_951_1_4035 p)

private theorem ec59007_951_1_4059 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_1134 p) ec59007_951_1_1833 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2212 p) (ec59007_951_1_1134 p)) (Nat.add ec59007_951_1_1795 ec59007_951_1_1833) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3149 p (ec59007_951_1_2212 p) (ec59007_951_1_1134 p) ec59007_951_1_1795 ec59007_951_1_1833 (ec59007_951_1_4028 p)

private theorem ec59007_951_1_4062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add (nat_lit 0) ec59007_951_1_1833) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4041 p (ec59007_951_1_3025 p)

private theorem ec59007_951_1_4064 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_2248 p) ec59007_951_1_2352 → @Eq Real (ec59007_951_1_2212 p) (ec59007_951_1_2248 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1802 ec59007_951_1_2352) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3146 p (ec59007_951_1_2212 p) (ec59007_951_1_2248 p) ec59007_951_1_1802 ec59007_951_1_2352 (ec59007_951_1_4029 p)

private theorem ec59007_951_1_4066 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_948 (ec59007_951_1_2918 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_948 (ec59007_951_1_922 p) (ec59007_951_1_2918 p) (ec59007_951_1_4027 p)

private theorem ec59007_951_1_4067 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (ec59007_951_1_922 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_948) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_948 (ec59007_951_1_922 p) (ec59007_951_1_2918 p) (ec59007_951_1_4027 p)

private theorem ec59007_951_1_4068 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_922 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 ec59007_951_1_948) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p ec59007_951_1_948 (ec59007_951_1_922 p) (ec59007_951_1_2918 p) (ec59007_951_1_4027 p)

private theorem ec59007_951_1_4069 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_927 p) (ec59007_951_1_255 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1808 ec59007_951_1_2063) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3965 p (ec59007_951_1_3102 p (nat_lit 20) (ec59007_951_1_3195 p))

private theorem ec59007_951_1_4070 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1808 ec59007_951_1_2063) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4069 p (ec59007_951_1_757 p)

private theorem ec59007_951_1_4076 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_688 (ec59007_951_1_2211 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_688 (ec59007_951_1_330 p) (ec59007_951_1_2211 p) (ec59007_951_1_4049 p)

private theorem ec59007_951_1_4078 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (ec59007_951_1_330 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1447 ec59007_951_1_688) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3084 p ec59007_951_1_688 (ec59007_951_1_330 p) (ec59007_951_1_2211 p) (ec59007_951_1_4049 p)

private theorem ec59007_951_1_4080 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (ec59007_951_1_1503 p) ec59007_951_1_2157 → @Eq Real (ec59007_951_1_1578 p) (ec59007_951_1_1503 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1698 ec59007_951_1_2157) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3089 p (ec59007_951_1_1578 p) (ec59007_951_1_1503 p) ec59007_951_1_1698 ec59007_951_1_2157 (ec59007_951_1_4050 p)

private theorem ec59007_951_1_4081 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (ec59007_951_1_242 p) ec59007_951_1_1968 → @LE.le Real Real.instLE (ec59007_951_1_984 p) (ec59007_951_1_242 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1690 ec59007_951_1_1968) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3128 p (ec59007_951_1_984 p) (ec59007_951_1_242 p) ec59007_951_1_1690 ec59007_951_1_1968 (ec59007_951_1_4054 p)

private theorem ec59007_951_1_4082 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 9830374)) ec59007_951_1_1847) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_1847 Bool.false (nat_lit 9830374) (ec59007_951_1_4062 p)

private theorem ec59007_951_1_4083 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) ec59007_951_1_284 ec59007_951_1_1612 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_921 p) ec59007_951_1_284) (Nat.add ec59007_951_1_1864 ec59007_951_1_1612) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3160 p (ec59007_951_1_921 p) ec59007_951_1_284 ec59007_951_1_1864 ec59007_951_1_1612 (ec59007_951_1_4055 p)

private theorem ec59007_951_1_4088 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_822 (ec59007_951_1_2710 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_822 (ec59007_951_1_2335 p) (ec59007_951_1_2710 p) (ec59007_951_1_4053 p)

private theorem ec59007_951_1_4089 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_2335 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1377 ec59007_951_1_822) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3122 p ec59007_951_1_822 (ec59007_951_1_2335 p) (ec59007_951_1_2710 p) (ec59007_951_1_4053 p)

private theorem ec59007_951_1_4092 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_991 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1476 ec59007_951_1_985) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3152 p ec59007_951_1_985 (ec59007_951_1_991 p) (ec59007_951_1_2832 p) (ec59007_951_1_4057 p)

private theorem ec59007_951_1_4094 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_985 (ec59007_951_1_2832 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_985 (ec59007_951_1_991 p) (ec59007_951_1_2832 p) (ec59007_951_1_4057 p)

private theorem ec59007_951_1_4095 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_951_1_2473) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3093 p ec59007_951_1_2473 Bool.false (nat_lit 19660799) (ec59007_951_1_4070 p)

private theorem ec59007_951_1_4097 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_984 p) ec59007_951_1_1752 → @Eq Real (ec59007_951_1_984 p) (ec59007_951_1_922 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1781 ec59007_951_1_1752) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3145 p (ec59007_951_1_922 p) (ec59007_951_1_984 p) ec59007_951_1_1781 ec59007_951_1_1752 (ec59007_951_1_4068 p)

private theorem ec59007_951_1_4099 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1314 p) (ec59007_951_1_912 p)) (Nat.add ec59007_951_1_1937 ec59007_951_1_1952) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3688 p (ec59007_951_1_3543 p)

private theorem ec59007_951_1_4104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (ec59007_951_1_984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_915) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_915 (ec59007_951_1_984 p) (ec59007_951_1_2911 p) (ec59007_951_1_4066 p)

private theorem ec59007_951_1_4105 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_984 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 ec59007_951_1_915) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p ec59007_951_1_915 (ec59007_951_1_984 p) (ec59007_951_1_2911 p) (ec59007_951_1_4066 p)

private theorem ec59007_951_1_4106 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_915 (ec59007_951_1_2911 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_915 (ec59007_951_1_984 p) (ec59007_951_1_2911 p) (ec59007_951_1_4066 p)

private theorem ec59007_951_1_4112 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_630 (ec59007_951_1_1997 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_630 (ec59007_951_1_969 p) (ec59007_951_1_1997 p) (ec59007_951_1_4076 p)

private theorem ec59007_951_1_4115 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (ec59007_951_1_1578 p) ec59007_951_1_1689 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_330 p) (ec59007_951_1_1578 p)) (Nat.add ec59007_951_1_1678 ec59007_951_1_1689) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3091 p (ec59007_951_1_330 p) (ec59007_951_1_1578 p) ec59007_951_1_1678 ec59007_951_1_1689 (ec59007_951_1_4078 p)

private theorem ec59007_951_1_4116 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) ec59007_951_1_2472 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1876 ec59007_951_1_2472) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3144 p ec59007_951_1_1876 ec59007_951_1_2472 Bool.false Bool.true (ec59007_951_1_4082 p)

private theorem ec59007_951_1_4117 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2531 p) (ec59007_951_1_932 p)) (Nat.add ec59007_951_1_1930 ec59007_951_1_1943) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3711 p (ec59007_951_1_3571 p)

private theorem ec59007_951_1_4118 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) ec59007_951_1_2432 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2485 ec59007_951_1_2432) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3092 p ec59007_951_1_2485 ec59007_951_1_2432 Bool.false Bool.false (ec59007_951_1_4095 p)

private theorem ec59007_951_1_4119 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_951_1_2335 p))) (Nat.mul (nat_lit 2) ec59007_951_1_1676) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3130 p (ec59007_951_1_2335 p) ec59007_951_1_1676 (nat_lit 2) (ec59007_951_1_4089 p)

private theorem ec59007_951_1_4122 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_786 (ec59007_951_1_2679 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_786 (ec59007_951_1_330 p) (ec59007_951_1_2679 p) (ec59007_951_1_4088 p)

private theorem ec59007_951_1_4123 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (ec59007_951_1_89 p) ec59007_951_1_1881 → @LE.le Real Real.instLE (ec59007_951_1_991 p) (ec59007_951_1_89 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_1852 ec59007_951_1_1881) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3157 p (ec59007_951_1_991 p) (ec59007_951_1_89 p) ec59007_951_1_1852 ec59007_951_1_1881 (ec59007_951_1_4092 p)

private theorem ec59007_951_1_4128 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (ec59007_951_1_922 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1476 ec59007_951_1_939) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3154 p ec59007_951_1_939 (ec59007_951_1_922 p) (ec59007_951_1_2808 p) (ec59007_951_1_4094 p)

private theorem ec59007_951_1_4129 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_939 (ec59007_951_1_2808 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_939 (ec59007_951_1_922 p) (ec59007_951_1_2808 p) (ec59007_951_1_4094 p)

private theorem ec59007_951_1_4131 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_315 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1447 ec59007_951_1_404) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3082 p ec59007_951_1_404 (ec59007_951_1_315 p) (ec59007_951_1_1839 p) (ec59007_951_1_4112 p)

private theorem ec59007_951_1_4132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (ec59007_951_1_315 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1447 ec59007_951_1_404) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3084 p ec59007_951_1_404 (ec59007_951_1_315 p) (ec59007_951_1_1839 p) (ec59007_951_1_4112 p)

private theorem ec59007_951_1_4133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_404 (ec59007_951_1_1839 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_404 (ec59007_951_1_315 p) (ec59007_951_1_1839 p) (ec59007_951_1_4112 p)

private theorem ec59007_951_1_4137 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_242 p) ec59007_951_1_2011 → @LE.le Real Real.instLE (ec59007_951_1_984 p) (ec59007_951_1_242 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1749 ec59007_951_1_2011) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3148 p (ec59007_951_1_984 p) (ec59007_951_1_242 p) ec59007_951_1_1749 ec59007_951_1_2011 (ec59007_951_1_4105 p)

private theorem ec59007_951_1_4140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (ec59007_951_1_2335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_886) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_886 (ec59007_951_1_2335 p) (ec59007_951_1_2860 p) (ec59007_951_1_4106 p)

private theorem ec59007_951_1_4141 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_886 (ec59007_951_1_2860 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_886 (ec59007_951_1_2335 p) (ec59007_951_1_2860 p) (ec59007_951_1_4106 p)

private theorem ec59007_951_1_4142 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_2335 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 ec59007_951_1_886) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p ec59007_951_1_886 (ec59007_951_1_2335 p) (ec59007_951_1_2860 p) (ec59007_951_1_4106 p)

private theorem ec59007_951_1_4150 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_674 (ec59007_951_1_2665 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_674 (ec59007_951_1_315 p) (ec59007_951_1_2665 p) (ec59007_951_1_4122 p)

private theorem ec59007_951_1_4151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (ec59007_951_1_315 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1377 ec59007_951_1_674) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3119 p ec59007_951_1_674 (ec59007_951_1_315 p) (ec59007_951_1_2665 p) (ec59007_951_1_4122 p)

private theorem ec59007_951_1_4153 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (ec59007_951_1_905 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1447 ec59007_951_1_221) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3084 p ec59007_951_1_221 (ec59007_951_1_905 p) (ec59007_951_1_1403 p) (ec59007_951_1_4133 p)

private theorem ec59007_951_1_4154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_221 (ec59007_951_1_1403 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_221 (ec59007_951_1_905 p) (ec59007_951_1_1403 p) (ec59007_951_1_4133 p)

private theorem ec59007_951_1_4155 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_905 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1447 ec59007_951_1_221) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3082 p ec59007_951_1_221 (ec59007_951_1_905 p) (ec59007_951_1_1403 p) (ec59007_951_1_4133 p)

private theorem ec59007_951_1_4156 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (ec59007_951_1_905 p) ec59007_951_1_1597 → @Eq Real (ec59007_951_1_905 p) (ec59007_951_1_315 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1644 ec59007_951_1_1597) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3090 p (ec59007_951_1_315 p) (ec59007_951_1_905 p) ec59007_951_1_1644 ec59007_951_1_1597 (ec59007_951_1_4131 p)

private theorem ec59007_951_1_4157 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) ec59007_951_1_284 ec59007_951_1_1612 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_922 p) ec59007_951_1_284) (Nat.add ec59007_951_1_1835 ec59007_951_1_1612) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3160 p (ec59007_951_1_922 p) ec59007_951_1_284 ec59007_951_1_1835 ec59007_951_1_1612 (ec59007_951_1_4128 p)

private theorem ec59007_951_1_4160 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_984 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1476 ec59007_951_1_920) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3152 p ec59007_951_1_920 (ec59007_951_1_984 p) (ec59007_951_1_2765 p) (ec59007_951_1_4129 p)

private theorem ec59007_951_1_4162 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_920 (ec59007_951_1_2765 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_920 (ec59007_951_1_984 p) (ec59007_951_1_2765 p) (ec59007_951_1_4129 p)

private theorem ec59007_951_1_4167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2531 p) (ec59007_951_1_932 p)) (Nat.add ec59007_951_1_1888 ec59007_951_1_1897) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3757 p (ec59007_951_1_3604 p)

private theorem ec59007_951_1_4168 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (ec59007_951_1_330 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_831) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_831 (ec59007_951_1_330 p) (ec59007_951_1_2849 p) (ec59007_951_1_4141 p)

private theorem ec59007_951_1_4169 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_831 (ec59007_951_1_2849 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_831 (ec59007_951_1_330 p) (ec59007_951_1_2849 p) (ec59007_951_1_4141 p)

private theorem ec59007_951_1_4170 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_330 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 ec59007_951_1_831) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p ec59007_951_1_831 (ec59007_951_1_330 p) (ec59007_951_1_2849 p) (ec59007_951_1_4141 p)

private theorem ec59007_951_1_4171 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_2374 p) ec59007_951_1_2300 → @Eq Real (ec59007_951_1_2335 p) (ec59007_951_1_2374 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1734 ec59007_951_1_2300) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3146 p (ec59007_951_1_2335 p) (ec59007_951_1_2374 p) ec59007_951_1_1734 ec59007_951_1_2300 (ec59007_951_1_4142 p)

private theorem ec59007_951_1_4173 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_122 (ec59007_951_1_967 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_122 ec59007_951_1_910 (ec59007_951_1_967 p) (ec59007_951_1_4154 p)

private theorem ec59007_951_1_4175 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) ec59007_951_1_910 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1447 ec59007_951_1_122) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3084 p ec59007_951_1_122 ec59007_951_1_910 (ec59007_951_1_967 p) (ec59007_951_1_4154 p)

private theorem ec59007_951_1_4178 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_551 (ec59007_951_1_2642 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_551 ec59007_951_1_97 (ec59007_951_1_2642 p) (ec59007_951_1_4150 p)

private theorem ec59007_951_1_4179 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) ec59007_951_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1377 ec59007_951_1_551) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3119 p ec59007_951_1_551 ec59007_951_1_97 (ec59007_951_1_2642 p) (ec59007_951_1_4150 p)

private theorem ec59007_951_1_4180 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1377 ec59007_951_1_551) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3122 p ec59007_951_1_551 ec59007_951_1_97 (ec59007_951_1_2642 p) (ec59007_951_1_4150 p)

private theorem ec59007_951_1_4182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (ec59007_951_1_242 p) ec59007_951_1_2023 → @LE.le Real Real.instLE (ec59007_951_1_984 p) (ec59007_951_1_242 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_1813 ec59007_951_1_2023) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3157 p (ec59007_951_1_984 p) (ec59007_951_1_242 p) ec59007_951_1_1813 ec59007_951_1_2023 (ec59007_951_1_4160 p)

private theorem ec59007_951_1_4184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_2346 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1476 ec59007_951_1_870) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3152 p ec59007_951_1_870 (ec59007_951_1_2346 p) (ec59007_951_1_2512 p) (ec59007_951_1_4162 p)

private theorem ec59007_951_1_4185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_870 (ec59007_951_1_2512 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_870 (ec59007_951_1_2346 p) (ec59007_951_1_2512 p) (ec59007_951_1_4162 p)

private theorem ec59007_951_1_4186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (ec59007_951_1_2346 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1476 ec59007_951_1_870) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3154 p ec59007_951_1_870 (ec59007_951_1_2346 p) (ec59007_951_1_2512 p) (ec59007_951_1_4162 p)

private theorem ec59007_951_1_4188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) ec59007_951_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1447 ec59007_951_1_0) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3084 p ec59007_951_1_0 ec59007_951_1_168 (ec59007_951_1_660 p) (ec59007_951_1_4173 p)

private theorem ec59007_951_1_4189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_168) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1447 ec59007_951_1_0) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3082 p ec59007_951_1_0 ec59007_951_1_168 (ec59007_951_1_660 p) (ec59007_951_1_4173 p)

private theorem ec59007_951_1_4190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) ec59007_951_1_0 (ec59007_951_1_660 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3086 p ec59007_951_1_0 ec59007_951_1_168 (ec59007_951_1_660 p) (ec59007_951_1_4173 p)

private theorem ec59007_951_1_4191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec59007_951_1_910) (Nat.mul (nat_lit 6) ec59007_951_1_1564) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3087 p ec59007_951_1_910 ec59007_951_1_1564 (nat_lit 6) (ec59007_951_1_4175 p)

private theorem ec59007_951_1_4193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_942 p)) ec59007_951_1_2002 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_330 p) (ec59007_951_1_942 p))) (Nat.add ec59007_951_1_1701 ec59007_951_1_2002) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3150 p (ec59007_951_1_330 p) (ec59007_951_1_942 p) ec59007_951_1_1701 ec59007_951_1_2002 (ec59007_951_1_4170 p)

private theorem ec59007_951_1_4194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_2335 p) ec59007_951_1_1737 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_330 p) (ec59007_951_1_2335 p)) (Nat.add ec59007_951_1_1696 ec59007_951_1_1737) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3149 p (ec59007_951_1_330 p) (ec59007_951_1_2335 p) ec59007_951_1_1696 ec59007_951_1_1737 (ec59007_951_1_4168 p)

private theorem ec59007_951_1_4195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_774 (ec59007_951_1_2830 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_774 (ec59007_951_1_969 p) (ec59007_951_1_2830 p) (ec59007_951_1_4169 p)

private theorem ec59007_951_1_4196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (ec59007_951_1_969 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_774) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_774 (ec59007_951_1_969 p) (ec59007_951_1_2830 p) (ec59007_951_1_4169 p)

private theorem ec59007_951_1_4197 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_969 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 ec59007_951_1_774) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p ec59007_951_1_774 (ec59007_951_1_969 p) (ec59007_951_1_2830 p) (ec59007_951_1_4169 p)

private theorem ec59007_951_1_4200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec59007_951_1_97) (Nat.mul (nat_lit 3) ec59007_951_1_1592) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3126 p ec59007_951_1_97 ec59007_951_1_1592 (nat_lit 3) (ec59007_951_1_4179 p)

private theorem ec59007_951_1_4202 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) ec59007_951_1_910 ec59007_951_1_1452 → @Eq Real ec59007_951_1_97 ec59007_951_1_910 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1606 ec59007_951_1_1452) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3129 p ec59007_951_1_97 ec59007_951_1_910 ec59007_951_1_1606 ec59007_951_1_1452 (ec59007_951_1_4180 p)

private theorem ec59007_951_1_4203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1377 ec59007_951_1_434) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3122 p ec59007_951_1_434 ec59007_951_1_99 (ec59007_951_1_2621 p) (ec59007_951_1_4178 p)

private theorem ec59007_951_1_4204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_434 (ec59007_951_1_2621 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_434 ec59007_951_1_99 (ec59007_951_1_2621 p) (ec59007_951_1_4178 p)

private theorem ec59007_951_1_4209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_820 (ec59007_951_1_2396 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_820 (ec59007_951_1_330 p) (ec59007_951_1_2396 p) (ec59007_951_1_4185 p)

private theorem ec59007_951_1_4210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (ec59007_951_1_330 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1476 ec59007_951_1_820) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3154 p ec59007_951_1_820 (ec59007_951_1_330 p) (ec59007_951_1_2396 p) (ec59007_951_1_4185 p)

private theorem ec59007_951_1_4213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (ec59007_951_1_351 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1447 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3084 p (nat_lit 1) (ec59007_951_1_351 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 284270647092476161123721171702997319680)) (ec59007_951_1_4190 p)

private theorem ec59007_951_1_4215 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) ec59007_951_1_947 ec59007_951_1_1643 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2346 p) ec59007_951_1_947) (Nat.add ec59007_951_1_1778 ec59007_951_1_1643) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3160 p (ec59007_951_1_2346 p) ec59007_951_1_947 ec59007_951_1_1778 ec59007_951_1_1643 (ec59007_951_1_4186 p)

private theorem ec59007_951_1_4216 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec59007_951_1_168)) (Nat.mul (nat_lit 18446744073709551616) ec59007_951_1_1537) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3095 p ec59007_951_1_168 ec59007_951_1_1537 (nat_lit 18446744073709551616) (ec59007_951_1_4189 p)

private theorem ec59007_951_1_4218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec59007_951_1_168) (Nat.mul (nat_lit 1048576) ec59007_951_1_1540) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3099 p (nat_lit 1048576) (ec59007_951_1_4188 p)

private theorem ec59007_951_1_4222 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_984 p) (ec59007_951_1_242 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1759 ec59007_951_1_2004) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4031 p (ec59007_951_1_3311 p)

private theorem ec59007_951_1_4223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1759 ec59007_951_1_2004) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4222 p (ec59007_951_1_1467 p)

private theorem ec59007_951_1_4226 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_351 p) ec59007_951_1_1458 → @Eq Real (ec59007_951_1_351 p) (ec59007_951_1_969 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1680 ec59007_951_1_1458) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3145 p (ec59007_951_1_969 p) (ec59007_951_1_351 p) ec59007_951_1_1680 ec59007_951_1_1458 (ec59007_951_1_4197 p)

private theorem ec59007_951_1_4231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_743 (ec59007_951_1_2818 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_743 ec59007_951_1_97 (ec59007_951_1_2818 p) (ec59007_951_1_4195 p)

private theorem ec59007_951_1_4232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) ec59007_951_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_743) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_743 ec59007_951_1_97 (ec59007_951_1_2818 p) (ec59007_951_1_4195 p)

private theorem ec59007_951_1_4233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 ec59007_951_1_743) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p ec59007_951_1_743 ec59007_951_1_97 (ec59007_951_1_2818 p) (ec59007_951_1_4195 p)

private theorem ec59007_951_1_4234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) ec59007_951_1_188 ec59007_951_1_1623 → @Eq Real ec59007_951_1_99 ec59007_951_1_188 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1562 ec59007_951_1_1623) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3129 p ec59007_951_1_99 ec59007_951_1_188 ec59007_951_1_1562 ec59007_951_1_1623 (ec59007_951_1_4203 p)

private theorem ec59007_951_1_4236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (ec59007_951_1_2417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1377 ec59007_951_1_280) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3119 p ec59007_951_1_280 (ec59007_951_1_2417 p) (ec59007_951_1_1641 p) (ec59007_951_1_4204 p)

private theorem ec59007_951_1_4237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_280 (ec59007_951_1_1641 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_280 (ec59007_951_1_2417 p) (ec59007_951_1_1641 p) (ec59007_951_1_4204 p)

private theorem ec59007_951_1_4244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_315 p) (ec59007_951_1_175 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2048 ec59007_951_1_1636) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3090 p (ec59007_951_1_175 p) (ec59007_951_1_315 p) ec59007_951_1_2048 ec59007_951_1_1636 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec59007_951_1_3085 p) (ec59007_951_1_102 p) ec59007_951_1_2048 (ec59007_951_1_3195 p)) (ec59007_951_1_4132 p)

private theorem ec59007_951_1_4245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2048 ec59007_951_1_1636) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4244 p (ec59007_951_1_166 p)

private theorem ec59007_951_1_4247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (ec59007_951_1_1352 p) ec59007_951_1_1731 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_351 p) (ec59007_951_1_1352 p)) (Nat.add ec59007_951_1_1494 ec59007_951_1_1731) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3091 p (ec59007_951_1_351 p) (ec59007_951_1_1352 p) ec59007_951_1_1494 ec59007_951_1_1731 (ec59007_951_1_4213 p)

private theorem ec59007_951_1_4248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (ec59007_951_1_922 p) ec59007_951_1_1769 → @LT.lt Real Real.instLT ec59007_951_1_283 (ec59007_951_1_922 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1559 ec59007_951_1_1769) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3088 p ec59007_951_1_283 (ec59007_951_1_922 p) ec59007_951_1_1559 ec59007_951_1_1769 (ec59007_951_1_4216 p)

private theorem ec59007_951_1_4250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.mul (Nat.succ (nat_lit 3852585664394035199)) ec59007_951_1_2407) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3093 p ec59007_951_1_2407 Bool.false (nat_lit 3852585664394035199) (ec59007_951_1_4223 p)

private theorem ec59007_951_1_4251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (ec59007_951_1_351 p) ec59007_951_1_1534 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_330 p) (ec59007_951_1_351 p)) (Nat.add ec59007_951_1_1762 ec59007_951_1_1534) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3160 p (ec59007_951_1_330 p) (ec59007_951_1_351 p) ec59007_951_1_1762 ec59007_951_1_1534 (ec59007_951_1_4210 p)

private theorem ec59007_951_1_4255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_799 (ec59007_951_1_2200 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_799 (ec59007_951_1_969 p) (ec59007_951_1_2200 p) (ec59007_951_1_4209 p)

private theorem ec59007_951_1_4259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_951_1_1751 p) (ec59007_951_1_2522 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1886 ec59007_951_1_1977) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3962 p (ec59007_951_1_3469 p)

private theorem ec59007_951_1_4260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_951_1_906 p) (ec59007_951_1_2589 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1899 ec59007_951_1_1924) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3806 p (ec59007_951_1_3719 p)

private theorem ec59007_951_1_4262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_984 p) (ec59007_951_1_242 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1749 ec59007_951_1_2011) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4137 p (ec59007_951_1_3225 p)

private theorem ec59007_951_1_4263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1749 ec59007_951_1_2011) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4262 p (ec59007_951_1_1467 p)

private theorem ec59007_951_1_4264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_984 p) (ec59007_951_1_242 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1690 ec59007_951_1_1968) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4081 p (ec59007_951_1_3291 p)

private theorem ec59007_951_1_4265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1690 ec59007_951_1_1968) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4264 p (ec59007_951_1_1467 p)

private theorem ec59007_951_1_4267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_121 ec59007_951_1_1163 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_121 (ec59007_951_1_905 p) ec59007_951_1_1163 (ec59007_951_1_4237 p)

private theorem ec59007_951_1_4270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_951_1_2381) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3093 p ec59007_951_1_2381 Bool.false (nat_lit 19660799) (ec59007_951_1_4245 p)

private theorem ec59007_951_1_4272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_561 (ec59007_951_1_2649 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_561 (ec59007_951_1_2417 p) (ec59007_951_1_2649 p) (ec59007_951_1_4231 p)

private theorem ec59007_951_1_4273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_2417 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 ec59007_951_1_561) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p ec59007_951_1_561 (ec59007_951_1_2417 p) (ec59007_951_1_2649 p) (ec59007_951_1_4231 p)

private theorem ec59007_951_1_4274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (ec59007_951_1_2417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_561) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_561 (ec59007_951_1_2417 p) (ec59007_951_1_2649 p) (ec59007_951_1_4231 p)

private theorem ec59007_951_1_4278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1547 p) (ec59007_951_1_854 p)) (Nat.add ec59007_951_1_1901 ec59007_951_1_1923) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3826 p (ec59007_951_1_3727 p)

private theorem ec59007_951_1_4280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (ec59007_951_1_315 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1476 ec59007_951_1_711) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3154 p ec59007_951_1_711 (ec59007_951_1_315 p) (ec59007_951_1_2076 p) (ec59007_951_1_4255 p)

private theorem ec59007_951_1_4281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_711 (ec59007_951_1_2076 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_711 (ec59007_951_1_315 p) (ec59007_951_1_2076 p) (ec59007_951_1_4255 p)

private theorem ec59007_951_1_4288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_315 p) (ec59007_951_1_175 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1993 ec59007_951_1_1639) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3237 p (ec59007_951_1_4151 p)

private theorem ec59007_951_1_4289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1993 ec59007_951_1_1639) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4288 p (ec59007_951_1_166 p)

private theorem ec59007_951_1_4295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 9830399)) ec59007_951_1_2408) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_2408 Bool.false (nat_lit 9830399) (ec59007_951_1_4263 p)

private theorem ec59007_951_1_4296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) ec59007_951_1_47 ec59007_951_1_556 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3121 p ec59007_951_1_47 ec59007_951_1_910 ec59007_951_1_556 (ec59007_951_1_4267 p)

private theorem ec59007_951_1_4297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) ec59007_951_1_910 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1377 ec59007_951_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3119 p ec59007_951_1_47 ec59007_951_1_910 ec59007_951_1_556 (ec59007_951_1_4267 p)

private theorem ec59007_951_1_4299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.mul (Nat.succ (nat_lit 3865470173183999999)) ec59007_951_1_2353) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3124 p ec59007_951_1_2353 Bool.false (nat_lit 3865470173183999999) (ec59007_951_1_4265 p)

private theorem ec59007_951_1_4300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec59007_951_1_2417 p)) (Nat.mul (nat_lit 8) ec59007_951_1_1642) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3140 p (ec59007_951_1_2417 p) ec59007_951_1_1642 (nat_lit 8) (ec59007_951_1_4274 p)

private theorem ec59007_951_1_4301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) ec59007_951_1_910 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_401) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_401 ec59007_951_1_910 (ec59007_951_1_2595 p) (ec59007_951_1_4272 p)

private theorem ec59007_951_1_4302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_910) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 ec59007_951_1_401) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p ec59007_951_1_401 ec59007_951_1_910 (ec59007_951_1_2595 p) (ec59007_951_1_4272 p)

private theorem ec59007_951_1_4303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_401 (ec59007_951_1_2595 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_401 ec59007_951_1_910 (ec59007_951_1_2595 p) (ec59007_951_1_4272 p)

private theorem ec59007_951_1_4304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_2385 p) ec59007_951_1_2246 → @Eq Real (ec59007_951_1_2417 p) (ec59007_951_1_2385 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1625 ec59007_951_1_2246) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3146 p (ec59007_951_1_2417 p) (ec59007_951_1_2385 p) ec59007_951_1_1625 ec59007_951_1_2246 (ec59007_951_1_4273 p)

private theorem ec59007_951_1_4305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_491 (ec59007_951_1_1972 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_491 ec59007_951_1_97 (ec59007_951_1_1972 p) (ec59007_951_1_4281 p)

private theorem ec59007_951_1_4306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) ec59007_951_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1476 ec59007_951_1_491) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3154 p ec59007_951_1_491 ec59007_951_1_97 (ec59007_951_1_1972 p) (ec59007_951_1_4281 p)

private theorem ec59007_951_1_4307 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1476 ec59007_951_1_491) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3152 p ec59007_951_1_491 ec59007_951_1_97 (ec59007_951_1_1972 p) (ec59007_951_1_4281 p)

private theorem ec59007_951_1_4312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_969 p) (ec59007_951_1_975 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2018 ec59007_951_1_1677) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3145 p (ec59007_951_1_975 p) (ec59007_951_1_969 p) ec59007_951_1_2018 ec59007_951_1_1677 (ec59007_951_1_3136 p ec59007_951_1_1383 (ec59007_951_1_975 p) (ec59007_951_1_3113 p) (ec59007_951_1_3138 p)) (ec59007_951_1_4196 p)

private theorem ec59007_951_1_4313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_951_1_2339) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3124 p ec59007_951_1_2339 Bool.false (nat_lit 19660799) (ec59007_951_1_4289 p)

private theorem ec59007_951_1_4314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2018 ec59007_951_1_1677) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4312 p (ec59007_951_1_1430 p)

private theorem ec59007_951_1_4317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) ec59007_951_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1377 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3119 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 285221356037131944558258240305009789280)) (ec59007_951_1_4296 p)

private theorem ec59007_951_1_4318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_168) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1377 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3122 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 285221356037131944558258240305009789280)) (ec59007_951_1_4296 p)

private theorem ec59007_951_1_4321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec59007_951_1_910) (Nat.mul (nat_lit 1) ec59007_951_1_1452) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3126 p ec59007_951_1_910 ec59007_951_1_1452 (nat_lit 1) (ec59007_951_1_4297 p)

private theorem ec59007_951_1_4323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_951_1_2335 p))) (Nat.mul (nat_lit 2) ec59007_951_1_1676) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (Nat.add (Nat.add ec59007_951_1_3097 ec59007_951_1_3175) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec59007_951_1_1676) ec59007_951_1_1529)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (Nat.add ec59007_951_1_3097 ec59007_951_1_3175) s → @LE.le Real Real.instLE (ec59007_951_1_2417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_951_1_2335 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p) (Nat.add ec59007_951_1_3097 ec59007_951_1_3175) (ec59007_951_1_2417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_951_1_2335 p)) ec59007_951_1_1529 (Nat.mul (nat_lit 2) ec59007_951_1_1676) (ec59007_951_1_4236 p)

private theorem ec59007_951_1_4326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) ec59007_951_1_2759 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_2370 ec59007_951_1_2759) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3132 p ec59007_951_1_2370 ec59007_951_1_2759 Bool.false Bool.true (ec59007_951_1_4299 p)

private theorem ec59007_951_1_4327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_951_1_910) (Nat.mul (nat_lit 100) ec59007_951_1_1583) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3140 p ec59007_951_1_910 ec59007_951_1_1583 (nat_lit 100) (ec59007_951_1_4301 p)

private theorem ec59007_951_1_4329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) ec59007_951_1_97 ec59007_951_1_1664 → @Eq Real ec59007_951_1_97 ec59007_951_1_910 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1595 ec59007_951_1_1664) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3145 p ec59007_951_1_910 ec59007_951_1_97 ec59007_951_1_1595 ec59007_951_1_1664 (ec59007_951_1_4302 p)

private theorem ec59007_951_1_4330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (ec59007_951_1_2489 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_263) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_263 (ec59007_951_1_2489 p) (ec59007_951_1_1200 p) (ec59007_951_1_4303 p)

private theorem ec59007_951_1_4331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_263 (ec59007_951_1_1200 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_263 (ec59007_951_1_2489 p) (ec59007_951_1_1200 p) (ec59007_951_1_4303 p)

private theorem ec59007_951_1_4332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_2489 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 ec59007_951_1_263) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p ec59007_951_1_263 (ec59007_951_1_2489 p) (ec59007_951_1_1200 p) (ec59007_951_1_4303 p)

private theorem ec59007_951_1_4334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1755 p) ec59007_951_1_954) (Nat.add ec59007_951_1_2037 ec59007_951_1_1607) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3239 p (ec59007_951_1_4191 p)

private theorem ec59007_951_1_4335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec59007_951_1_97) (Nat.mul (nat_lit 3) ec59007_951_1_1683) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3161 p ec59007_951_1_97 ec59007_951_1_1683 (nat_lit 3) (ec59007_951_1_4306 p)

private theorem ec59007_951_1_4336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1476 ec59007_951_1_372) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3152 p ec59007_951_1_372 ec59007_951_1_99 (ec59007_951_1_1838 p) (ec59007_951_1_4305 p)

private theorem ec59007_951_1_4338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_372 (ec59007_951_1_1838 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_372 ec59007_951_1_99 (ec59007_951_1_1838 p) (ec59007_951_1_4305 p)

private theorem ec59007_951_1_4339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) ec59007_951_1_910 ec59007_951_1_1589 → @Eq Real ec59007_951_1_97 ec59007_951_1_910 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_1685 ec59007_951_1_1589) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3158 p ec59007_951_1_97 ec59007_951_1_910 ec59007_951_1_1685 ec59007_951_1_1589 (ec59007_951_1_4307 p)

private theorem ec59007_951_1_4341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec59007_951_1_2383) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_2383 Bool.false (nat_lit 1638399) (ec59007_951_1_4314 p)

private theorem ec59007_951_1_4342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) ec59007_951_1_2620 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_2354 ec59007_951_1_2620) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3132 p ec59007_951_1_2354 ec59007_951_1_2620 Bool.false Bool.false (ec59007_951_1_4313 p)

private theorem ec59007_951_1_4344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec59007_951_1_168) (Nat.mul (nat_lit 1048576) ec59007_951_1_1415) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3151 p (nat_lit 1048576) (ec59007_951_1_4317 p)

private theorem ec59007_951_1_4345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec59007_951_1_168)) (Nat.mul (nat_lit 18446744073709551616) ec59007_951_1_1417) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3130 p ec59007_951_1_168 ec59007_951_1_1417 (nat_lit 18446744073709551616) (ec59007_951_1_4318 p)

private theorem ec59007_951_1_4347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_302) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 ec59007_951_1_111) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p ec59007_951_1_111 ec59007_951_1_302 (ec59007_951_1_972 p) (ec59007_951_1_4331 p)

private theorem ec59007_951_1_4348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) ec59007_951_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_111) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_111 ec59007_951_1_302 (ec59007_951_1_972 p) (ec59007_951_1_4331 p)

private theorem ec59007_951_1_4349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_111 (ec59007_951_1_972 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_111 ec59007_951_1_302 (ec59007_951_1_972 p) (ec59007_951_1_4331 p)

private theorem ec59007_951_1_4352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_264 (ec59007_951_1_1392 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_264 (ec59007_951_1_905 p) (ec59007_951_1_1392 p) (ec59007_951_1_4338 p)

private theorem ec59007_951_1_4354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_2435 p) ec59007_951_1_1655 → @Eq Real (ec59007_951_1_2489 p) (ec59007_951_1_2435 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1558 ec59007_951_1_1655) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3146 p (ec59007_951_1_2489 p) (ec59007_951_1_2435 p) ec59007_951_1_1558 ec59007_951_1_1655 (ec59007_951_1_4332 p)

private theorem ec59007_951_1_4355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) ec59007_951_1_188 ec59007_951_1_1704 → @Eq Real ec59007_951_1_99 ec59007_951_1_188 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_1657 ec59007_951_1_1704) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3158 p ec59007_951_1_99 ec59007_951_1_188 ec59007_951_1_1657 ec59007_951_1_1704 (ec59007_951_1_4336 p)

private theorem ec59007_951_1_4361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (ec59007_951_1_922 p) ec59007_951_1_1732 → @LT.lt Real Real.instLT ec59007_951_1_283 (ec59007_951_1_922 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1436 ec59007_951_1_1732) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3131 p ec59007_951_1_283 (ec59007_951_1_922 p) ec59007_951_1_1436 ec59007_951_1_1732 (ec59007_951_1_4345 p)

private theorem ec59007_951_1_4362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2531 p) (ec59007_951_1_932 p)) (Nat.add ec59007_951_1_1944 ec59007_951_1_1964) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3889 p (ec59007_951_1_3797 p)

private theorem ec59007_951_1_4365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_15 (ec59007_951_1_735 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_15 ec59007_951_1_168 (ec59007_951_1_735 p) (ec59007_951_1_4349 p)

private theorem ec59007_951_1_4366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_168) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 ec59007_951_1_15) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p ec59007_951_1_15 ec59007_951_1_168 (ec59007_951_1_735 p) (ec59007_951_1_4349 p)

private theorem ec59007_951_1_4367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) ec59007_951_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_15) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_15 ec59007_951_1_168 (ec59007_951_1_735 p) (ec59007_951_1_4349 p)

private theorem ec59007_951_1_4368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_330 p) (ec59007_951_1_942 p))) (Nat.add ec59007_951_1_1701 ec59007_951_1_2002) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4193 p (ec59007_951_1_3302 p)

private theorem ec59007_951_1_4369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) ec59007_951_1_352 ec59007_951_1_1532 → @Eq Real ec59007_951_1_302 ec59007_951_1_352 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1530 ec59007_951_1_1532) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3146 p ec59007_951_1_302 ec59007_951_1_352 ec59007_951_1_1530 ec59007_951_1_1532 (ec59007_951_1_4347 p)

private theorem ec59007_951_1_4371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_2489 p) ec59007_951_1_1557 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_951_1_302 (ec59007_951_1_2489 p)) (Nat.add ec59007_951_1_1509 ec59007_951_1_1557) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3149 p ec59007_951_1_302 (ec59007_951_1_2489 p) ec59007_951_1_1509 ec59007_951_1_1557 (ec59007_951_1_4348 p)

private theorem ec59007_951_1_4375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_125 (ec59007_951_1_968 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_125 ec59007_951_1_910 (ec59007_951_1_968 p) (ec59007_951_1_4352 p)

private theorem ec59007_951_1_4376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) ec59007_951_1_910 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1476 ec59007_951_1_125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3154 p ec59007_951_1_125 ec59007_951_1_910 (ec59007_951_1_968 p) (ec59007_951_1_4352 p)

private theorem ec59007_951_1_4383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_951_1_906 p) (ec59007_951_1_2589 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1827 ec59007_951_1_1850) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3909 p (ec59007_951_1_3823 p)

private theorem ec59007_951_1_4384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_351 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p (nat_lit 1) (ec59007_951_1_351 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 725355491768777505309097984)) (ec59007_951_1_4365 p)

private theorem ec59007_951_1_4385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (ec59007_951_1_351 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p (nat_lit 1) (ec59007_951_1_351 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 725355491768777505309097984)) (ec59007_951_1_4365 p)

private theorem ec59007_951_1_4386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec59007_951_1_168)) (Nat.mul (nat_lit 18446744073709551616) ec59007_951_1_1472) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3167 p (nat_lit 18446744073709551616) (ec59007_951_1_4366 p)

private theorem ec59007_951_1_4387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec59007_951_1_168)) (Nat.mul (nat_lit 69) ec59007_951_1_1472) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3167 p (nat_lit 69) (ec59007_951_1_4366 p)

private theorem ec59007_951_1_4388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) ec59007_951_1_168) (Nat.mul (nat_lit 16) ec59007_951_1_1486) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3166 p (nat_lit 16) (ec59007_951_1_4367 p)

private theorem ec59007_951_1_4389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec59007_951_1_168) (Nat.mul (nat_lit 1048576) ec59007_951_1_1486) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3166 p (nat_lit 1048576) (ec59007_951_1_4367 p)

private theorem ec59007_951_1_4392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_1159 p) ec59007_951_1_1986 → @Eq Real (ec59007_951_1_1159 p) (ec59007_951_1_424 p (ec59007_951_1_942 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2373 ec59007_951_1_1986) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3145 p (ec59007_951_1_424 p (ec59007_951_1_942 p)) (ec59007_951_1_1159 p) ec59007_951_1_2373 ec59007_951_1_1986 (ec59007_951_1_4368 p)

private theorem ec59007_951_1_4395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) ec59007_951_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1476 ec59007_951_1_18) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3154 p ec59007_951_1_18 ec59007_951_1_168 (ec59007_951_1_672 p) (ec59007_951_1_4375 p)

private theorem ec59007_951_1_4396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) ec59007_951_1_18 (ec59007_951_1_672 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3155 p ec59007_951_1_18 ec59007_951_1_168 (ec59007_951_1_672 p) (ec59007_951_1_4375 p)

private theorem ec59007_951_1_4397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec59007_951_1_910) (Nat.mul (nat_lit 1) ec59007_951_1_1589) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3170 p (nat_lit 1) (ec59007_951_1_4376 p)

private theorem ec59007_951_1_4399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec59007_951_1_910) (Nat.mul (nat_lit 4) ec59007_951_1_1589) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3170 p (nat_lit 4) (ec59007_951_1_4376 p)

private theorem ec59007_951_1_4401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_2531 p)) (ec59007_951_1_1462 ec59007_951_1_1164) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (Nat.add (Nat.add ec59007_951_1_3134 ec59007_951_1_3177) (Nat.mul (Nat.succ n) (Nat.add (ec59007_951_1_1462 ec59007_951_1_1164) (Nat.add ec59007_951_1_2037 ec59007_951_1_1607))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (Nat.add ec59007_951_1_3134 ec59007_951_1_3177) Bool.true → @LT.lt Real Real.instLT (ec59007_951_1_1985 p) (ec59007_951_1_2531 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p) (Nat.add ec59007_951_1_3134 ec59007_951_1_3177) (ec59007_951_1_1985 p) (ec59007_951_1_2531 p) (Nat.add ec59007_951_1_2037 ec59007_951_1_1607) (ec59007_951_1_1462 ec59007_951_1_1164) (ec59007_951_1_4334 p)

private theorem ec59007_951_1_4406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_168 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add (nat_lit 0) ec59007_951_1_1486) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3141 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_168 (nat_lit 0) ec59007_951_1_1486 (ec59007_951_1_3147 p) (ec59007_951_1_4367 p)

private theorem ec59007_951_1_4407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add (nat_lit 0) ec59007_951_1_1486) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4406 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec59007_951_1_4408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_97) ec59007_951_1_1649 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_351 p) ec59007_951_1_97)) (Nat.add ec59007_951_1_1434 ec59007_951_1_1649) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3150 p (ec59007_951_1_351 p) ec59007_951_1_97 ec59007_951_1_1434 ec59007_951_1_1649 (ec59007_951_1_4384 p)

private theorem ec59007_951_1_4409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) ec59007_951_1_950 ec59007_951_1_1626 → @LT.lt Real Real.instLT ec59007_951_1_327 ec59007_951_1_950 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1524 ec59007_951_1_1626) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3141 p ec59007_951_1_327 ec59007_951_1_950 ec59007_951_1_1524 ec59007_951_1_1626 (ec59007_951_1_4387 p)

private theorem ec59007_951_1_4410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_922 p) ec59007_951_1_1770 → @LT.lt Real Real.instLT ec59007_951_1_283 (ec59007_951_1_922 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1533 ec59007_951_1_1770) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3141 p ec59007_951_1_283 (ec59007_951_1_922 p) ec59007_951_1_1533 ec59007_951_1_1770 (ec59007_951_1_4386 p)

private theorem ec59007_951_1_4412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (ec59007_951_1_351 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1476 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3154 p (nat_lit 1) (ec59007_951_1_351 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 284270647092476177356855956533213921280)) (ec59007_951_1_4396 p)

private theorem ec59007_951_1_4413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec59007_951_1_168) (Nat.mul (nat_lit 1048576) ec59007_951_1_1556) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3168 p (nat_lit 1048576) (ec59007_951_1_4395 p)

private theorem ec59007_951_1_4417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_927 p) (ec59007_951_1_926 p)) (Nat.add ec59007_951_1_1806 ec59007_951_1_1884) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3964 p (ec59007_951_1_3807 p)

private theorem ec59007_951_1_4418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_991 p) (ec59007_951_1_89 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1822 ec59007_951_1_1874) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3937 p (ec59007_951_1_3845 p)

private theorem ec59007_951_1_4419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1822 ec59007_951_1_1874) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4418 p (ec59007_951_1_1425 p)

private theorem ec59007_951_1_4422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 181338872942194376177565695)) ec59007_951_1_1543) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_1543 Bool.true (nat_lit 181338872942194376177565695) (ec59007_951_1_4407 p)

private theorem ec59007_951_1_4424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_315 p) (ec59007_951_1_175 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_2058 ec59007_951_1_1693) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3309 p (ec59007_951_1_4280 p)

private theorem ec59007_951_1_4425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_2058 ec59007_951_1_1693) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4424 p (ec59007_951_1_166 p)

private theorem ec59007_951_1_4426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_984 p) (ec59007_951_1_242 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_1813 ec59007_951_1_2023) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4182 p (ec59007_951_1_3473 p)

private theorem ec59007_951_1_4429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_1813 ec59007_951_1_2023) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4426 p (ec59007_951_1_1467 p)

private theorem ec59007_951_1_4433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.mul (Nat.succ (nat_lit 5878579199)) ec59007_951_1_2342) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3093 p ec59007_951_1_2342 Bool.false (nat_lit 5878579199) (ec59007_951_1_4419 p)

private theorem ec59007_951_1_4440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) ec59007_951_1_2140 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1577 ec59007_951_1_2140) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3144 p ec59007_951_1_1577 ec59007_951_1_2140 Bool.true Bool.true (ec59007_951_1_4422 p)

private theorem ec59007_951_1_4442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_951_1_2439) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3159 p ec59007_951_1_2439 Bool.false (nat_lit 19660799) (ec59007_951_1_4425 p)

private theorem ec59007_951_1_4445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.mul (Nat.succ (nat_lit 3852585664394035199)) ec59007_951_1_2443) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3159 p ec59007_951_1_2443 Bool.false (nat_lit 3852585664394035199) (ec59007_951_1_4429 p)

private theorem ec59007_951_1_4450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) ec59007_951_1_2593 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2359 ec59007_951_1_2593) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3092 p ec59007_951_1_2359 ec59007_951_1_2593 Bool.false Bool.true (ec59007_951_1_4433 p)

private theorem ec59007_951_1_4455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_932 p) (ec59007_951_1_925 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1948 ec59007_951_1_1593) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3617 p (ec59007_951_1_4155 p)

private theorem ec59007_951_1_4456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1948 ec59007_951_1_1593) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4455 p (ec59007_951_1_899 p)

private theorem ec59007_951_1_4459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_904 p) ec59007_951_1_953) (Nat.add ec59007_951_1_2067 ec59007_951_1_1632) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3160 p (ec59007_951_1_904 p) ec59007_951_1_953 ec59007_951_1_2067 ec59007_951_1_1632 (ec59007_951_1_3154 p ec59007_951_1_1444 (ec59007_951_1_904 p) (ec59007_951_1_3115 p) (ec59007_951_1_3153 p)) (ec59007_951_1_4399 p)

private theorem ec59007_951_1_4460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1694 p) (ec59007_951_1_1726 p)) (Nat.add ec59007_951_1_1849 ec59007_951_1_1866) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3972 p (ec59007_951_1_3893 p)

private theorem ec59007_951_1_4463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) ec59007_951_1_2656 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_2446 ec59007_951_1_2656) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3163 p ec59007_951_1_2446 ec59007_951_1_2656 Bool.false Bool.false (ec59007_951_1_4442 p)

private theorem ec59007_951_1_4464 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) ec59007_951_1_2379 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_2460 ec59007_951_1_2379) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3163 p ec59007_951_1_2460 ec59007_951_1_2379 Bool.false Bool.false (ec59007_951_1_4445 p)

private theorem ec59007_951_1_4469 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_951_1_2291) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3093 p ec59007_951_1_2291 Bool.false (nat_lit 19660799) (ec59007_951_1_4456 p)

private theorem ec59007_951_1_4470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1134 p) (ec59007_951_1_903 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1837 ec59007_951_1_1906) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4016 p (ec59007_951_1_3871 p)

private theorem ec59007_951_1_4471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1837 ec59007_951_1_1906) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4470 p (ec59007_951_1_2563 p)

private theorem ec59007_951_1_4474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_2589 p) (ec59007_951_1_2577 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1916 ec59007_951_1_2466) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3773 p (ec59007_951_1_4117 p)

private theorem ec59007_951_1_4477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) ec59007_951_1_2682 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2304 ec59007_951_1_2682) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3092 p ec59007_951_1_2304 ec59007_951_1_2682 Bool.false Bool.false (ec59007_951_1_4469 p)

private theorem ec59007_951_1_4478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_951_1_906 p) (ec59007_951_1_2589 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_1895 ec59007_951_1_1929) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4018 p (ec59007_951_1_3903 p)

private theorem ec59007_951_1_4480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_991 p) (ec59007_951_1_89 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1764 ec59007_951_1_1805) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4017 p (ec59007_951_1_3914 p)

private theorem ec59007_951_1_4481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1764 ec59007_951_1_1805) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4480 p (ec59007_951_1_1425 p)

private theorem ec59007_951_1_4483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 13107199)) ec59007_951_1_2365) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_2365 Bool.false (nat_lit 13107199) (ec59007_951_1_4471 p)

private theorem ec59007_951_1_4484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1547 p) (ec59007_951_1_1668 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1900 ec59007_951_1_2463) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3828 p (ec59007_951_1_4099 p)

private theorem ec59007_951_1_4486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1900 ec59007_951_1_2463) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4484 p (ec59007_951_1_2843 p)

private theorem ec59007_951_1_4490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.mul (Nat.succ (nat_lit 5898239399)) ec59007_951_1_2278) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3124 p ec59007_951_1_2278 Bool.false (nat_lit 5898239399) (ec59007_951_1_4481 p)

private theorem ec59007_951_1_4496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) ec59007_951_1_2857 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2380 ec59007_951_1_2857) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3144 p ec59007_951_1_2380 ec59007_951_1_2857 Bool.false Bool.false (ec59007_951_1_4483 p)

private theorem ec59007_951_1_4500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_2346 p)) (ec59007_951_1_1507 ec59007_951_1_870) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (Nat.add (Nat.add ec59007_951_1_3171 ec59007_951_1_3179) (Nat.mul (Nat.succ n) (Nat.add (ec59007_951_1_1507 ec59007_951_1_870) (Nat.add ec59007_951_1_2067 ec59007_951_1_1632))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (Nat.add ec59007_951_1_3171 ec59007_951_1_3179) Bool.true → @LT.lt Real Real.instLT (ec59007_951_1_1300 p) (ec59007_951_1_2346 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p) (Nat.add ec59007_951_1_3171 ec59007_951_1_3179) (ec59007_951_1_1300 p) (ec59007_951_1_2346 p) (Nat.add ec59007_951_1_2067 ec59007_951_1_1632) (ec59007_951_1_1507 ec59007_951_1_870) (ec59007_951_1_4459 p)

private theorem ec59007_951_1_4501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_951_1_2655) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_2655 Bool.false (nat_lit 3276799) (ec59007_951_1_4486 p)

private theorem ec59007_951_1_4504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) ec59007_951_1_2555 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_2288 ec59007_951_1_2555) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3132 p ec59007_951_1_2288 ec59007_951_1_2555 Bool.false Bool.true (ec59007_951_1_4490 p)

private theorem ec59007_951_1_4506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1159 p) (ec59007_951_1_424 p (ec59007_951_1_942 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2373 ec59007_951_1_1986) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4392 p (ec59007_951_1_3365 p)

private theorem ec59007_951_1_4514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2373 ec59007_951_1_1986) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4506 p ((ec59007_951_1_1094 p).2.2.2.2.2.2.1 ((ec59007_951_1_1074 p).1 (ec59007_951_1_1576 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 12) ec59007_951_1_156 (ec59007_951_1_1162 p) ec59007_951_1_1108 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_918 p) (nat_lit 0) ec59007_951_1_460 (ec59007_951_1_1310 p) (ec59007_951_1_2104 p) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_1765 p Bool.true Bool.false (ec59007_951_1_1424 p Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_1270 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_194 p) (nat_lit 0) ec59007_951_1_253 (ec59007_951_1_1311 p) (ec59007_951_1_2389 p) (ec59007_951_1_2628 p))) (ec59007_951_1_2838 p)))))

private theorem ec59007_951_1_4517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2212 p) (ec59007_951_1_1134 p)) (Nat.add ec59007_951_1_1795 ec59007_951_1_1833) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4059 p (ec59007_951_1_3987 p)

private theorem ec59007_951_1_4519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_2589 p) (ec59007_951_1_2577 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1851 ec59007_951_1_2395) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3854 p (ec59007_951_1_4167 p)

private theorem ec59007_951_1_4520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec59007_951_1_2648) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_2648 Bool.false (nat_lit 1638399) (ec59007_951_1_4514 p)

private theorem ec59007_951_1_4521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_951_1_917 p) (ec59007_951_1_2335 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1907 ec59007_951_1_1737) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3924 p (ec59007_951_1_4140 p)

private theorem ec59007_951_1_4529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) ec59007_951_1_2707 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2652 ec59007_951_1_2707) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3144 p ec59007_951_1_2652 ec59007_951_1_2707 Bool.false Bool.true (ec59007_951_1_4520 p)

private theorem ec59007_951_1_4538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_921 p) ec59007_951_1_284) (Nat.add ec59007_951_1_1845 ec59007_951_1_1573) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3911 p (ec59007_951_1_4218 p)

private theorem ec59007_951_1_4539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_991 p) (ec59007_951_1_89 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_1852 ec59007_951_1_1881) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4123 p (ec59007_951_1_4021 p)

private theorem ec59007_951_1_4540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_1852 ec59007_951_1_1881) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4539 p (ec59007_951_1_1425 p)

private theorem ec59007_951_1_4542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2492 p) ec59007_951_1_947) (Nat.add ec59007_951_1_1862 ec59007_951_1_1479) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3811 p (ec59007_951_1_4321 p)

private theorem ec59007_951_1_4543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_330 p) (ec59007_951_1_1578 p)) (Nat.add ec59007_951_1_1678 ec59007_951_1_1689) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4115 p (ec59007_951_1_4048 p)

private theorem ec59007_951_1_4544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (Nat.add (Nat.add ec59007_951_1_3134 ec59007_951_1_3177) (Nat.mul (Nat.succ n) (Nat.add (ec59007_951_1_1462 ec59007_951_1_1164) (Nat.add ec59007_951_1_2037 ec59007_951_1_1607))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (Nat.add ec59007_951_1_3134 ec59007_951_1_3177) Bool.true → @LT.lt Real Real.instLT (ec59007_951_1_1985 p) (ec59007_951_1_2531 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4401 p (ec59007_951_1_3651 p)

private theorem ec59007_951_1_4545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (Nat.add (Nat.add ec59007_951_1_3134 ec59007_951_1_3177) (Nat.mul (Nat.succ (nat_lit 19660799)) (Nat.add (ec59007_951_1_1462 ec59007_951_1_1164) (Nat.add ec59007_951_1_2037 ec59007_951_1_1607))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (Nat.add ec59007_951_1_3134 ec59007_951_1_3177) Bool.true → @LT.lt Real Real.instLT (ec59007_951_1_1985 p) (ec59007_951_1_2531 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4544 p (nat_lit 19660799)

private theorem ec59007_951_1_4546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476161123721171702997319680) ec59007_951_1_1447 (ec59007_951_1_3078 p)) (Nat.add ec59007_951_1_3134 ec59007_951_1_3177) Bool.true → @LT.lt Real Real.instLT (ec59007_951_1_1985 p) (ec59007_951_1_2531 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4545 p ((by decide +kernel))

private theorem ec59007_951_1_4548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.mul (Nat.succ (nat_lit 5878579199)) ec59007_951_1_2363) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3159 p ec59007_951_1_2363 Bool.false (nat_lit 5878579199) (ec59007_951_1_4540 p)

private theorem ec59007_951_1_4554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_984 p) (ec59007_951_1_922 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1781 ec59007_951_1_1752) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4097 p (ec59007_951_1_4104 p)

private theorem ec59007_951_1_4555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1781 ec59007_951_1_1752) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4554 p (ec59007_951_1_962 p)

private theorem ec59007_951_1_4560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_922 p) ec59007_951_1_284) (Nat.add ec59007_951_1_1769 ec59007_951_1_1573) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3999 p (ec59007_951_1_4218 p)

private theorem ec59007_951_1_4561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_283 (ec59007_951_1_922 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1559 ec59007_951_1_1769) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4248 p (ec59007_951_1_3969 p)

private theorem ec59007_951_1_4562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 9830399)) ec59007_951_1_2270) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_2270 Bool.false (nat_lit 9830399) (ec59007_951_1_4555 p)

private theorem ec59007_951_1_4565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1694 p) (ec59007_951_1_1804 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1848 ec59007_951_1_2425) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3973 p (ec59007_951_1_4278 p)

private theorem ec59007_951_1_4566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) ec59007_951_1_2400 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2280 ec59007_951_1_2400) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3144 p ec59007_951_1_2280 ec59007_951_1_2400 Bool.false Bool.false (ec59007_951_1_4562 p)

private theorem ec59007_951_1_4567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1848 ec59007_951_1_2425) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4565 p (ec59007_951_1_2875 p)

private theorem ec59007_951_1_4570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_351 p) (ec59007_951_1_1352 p)) (Nat.add ec59007_951_1_1494 ec59007_951_1_1731) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4247 p (ec59007_951_1_4034 p)

private theorem ec59007_951_1_4573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_951_1_2636) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_2636 Bool.false (nat_lit 3276799) (ec59007_951_1_4567 p)

private theorem ec59007_951_1_4574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1755 p) (ec59007_951_1_1697 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2032 ec59007_951_1_2222) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3243 p (ec59007_951_1_4543 p)

private theorem ec59007_951_1_4577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_905 p) (ec59007_951_1_315 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1644 ec59007_951_1_1597) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4156 p (ec59007_951_1_4153 p)

private theorem ec59007_951_1_4578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1644 ec59007_951_1_1597) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4577 p (ec59007_951_1_1729 p)

private theorem ec59007_951_1_4581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) ec59007_951_1_2661 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2638 ec59007_951_1_2661) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3144 p ec59007_951_1_2638 ec59007_951_1_2661 Bool.false Bool.false (ec59007_951_1_4573 p)

private theorem ec59007_951_1_4582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_2589 p) (ec59007_951_1_2577 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_1938 ec59007_951_1_2482) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3943 p (ec59007_951_1_4362 p)

private theorem ec59007_951_1_4583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_951_1_2149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3093 p ec59007_951_1_2149 Bool.false (nat_lit 19660799) (ec59007_951_1_4578 p)

private theorem ec59007_951_1_4584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_921 p) ec59007_951_1_284) (Nat.add ec59007_951_1_1772 ec59007_951_1_1435) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3975 p (ec59007_951_1_4344 p)

private theorem ec59007_951_1_4586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_330 p) (ec59007_951_1_2335 p)) (Nat.add ec59007_951_1_1696 ec59007_951_1_1737) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4194 p (ec59007_951_1_4140 p)

private theorem ec59007_951_1_4589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2032 ec59007_951_1_2222) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4574 p (ec59007_951_1_3190 p)

private theorem ec59007_951_1_4592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) ec59007_951_1_2399 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2159 ec59007_951_1_2399) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3092 p ec59007_951_1_2159 ec59007_951_1_2399 Bool.false Bool.false (ec59007_951_1_4583 p)

private theorem ec59007_951_1_4594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2485 ec59007_951_1_2432) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4118 p (ec59007_951_1_4250 p)

private theorem ec59007_951_1_4595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_951_1_2607) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3093 p ec59007_951_1_2607 Bool.false (nat_lit 19660799) (ec59007_951_1_4589 p)

private theorem ec59007_951_1_4599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) ec59007_951_1_2786 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2744 ec59007_951_1_2786) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3092 p ec59007_951_1_2744 ec59007_951_1_2786 Bool.false Bool.true (ec59007_951_1_4594 p)

private theorem ec59007_951_1_4600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) ec59007_951_1_2226 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2613 ec59007_951_1_2226) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3092 p ec59007_951_1_2613 ec59007_951_1_2226 Bool.false Bool.true (ec59007_951_1_4595 p)

private theorem ec59007_951_1_4601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_922 p) ec59007_951_1_284) (Nat.add ec59007_951_1_1732 ec59007_951_1_1435) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4046 p (ec59007_951_1_4344 p)

private theorem ec59007_951_1_4602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_283 (ec59007_951_1_922 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1436 ec59007_951_1_1732) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4361 p (ec59007_951_1_4024 p)

private theorem ec59007_951_1_4604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2492 p) ec59007_951_1_947) (Nat.add ec59007_951_1_1921 ec59007_951_1_1643) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3977 p (ec59007_951_1_4397 p)

private theorem ec59007_951_1_4605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_951_1_1016 p) (ec59007_951_1_1089 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2007 ec59007_951_1_2242) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3467 p (ec59007_951_1_4538 p)

private theorem ec59007_951_1_4606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2007 ec59007_951_1_2242) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4605 p (ec59007_951_1_1197 p)

private theorem ec59007_951_1_4607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1134 p) ec59007_951_1_284) (Nat.add ec59007_951_1_1833 ec59007_951_1_1539) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4015 p (ec59007_951_1_4389 p)

private theorem ec59007_951_1_4612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (Nat.add (Nat.add ec59007_951_1_3097 ec59007_951_1_3175) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec59007_951_1_1676) ec59007_951_1_1529)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (Nat.add ec59007_951_1_3097 ec59007_951_1_3175) s → @LE.le Real Real.instLE (ec59007_951_1_2417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_951_1_2335 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4323 p (ec59007_951_1_4119 p)

private theorem ec59007_951_1_4613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (Nat.add (Nat.add ec59007_951_1_3097 ec59007_951_1_3175) (Nat.mul (Nat.succ (nat_lit 299)) (Nat.add (Nat.mul (nat_lit 2) ec59007_951_1_1676) ec59007_951_1_1529)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (Nat.add ec59007_951_1_3097 ec59007_951_1_3175) s → @LE.le Real Real.instLE (ec59007_951_1_2417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_951_1_2335 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4612 p (nat_lit 299)

private theorem ec59007_951_1_4614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (Nat.add ec59007_951_1_3097 ec59007_951_1_3175) s → @LE.le Real Real.instLE (ec59007_951_1_2417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_951_1_2335 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4613 p ((by decide +kernel))

private theorem ec59007_951_1_4615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 285221356037131944558258240305009789280) ec59007_951_1_1377 (ec59007_951_1_3116 p)) (Nat.add ec59007_951_1_3097 ec59007_951_1_3175) Bool.true → @LE.le Real Real.instLE (ec59007_951_1_2417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_951_1_2335 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4614 p Bool.true

private theorem ec59007_951_1_4617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_951_1_99 ec59007_951_1_188 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1562 ec59007_951_1_1623) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4234 p (ec59007_951_1_4200 p)

private theorem ec59007_951_1_4618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1562 ec59007_951_1_1623) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4617 p ec59007_951_1_346

private theorem ec59007_951_1_4620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.mul (Nat.succ (nat_lit 5878579199)) ec59007_951_1_2605) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3093 p ec59007_951_1_2605 Bool.true (nat_lit 5878579199) (ec59007_951_1_4606 p)

private theorem ec59007_951_1_4624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_951_1_2134) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3124 p ec59007_951_1_2134 Bool.false (nat_lit 19660799) (ec59007_951_1_4618 p)

private theorem ec59007_951_1_4627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) ec59007_951_1_2819 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2614 ec59007_951_1_2819) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3092 p ec59007_951_1_2614 ec59007_951_1_2819 Bool.true Bool.true (ec59007_951_1_4620 p)

private theorem ec59007_951_1_4630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_951_1_97 ec59007_951_1_910 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1606 ec59007_951_1_1452) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4202 p (ec59007_951_1_4297 p)

private theorem ec59007_951_1_4631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1606 ec59007_951_1_1452) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4630 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec59007_951_1_4632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) ec59007_951_1_2101 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_2153 ec59007_951_1_2101) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3132 p ec59007_951_1_2153 ec59007_951_1_2101 Bool.false Bool.false (ec59007_951_1_4624 p)

private theorem ec59007_951_1_4634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_283 (ec59007_951_1_922 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1533 ec59007_951_1_1770) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4410 p (ec59007_951_1_4067 p)

private theorem ec59007_951_1_4635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1352 p) (ec59007_951_1_1302 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1720 ec59007_951_1_2340) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4058 p (ec59007_951_1_4417 p)

private theorem ec59007_951_1_4636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.mul (Nat.succ (nat_lit 58982399)) ec59007_951_1_2093) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3124 p ec59007_951_1_2093 Bool.false (nat_lit 58982399) (ec59007_951_1_4631 p)

private theorem ec59007_951_1_4637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_921 p) ec59007_951_1_284) (Nat.add ec59007_951_1_1864 ec59007_951_1_1612) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4083 p (ec59007_951_1_4413 p)

private theorem ec59007_951_1_4638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1720 ec59007_951_1_2340) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4635 p (ec59007_951_1_3185 p)

private theorem ec59007_951_1_4639 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_951_1_97 ec59007_951_1_910 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1595 ec59007_951_1_1664) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4329 p (ec59007_951_1_4232 p)

private theorem ec59007_951_1_4640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1595 ec59007_951_1_1664) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4639 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec59007_951_1_4641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_951_1_2592) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3093 p ec59007_951_1_2592 Bool.false (nat_lit 19660799) (ec59007_951_1_4638 p)

private theorem ec59007_951_1_4642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_951_1_1017 p) (ec59007_951_1_1098 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1982 ec59007_951_1_2213) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3591 p (ec59007_951_1_4560 p)

private theorem ec59007_951_1_4643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1982 ec59007_951_1_2213) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4642 p (ec59007_951_1_1198 p)

private theorem ec59007_951_1_4645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_2212 p) (ec59007_951_1_2248 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1802 ec59007_951_1_2352) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4064 p (ec59007_951_1_4460 p)

private theorem ec59007_951_1_4646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec59007_951_1_2156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_2156 Bool.false (nat_lit 1638399) (ec59007_951_1_4640 p)

private theorem ec59007_951_1_4647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_922 p) ec59007_951_1_284) (Nat.add ec59007_951_1_1835 ec59007_951_1_1612) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4157 p (ec59007_951_1_4413 p)

private theorem ec59007_951_1_4649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1802 ec59007_951_1_2352) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4645 p (ec59007_951_1_3022 p)

private theorem ec59007_951_1_4650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1559 ec59007_951_1_1769) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4561 p (ec59007_951_1_3645 p)

private theorem ec59007_951_1_4651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_2531 p) (ec59007_951_1_2551 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1883 ec59007_951_1_2236) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3762 p (ec59007_951_1_4542 p)

private theorem ec59007_951_1_4652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) ec59007_951_1_2515 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2597 ec59007_951_1_2515) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3092 p ec59007_951_1_2597 ec59007_951_1_2515 Bool.false Bool.false (ec59007_951_1_4641 p)

private theorem ec59007_951_1_4653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.mul (Nat.succ (nat_lit 220)) ec59007_951_1_2588) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3093 p ec59007_951_1_2588 Bool.true (nat_lit 220) (ec59007_951_1_4643 p)

private theorem ec59007_951_1_4654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_951_1_1016 p) (ec59007_951_1_1089 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1974 ec59007_951_1_2168) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3472 p (ec59007_951_1_4584 p)

private theorem ec59007_951_1_4655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1974 ec59007_951_1_2168) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4654 p (ec59007_951_1_1197 p)

private theorem ec59007_951_1_4657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) ec59007_951_1_2429 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2174 ec59007_951_1_2429) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3144 p ec59007_951_1_2174 ec59007_951_1_2429 Bool.false Bool.false (ec59007_951_1_4646 p)

private theorem ec59007_951_1_4658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.mul (Nat.succ (nat_lit 3852585664394034978)) ec59007_951_1_2218) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3093 p ec59007_951_1_2218 Bool.true (nat_lit 3852585664394034978) (ec59007_951_1_4650 p)

private theorem ec59007_951_1_4659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_951_1_2608) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_2608 Bool.false (nat_lit 3276799) (ec59007_951_1_4649 p)

private theorem ec59007_951_1_4660 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2346 p) ec59007_951_1_947) (Nat.add ec59007_951_1_1778 ec59007_951_1_1643) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4215 p (ec59007_951_1_4397 p)

private theorem ec59007_951_1_4661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_351 p) (ec59007_951_1_969 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1680 ec59007_951_1_1458) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4226 p (ec59007_951_1_4385 p)

private theorem ec59007_951_1_4662 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1680 ec59007_951_1_1458) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4661 p (ec59007_951_1_1544 p)

private theorem ec59007_951_1_4663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.mul (Nat.succ (nat_lit 5898239399)) ec59007_951_1_2565) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3124 p ec59007_951_1_2565 Bool.true (nat_lit 5898239399) (ec59007_951_1_4655 p)

private theorem ec59007_951_1_4664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_2489 p) (ec59007_951_1_2435 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1558 ec59007_951_1_1655) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4354 p (ec59007_951_1_4300 p)

private theorem ec59007_951_1_4665 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1558 ec59007_951_1_1655) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4664 p (ec59007_951_1_2866 p)

private theorem ec59007_951_1_4668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec59007_951_1_2120) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_2120 Bool.false (nat_lit 1638399) (ec59007_951_1_4662 p)

private theorem ec59007_951_1_4669 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_351 p) ec59007_951_1_97)) (Nat.add ec59007_951_1_1434 ec59007_951_1_1649) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4408 p (ec59007_951_1_4233 p)

private theorem ec59007_951_1_4670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) ec59007_951_1_2798 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_2569 ec59007_951_1_2798) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3132 p ec59007_951_1_2569 ec59007_951_1_2798 Bool.true Bool.true (ec59007_951_1_4663 p)

private theorem ec59007_951_1_4671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_330 p) (ec59007_951_1_351 p)) (Nat.add ec59007_951_1_1762 ec59007_951_1_1534) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4251 p (ec59007_951_1_4412 p)

private theorem ec59007_951_1_4674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_951_1_99 ec59007_951_1_188 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_1657 ec59007_951_1_1704) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4355 p (ec59007_951_1_4335 p)

private theorem ec59007_951_1_4675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 204799)) ec59007_951_1_2146) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_2146 Bool.false (nat_lit 204799) (ec59007_951_1_4665 p)

private theorem ec59007_951_1_4676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_1657 ec59007_951_1_1704) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4674 p ec59007_951_1_346

private theorem ec59007_951_1_4678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) ec59007_951_1_2711 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2141 ec59007_951_1_2711) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3144 p ec59007_951_1_2141 ec59007_951_1_2711 Bool.false Bool.false (ec59007_951_1_4668 p)

private theorem ec59007_951_1_4679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_942 p) ec59007_951_1_2001 → @Eq Real (ec59007_951_1_942 p) (ec59007_951_1_400 p ec59007_951_1_97) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2111 ec59007_951_1_2001) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3145 p (ec59007_951_1_400 p ec59007_951_1_97) (ec59007_951_1_942 p) ec59007_951_1_2111 ec59007_951_1_2001 (ec59007_951_1_4669 p)

private theorem ec59007_951_1_4680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_951_1_302 (ec59007_951_1_2489 p)) (Nat.add ec59007_951_1_1509 ec59007_951_1_1557) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4371 p (ec59007_951_1_4330 p)

private theorem ec59007_951_1_4684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_951_1_1159 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1134 p) ec59007_951_1_284) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1996 ec59007_951_1_2221) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3489 p (ec59007_951_1_4607 p)

private theorem ec59007_951_1_4686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_951_1_97 ec59007_951_1_910 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_1685 ec59007_951_1_1589) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4339 p (ec59007_951_1_4376 p)

private theorem ec59007_951_1_4687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_1685 ec59007_951_1_1589) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4686 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec59007_951_1_4688 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_951_1_2214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3159 p ec59007_951_1_2214 Bool.false (nat_lit 19660799) (ec59007_951_1_4676 p)

private theorem ec59007_951_1_4689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) ec59007_951_1_2535 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2163 ec59007_951_1_2535) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3144 p ec59007_951_1_2163 ec59007_951_1_2535 Bool.false Bool.false (ec59007_951_1_4675 p)

private theorem ec59007_951_1_4690 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1996 ec59007_951_1_2221) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4684 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_951_1_1134 p)).2.1 (ec59007_951_1_3025 p))

private theorem ec59007_951_1_4692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.mul (Nat.succ (nat_lit 58982399)) ec59007_951_1_2165) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3159 p ec59007_951_1_2165 Bool.false (nat_lit 58982399) (ec59007_951_1_4687 p)

private theorem ec59007_951_1_4693 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) ec59007_951_1_2191 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_2229 ec59007_951_1_2191) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3163 p ec59007_951_1_2229 ec59007_951_1_2191 Bool.false Bool.false (ec59007_951_1_4688 p)

private theorem ec59007_951_1_4694 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_327 ec59007_951_1_950 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1524 ec59007_951_1_1626) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4409 p (ec59007_951_1_4327 p)

private theorem ec59007_951_1_4695 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1524 ec59007_951_1_1626) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4694 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec59007_951_1_4696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 24)) ec59007_951_1_2594) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_2594 Bool.true (nat_lit 24) (ec59007_951_1_4690 p)

private theorem ec59007_951_1_4697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_951_1_1017 p) (ec59007_951_1_1098 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1935 ec59007_951_1_2150) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3626 p (ec59007_951_1_4601 p)

private theorem ec59007_951_1_4698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1935 ec59007_951_1_2150) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4697 p (ec59007_951_1_1198 p)

private theorem ec59007_951_1_4699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_1436 ec59007_951_1_1732) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4602 p (ec59007_951_1_3645 p)

private theorem ec59007_951_1_4701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 16383)) ec59007_951_1_2122) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_2122 Bool.true (nat_lit 16383) (ec59007_951_1_4695 p)

private theorem ec59007_951_1_4702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_951_1_302 ec59007_951_1_352 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1530 ec59007_951_1_1532) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4369 p (ec59007_951_1_4388 p)

private theorem ec59007_951_1_4703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1530 ec59007_951_1_1532) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4702 p ec59007_951_1_896

private theorem ec59007_951_1_4704 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) ec59007_951_1_2561 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2600 ec59007_951_1_2561) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3144 p ec59007_951_1_2600 ec59007_951_1_2561 Bool.true Bool.false (ec59007_951_1_4696 p)

private theorem ec59007_951_1_4705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_904 p) (ec59007_951_1_842 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_2069 ec59007_951_1_2183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3158 p (ec59007_951_1_904 p) (ec59007_951_1_842 p) ec59007_951_1_2069 ec59007_951_1_2183 (ec59007_951_1_3152 p ec59007_951_1_1444 (ec59007_951_1_904 p) (ec59007_951_1_3115 p) (ec59007_951_1_3153 p)) (ec59007_951_1_4671 p)

private theorem ec59007_951_1_4706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_2069 ec59007_951_1_2183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4705 p (ec59007_951_1_2726 p)

private theorem ec59007_951_1_4707 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.mul (Nat.succ (nat_lit 3865470173183999998)) ec59007_951_1_2145) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3124 p ec59007_951_1_2145 Bool.true (nat_lit 3865470173183999998) (ec59007_951_1_4699 p)

private theorem ec59007_951_1_4709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (Nat.add (Nat.add ec59007_951_1_3171 ec59007_951_1_3179) (Nat.mul (Nat.succ n) (Nat.add (ec59007_951_1_1507 ec59007_951_1_870) (Nat.add ec59007_951_1_2067 ec59007_951_1_1632))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (Nat.add ec59007_951_1_3171 ec59007_951_1_3179) Bool.true → @LT.lt Real Real.instLT (ec59007_951_1_1300 p) (ec59007_951_1_2346 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4500 p (ec59007_951_1_4184 p)

private theorem ec59007_951_1_4710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (Nat.add (Nat.add ec59007_951_1_3171 ec59007_951_1_3179) (Nat.mul (Nat.succ (nat_lit 19660799)) (Nat.add (ec59007_951_1_1507 ec59007_951_1_870) (Nat.add ec59007_951_1_2067 ec59007_951_1_1632))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (Nat.add ec59007_951_1_3171 ec59007_951_1_3179) Bool.true → @LT.lt Real Real.instLT (ec59007_951_1_1300 p) (ec59007_951_1_2346 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4709 p (nat_lit 19660799)

private theorem ec59007_951_1_4711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284270647092476177356855956533213921280) ec59007_951_1_1476 (ec59007_951_1_3133 p)) (Nat.add ec59007_951_1_3171 ec59007_951_1_3179) Bool.true → @LT.lt Real Real.instLT (ec59007_951_1_1300 p) (ec59007_951_1_2346 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4710 p ((by decide +kernel))

private theorem ec59007_951_1_4712 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 204799)) ec59007_951_1_2094) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_2094 Bool.false (nat_lit 204799) (ec59007_951_1_4703 p)

private theorem ec59007_951_1_4715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_951_1_2604) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3159 p ec59007_951_1_2604 Bool.false (nat_lit 19660799) (ec59007_951_1_4706 p)

private theorem ec59007_951_1_4716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) ec59007_951_1_2568 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_2160 ec59007_951_1_2568) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3132 p ec59007_951_1_2160 ec59007_951_1_2568 Bool.true Bool.false (ec59007_951_1_4707 p)

private theorem ec59007_951_1_4717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_2335 p) (ec59007_951_1_2374 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1734 ec59007_951_1_2300) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4171 p (ec59007_951_1_4517 p)

private theorem ec59007_951_1_4719 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1734 ec59007_951_1_2300) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4717 p (ec59007_951_1_3046 p)

private theorem ec59007_951_1_4720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1533 ec59007_951_1_1770) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4634 p (ec59007_951_1_3645 p)

private theorem ec59007_951_1_4721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_942 p) (ec59007_951_1_400 p ec59007_951_1_97) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2111 ec59007_951_1_2001) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4679 p (ec59007_951_1_3300 p)

private theorem ec59007_951_1_4724 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2111 ec59007_951_1_2001) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4721 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec59007_951_1_918 p) (ec59007_951_1_194 p) Bool.false (nat_lit 2) (nat_lit 1) (ec59007_951_1_889 p) ((by decide +kernel))).1 (ec59007_951_1_2628 p))

private theorem ec59007_951_1_4725 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_951_1_2575) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_2575 Bool.false (nat_lit 3276799) (ec59007_951_1_4719 p)

private theorem ec59007_951_1_4726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_2426 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2346 p) ec59007_951_1_947) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_2036 ec59007_951_1_2230) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3443 p (ec59007_951_1_4660 p)

private theorem ec59007_951_1_4727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 9830399)) ec59007_951_1_2210) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_2210 Bool.true (nat_lit 9830399) (ec59007_951_1_4720 p)

private theorem ec59007_951_1_4729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec59007_951_1_2556) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_2556 Bool.false (nat_lit 1638399) (ec59007_951_1_4724 p)

private theorem ec59007_951_1_4730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_951_1_1016 p) (ec59007_951_1_1089 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_2028 ec59007_951_1_2260) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3665 p (ec59007_951_1_4637 p)

private theorem ec59007_951_1_4731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_2028 ec59007_951_1_2260) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4730 p (ec59007_951_1_1197 p)

private theorem ec59007_951_1_4732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) ec59007_951_1_2616 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2587 ec59007_951_1_2616) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3144 p ec59007_951_1_2587 ec59007_951_1_2616 Bool.false Bool.false (ec59007_951_1_4725 p)

private theorem ec59007_951_1_4734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) ec59007_951_1_2456 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2219 ec59007_951_1_2456) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3144 p ec59007_951_1_2219 ec59007_951_1_2456 Bool.true Bool.true (ec59007_951_1_4727 p)

private theorem ec59007_951_1_4735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_2531 p) (ec59007_951_1_2551 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_1951 ec59007_951_1_2284) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3896 p (ec59007_951_1_4604 p)

private theorem ec59007_951_1_4736 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.mul (Nat.succ (nat_lit 5878579199)) ec59007_951_1_2624) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3159 p ec59007_951_1_2624 Bool.true (nat_lit 5878579199) (ec59007_951_1_4731 p)

private theorem ec59007_951_1_4741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1578 p) (ec59007_951_1_1503 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1698 ec59007_951_1_2157) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4080 p (ec59007_951_1_4570 p)

private theorem ec59007_951_1_4746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_2522 p) (ec59007_951_1_2506 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1973 ec59007_951_1_2100) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3524 p (ec59007_951_1_4680 p)

private theorem ec59007_951_1_4747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1973 ec59007_951_1_2100) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4746 p (ec59007_951_1_2507 p)

private theorem ec59007_951_1_4748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_1698 ec59007_951_1_2157) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4741 p (ec59007_951_1_3188 p)

private theorem ec59007_951_1_4749 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 204799)) ec59007_951_1_2547) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_2547 Bool.false (nat_lit 204799) (ec59007_951_1_4747 p)

private theorem ec59007_951_1_4750 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_951_1_2503) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3093 p ec59007_951_1_2503 Bool.false (nat_lit 19660799) (ec59007_951_1_4748 p)

private theorem ec59007_951_1_4751 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_951_1_1017 p) (ec59007_951_1_1098 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_1992 ec59007_951_1_2247) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3814 p (ec59007_951_1_4647 p)

private theorem ec59007_951_1_4752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_1992 ec59007_951_1_2247) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4751 p (ec59007_951_1_1198 p)

private theorem ec59007_951_1_4754 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) ec59007_951_1_2103 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2552 ec59007_951_1_2103) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3144 p ec59007_951_1_2552 ec59007_951_1_2103 Bool.false Bool.false (ec59007_951_1_4749 p)

private theorem ec59007_951_1_4756 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) ec59007_951_1_2626 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_2603 ec59007_951_1_2626) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3163 p ec59007_951_1_2603 ec59007_951_1_2626 Bool.true Bool.true (ec59007_951_1_4752 p)

private theorem ec59007_951_1_4765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2280 ec59007_951_1_2400) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4566 p (ec59007_951_1_4341 p)

private theorem ec59007_951_1_4767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2159 ec59007_951_1_2399) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4592 p (ec59007_951_1_4270 p)

private theorem ec59007_951_1_4768 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_2417 p) (ec59007_951_1_2385 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1625 ec59007_951_1_2246) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4304 p (ec59007_951_1_4586 p)

private theorem ec59007_951_1_4770 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1625 ec59007_951_1_2246) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4768 p (ec59007_951_1_2377 p)

private theorem ec59007_951_1_4771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec59007_951_1_2524) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_2524 Bool.false (nat_lit 1638399) (ec59007_951_1_4770 p)

private theorem ec59007_951_1_4774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_2460 ec59007_951_1_2379) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4464 p (ec59007_951_1_4548 p)

private theorem ec59007_951_1_4777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) ec59007_951_1_2840 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_2732 ec59007_951_1_2840) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3163 p ec59007_951_1_2732 ec59007_951_1_2840 Bool.false Bool.true (ec59007_951_1_4774 p)

private theorem ec59007_951_1_4784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2174 ec59007_951_1_2429) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4657 p (ec59007_951_1_4295 p)

private theorem ec59007_951_1_4786 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) ec59007_951_1_2827 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2686 ec59007_951_1_2827) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3144 p ec59007_951_1_2686 ec59007_951_1_2827 Bool.false Bool.true (ec59007_951_1_4784 p)

private theorem ec59007_951_1_4787 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2638 ec59007_951_1_2661) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4581 p (ec59007_951_1_4501 p)

private theorem ec59007_951_1_4790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2359 ec59007_951_1_2593) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4450 p (ec59007_951_1_4653 p)

private theorem ec59007_951_1_4797 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1577 ec59007_951_1_2140) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4440 p (ec59007_951_1_4701 p)

private theorem ec59007_951_1_4802 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_2288 ec59007_951_1_2555) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4504 p (ec59007_951_1_4698 p)

private theorem ec59007_951_1_4822 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2613 ec59007_951_1_2226) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4600 p (ec59007_951_1_4658 p)

private theorem ec59007_951_1_4823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_2153 ec59007_951_1_2101) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4632 p (ec59007_951_1_4636 p)

private theorem ec59007_951_1_4829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2304 ec59007_951_1_2682) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4477 p (ec59007_951_1_4767 p)

private theorem ec59007_951_1_4831 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) ec59007_951_1_2919 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2825 ec59007_951_1_2919) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3092 p ec59007_951_1_2825 ec59007_951_1_2919 Bool.false Bool.true (ec59007_951_1_4829 p)

private theorem ec59007_951_1_4835 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1876 ec59007_951_1_2472) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4116 p (ec59007_951_1_4797 p)

private theorem ec59007_951_1_4838 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) ec59007_951_1_2815 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2654 ec59007_951_1_2815) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3144 p ec59007_951_1_2654 ec59007_951_1_2815 Bool.true Bool.false (ec59007_951_1_4835 p)

private theorem ec59007_951_1_4841 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_2229 ec59007_951_1_2191) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4693 p (ec59007_951_1_4692 p)

private theorem ec59007_951_1_4842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2587 ec59007_951_1_2616) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4732 p (ec59007_951_1_4659 p)

private theorem ec59007_951_1_4843 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2380 ec59007_951_1_2857) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4496 p (ec59007_951_1_4787 p)

private theorem ec59007_951_1_4844 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) ec59007_951_1_2920 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2905 ec59007_951_1_2920) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3144 p ec59007_951_1_2905 ec59007_951_1_2920 Bool.false Bool.true (ec59007_951_1_4843 p)

private theorem ec59007_951_1_4845 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2597 ec59007_951_1_2515) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4652 p (ec59007_951_1_4750 p)

private theorem ec59007_951_1_4847 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) ec59007_951_1_2766 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2812 ec59007_951_1_2766) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3092 p ec59007_951_1_2812 ec59007_951_1_2766 Bool.false Bool.true (ec59007_951_1_4845 p)

private theorem ec59007_951_1_4848 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2600 ec59007_951_1_2561) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4704 p (ec59007_951_1_4729 p)

private theorem ec59007_951_1_4849 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_2370 ec59007_951_1_2759) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4326 p (ec59007_951_1_4802 p)

private theorem ec59007_951_1_4850 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2552 ec59007_951_1_2103) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4754 p (ec59007_951_1_4712 p)

private theorem ec59007_951_1_4852 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2141 ec59007_951_1_2711) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4678 p (ec59007_951_1_4765 p)

private theorem ec59007_951_1_4855 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_2354 ec59007_951_1_2620) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4342 p (ec59007_951_1_4823 p)

private theorem ec59007_951_1_4856 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2163 ec59007_951_1_2535) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4689 p (ec59007_951_1_4771 p)

private theorem ec59007_951_1_4857 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) ec59007_951_1_2859 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_2794 ec59007_951_1_2859) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3132 p ec59007_951_1_2794 ec59007_951_1_2859 Bool.false Bool.true (ec59007_951_1_4855 p)

private theorem ec59007_951_1_4858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_2603 ec59007_951_1_2626) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4756 p (ec59007_951_1_4736 p)

private theorem ec59007_951_1_4859 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) ec59007_951_1_2833 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2719 ec59007_951_1_2833) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3144 p ec59007_951_1_2719 ec59007_951_1_2833 Bool.false Bool.false (ec59007_951_1_4856 p)

private theorem ec59007_951_1_4860 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2744 ec59007_951_1_2786) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4599 p (ec59007_951_1_4790 p)

private theorem ec59007_951_1_4861 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2537 ec59007_951_1_2718) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3548 p (ec59007_951_1_4850 p)

private theorem ec59007_951_1_4862 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) ec59007_951_1_2948 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2863 ec59007_951_1_2948) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3144 p ec59007_951_1_2863 ec59007_951_1_2948 Bool.false Bool.false (ec59007_951_1_4861 p)

private theorem ec59007_951_1_4871 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_2446 ec59007_951_1_2656) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4463 p (ec59007_951_1_4841 p)

private theorem ec59007_951_1_4872 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) ec59007_951_1_2953 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_2816 ec59007_951_1_2953) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3163 p ec59007_951_1_2816 ec59007_951_1_2953 Bool.false Bool.true (ec59007_951_1_4871 p)

private theorem ec59007_951_1_4884 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2686 ec59007_951_1_2827) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4786 p (ec59007_951_1_4848 p)

private theorem ec59007_951_1_4885 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_2732 ec59007_951_1_2840) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4777 p (ec59007_951_1_4858 p)

private theorem ec59007_951_1_4890 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2812 ec59007_951_1_2766) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4847 p (ec59007_951_1_4822 p)

private theorem ec59007_951_1_4896 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2654 ec59007_951_1_2815) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4838 p (ec59007_951_1_4852 p)

private theorem ec59007_951_1_4897 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_2825 ec59007_951_1_2919) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4831 p (ec59007_951_1_4860 p)

private theorem ec59007_951_1_4899 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) ec59007_951_1_3042 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2913 ec59007_951_1_3042) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3144 p ec59007_951_1_2913 ec59007_951_1_3042 Bool.true Bool.false (ec59007_951_1_4896 p)

private theorem ec59007_951_1_4900 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) ec59007_951_1_3056 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3085 p) (Nat.add ec59007_951_1_3028 ec59007_951_1_3056) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3092 p ec59007_951_1_3028 ec59007_951_1_3056 Bool.true Bool.true (ec59007_951_1_4897 p)

private theorem ec59007_951_1_4901 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2719 ec59007_951_1_2833) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4859 p (ec59007_951_1_4842 p)

private theorem ec59007_951_1_4902 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_2794 ec59007_951_1_2859) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4857 p (ec59007_951_1_4849 p)

private theorem ec59007_951_1_4903 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) ec59007_951_1_3050 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3120 p) (Nat.add ec59007_951_1_2966 ec59007_951_1_3050) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3132 p ec59007_951_1_2966 ec59007_951_1_3050 Bool.true Bool.true (ec59007_951_1_4902 p)

private theorem ec59007_951_1_4906 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2905 ec59007_951_1_2920) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4844 p (ec59007_951_1_4884 p)

private theorem ec59007_951_1_4907 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) ec59007_951_1_3036 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_3052 ec59007_951_1_3036) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3144 p ec59007_951_1_3052 ec59007_951_1_3036 Bool.true Bool.true (ec59007_951_1_4906 p)

private theorem ec59007_951_1_4908 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_2816 ec59007_951_1_2953) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4872 p (ec59007_951_1_4885 p)

private theorem ec59007_951_1_4909 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) ec59007_951_1_3069 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3156 p) (Nat.add ec59007_951_1_3038 ec59007_951_1_3069) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3163 p ec59007_951_1_3038 ec59007_951_1_3069 Bool.true Bool.true (ec59007_951_1_4908 p)

private theorem ec59007_951_1_4912 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2863 ec59007_951_1_2948) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4862 p (ec59007_951_1_4901 p)

private theorem ec59007_951_1_4930 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2913 ec59007_951_1_3042) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4899 p (ec59007_951_1_4912 p)

private theorem ec59007_951_1_4931 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) ec59007_951_1_3178 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_3117 ec59007_951_1_3178) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3144 p ec59007_951_1_3117 ec59007_951_1_3178 Bool.true Bool.true (ec59007_951_1_4930 p)

private theorem ec59007_951_1_4933 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_951_1_2584 p) (ec59007_951_1_874 p)) → @LT.lt Real Real.instLT (ec59007_951_1_874 p) (ec59007_951_1_2584 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_951_1_2584 p) (ec59007_951_1_874 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec59007_951_1_2584 p) (ec59007_951_1_874 p) h

private theorem ec59007_951_1_4934 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_951_1_2584 p) (ec59007_951_1_874 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_2586 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_951_1_2584 p) (ec59007_951_1_874 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_874 p) (ec59007_951_1_2586 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_951_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1 (ec59007_951_1_4933 p h)

private theorem ec59007_951_1_4935 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_951_1_2584 p) (ec59007_951_1_874 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_2522 p) (ec59007_951_1_902 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_2522 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_902 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_951_1_2584 p) (ec59007_951_1_874 p))) ↦ (ec59007_951_1_2578 p).2.2.2.2.1 (ec59007_951_1_4934 p h)

private theorem ec59007_951_1_4936 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_951_1_2584 p) (ec59007_951_1_874 p)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_874 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_2586 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_951_1_2584 p) (ec59007_951_1_874 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec59007_951_1_874 p) (ec59007_951_1_2586 p) (ec59007_951_1_4933 p h) ((ec59007_951_1_650 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_958 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_951_1_961 p) (ec59007_951_1_86 p)))

private theorem ec59007_951_1_4937 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_951_1_2584 p) (ec59007_951_1_874 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_2522 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_951_1_2584 p) (ec59007_951_1_874 p))) ↦ ec59007_951_1_2527 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (ec59007_951_1_2526 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec59007_951_1_2586 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard_q842 (ec59007_951_1_2526 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_902 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_951_1_2586 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec59007_951_1_2578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_902 p) ((ec59007_951_1_890 p).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_169 p) (ec59007_951_1_872 p) ((ec59007_951_1_126 p).2.1 (ec59007_951_1_3068 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_951_1_872 p) (ec59007_951_1_169 p) (ec59007_951_1_1313 p)))))) (ec59007_951_1_4934 p h))

private theorem ec59007_951_1_4939 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_951_1_2584 p) (ec59007_951_1_874 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_951_1_2584 p) (ec59007_951_1_874 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) (Nat.add ec59007_951_1_3117 ec59007_951_1_3178) (ec59007_951_1_4931 p (ec59007_951_1_4907 p (ec59007_951_1_3144 p ec59007_951_1_2874 ec59007_951_1_2902 Bool.true Bool.true (ec59007_951_1_4529 p (ec59007_951_1_4734 p (ec59007_951_1_3142 p ec59007_951_1_2442 Bool.true (nat_lit 204799) (ec59007_951_1_4259 p (ec59007_951_1_2527 p (ec59007_951_1_1751 p) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (ec59007_951_1_2526 p (ec59007_951_1_1751 p)) (ec59007_951_1_2531 p) (ec59007_951_1_1985 p) (ec59007_951_1_143 (nat_lit 6) (ec59007_951_1_2522 p) (ec59007_951_1_1726 p) (ec59007_951_1_4937 p h)) (ec59007_951_1_4546 p (ec59007_951_1_4911_q842 p (ec59007_951_1_4900 p (ec59007_951_1_3092 p ec59007_951_1_2904 ec59007_951_1_2950 Bool.true Bool.true (ec59007_951_1_4627 p (ec59007_951_1_3092 p ec59007_951_1_2662 ec59007_951_1_2440 Bool.false Bool.true (ec59007_951_1_3093 p ec59007_951_1_2659 Bool.false (nat_lit 19660799) (ec59007_951_1_4474 p (ec59007_951_1_4935 p h))) (ec59007_951_1_3093 p ec59007_951_1_2419 Bool.true (nat_lit 19660799) (ec59007_951_1_4260 p (ec59007_951_1_4936 p h))))) (ec59007_951_1_4890 p))))))))))) (ec59007_951_1_3144 p ec59007_951_1_2720 ec59007_951_1_2733 Bool.true Bool.true (ec59007_951_1_3144 p ec59007_951_1_2328 ec59007_951_1_2436 Bool.true Bool.true (ec59007_951_1_3142 p ec59007_951_1_2318 Bool.true (nat_lit 1638399) (ec59007_951_1_4521 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_951_1_2335 p) (ec59007_951_1_917 p) (ec59007_951_1_3891 p (ec59007_951_1_4711 p (ec59007_951_1_4929_q842 p (ec59007_951_1_4909 p (ec59007_951_1_3163 p ec59007_951_1_2907 ec59007_951_1_2959 Bool.true Bool.true (ec59007_951_1_3163 p ec59007_951_1_2669 ec59007_951_1_2802 Bool.false Bool.true (ec59007_951_1_3159 p ec59007_951_1_2666 Bool.false (nat_lit 19660799) (ec59007_951_1_4582 p (ec59007_951_1_4935 p h))) (ec59007_951_1_3163 p ec59007_951_1_2447 ec59007_951_1_2612 Bool.true Bool.false (ec59007_951_1_3159 p ec59007_951_1_2438 Bool.true (nat_lit 19660799) (ec59007_951_1_4478 p (ec59007_951_1_4936 p h))) (ec59007_951_1_4715 p))) (ec59007_951_1_4866_q842 p (ec59007_951_1_3163 p ec59007_951_1_2625 ec59007_951_1_2623 Bool.false Bool.false (ec59007_951_1_3159 p ec59007_951_1_2619 Bool.false (nat_lit 19660799) (ec59007_951_1_4735 p (ec59007_951_1_4938_q842 p h))) (ec59007_951_1_3159 p ec59007_951_1_2610 Bool.false (nat_lit 19660799) (ec59007_951_1_4726 p (ec59007_951_1_4102_q842 p (ec59007_951_1_4615 p (ec59007_951_1_4922_q842 p (ec59007_951_1_4903 p (ec59007_951_1_3132 p ec59007_951_1_2891 ec59007_951_1_2949 Bool.true Bool.true (ec59007_951_1_4670 p (ec59007_951_1_3132 p ec59007_951_1_2635 ec59007_951_1_2347 Bool.false Bool.true (ec59007_951_1_3124 p ec59007_951_1_2629 Bool.false (nat_lit 19660799) (ec59007_951_1_4519 p (ec59007_951_1_4935 p h))) (ec59007_951_1_3124 p ec59007_951_1_2325 Bool.true (nat_lit 19660799) (ec59007_951_1_4383 p (ec59007_951_1_4936 p h))))) (ec59007_951_1_4870_q842 p (ec59007_951_1_4716 p (ec59007_951_1_3124 p ec59007_951_1_2564 Bool.false (nat_lit 19660799) (ec59007_951_1_4651 p (ec59007_951_1_4938_q842 p h)))))))))))))))))))))) (ec59007_951_1_4892_q842 p)) (ec59007_951_1_4932_q842 p))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma threshold : Cost.threshold p.σ ≤ p.X ^ 300 := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec59007_951_1_2584 p) (ec59007_951_1_874 p)) (ec59007_951_1_4939 p))

private theorem ec59007_1512_1_558_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_40 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_472 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1512_1_40 p) (ec59007_1512_1_472 p) (OAI.NumberTheory.ABC.Effective.Price.threshold p)

open OAI.NumberTheory.Transcendence.Tensor

end OAI.NumberTheory.ABC.Effective.Price
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_558_q842_oai := @OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_558_q842_oai
