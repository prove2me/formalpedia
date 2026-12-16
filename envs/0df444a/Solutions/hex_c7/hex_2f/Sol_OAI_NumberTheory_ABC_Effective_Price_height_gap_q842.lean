-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Price.height_gap_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:31:32.529902+00:00
-- url     : https://prove2.me/submissions/a80f5927-9bb0-419d-aca8-64ab835b27bd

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
import Definitions.hex_c9.hex_5f.Def_OAIQ842AE003
import Definitions.hex_71.hex_1e.Def_OAIQ842AE010
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_61.hex_33.Thm_OAI_NumberTheory_ABC_Scale_mstar_le_q842
import Theorems.hex_93.hex_6d.Thm_OAI_NumberTheory_ABC_Scale_mstar_pos_q842
import Theorems.hex_32.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natEq_q842
import Theorems.hex_ce.hex_bc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt_q842
import Theorems.hex_e8.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_q842
import Theorems.hex_71.hex_8a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist_q842
import Theorems.hex_d2.hex_ed.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join_q842
import Theorems.hex_30.hex_b3.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left_q842
import Theorems.hex_57.hex_3a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge_q842
import Theorems.hex_04.hex_04.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right_q842
import Theorems.hex_2c.hex_36.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_scale_q842
import Theorems.hex_0d.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_single_q842
import Theorems.hex_d3.hex_fa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeL_q842
import Theorems.hex_5a.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeR_q842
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
import Theorems.hex_a6.hex_20.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revEq_q842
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

private theorem ec59007_541_1_10 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

private theorem ec59007_541_1_17 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec59007_541_1_24 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_541_1_17 p).1

private theorem ec59007_541_1_41 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec59007_541_1_51 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_541_1_17 p).2.2.2.2.2

private theorem ec59007_541_1_54 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_541_1_51 p).1

private theorem ec59007_541_1_70 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_47 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_47 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_47 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_47 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_47 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_47 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_47 p) → @LE.le Real Real.instLE (ec59007_541_1_47 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_47 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_541_1_47 p)

private theorem ec59007_541_1_101 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) ec59007_541_1_34)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) ec59007_541_1_34) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow_q842 (OAI.NumberTheory.ABC.Effective.Params.k p) ec59007_541_1_34

private theorem ec59007_541_1_107 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_541_1_76) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_541_1_76 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_76 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec59007_541_1_76

private theorem ec59007_541_1_119 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_541_1_76) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec59007_541_1_76

private theorem ec59007_541_1_121 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_541_1_76) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_541_1_76 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_76 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec59007_541_1_76

private theorem ec59007_541_1_128 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_541_1_76), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 s ec59007_541_1_76 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec59007_541_1_76

private theorem ec59007_541_1_132 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_541_1_76) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_541_1_76 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_541_1_76 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec59007_541_1_76 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_541_1_76 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec59007_541_1_76

private theorem ec59007_541_1_200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_4 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_4 p) ec59007_541_1_49)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_4 p) ec59007_541_1_49)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_541_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_4 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_4 p) → @LE.le Real Real.instLE (ec59007_541_1_4 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_4 p) ec59007_541_1_49) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_541_1_4 p) ec59007_541_1_49 ((by decide +kernel))).2

private theorem ec59007_541_1_213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_47 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_47 p) ec59007_541_1_36)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_47 p) ec59007_541_1_36)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_541_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_47 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_47 p) → @LE.le Real Real.instLE (ec59007_541_1_47 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_47 p) ec59007_541_1_36) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_541_1_70 p ec59007_541_1_36 ((by decide +kernel))).2

private theorem ec59007_541_1_214 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_46 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_46 p) ec59007_541_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_46 p) ec59007_541_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_541_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_46 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_46 p) → @LE.le Real Real.instLE (ec59007_541_1_46 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_46 p) ec59007_541_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_541_1_46 p) ec59007_541_1_30 ((by decide +kernel))).2

private theorem ec59007_541_1_215 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_47 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_47 p) ec59007_541_1_34)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_47 p) ec59007_541_1_34)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_541_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_47 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_47 p) → @LE.le Real Real.instLE (ec59007_541_1_47 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_47 p) ec59007_541_1_34) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_541_1_70 p ec59007_541_1_34 ((by decide +kernel))).2

private theorem ec59007_541_1_217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_47 p) ec59007_541_1_36)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_541_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_47 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_541_1_213 p).2.1

private theorem ec59007_541_1_218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_46 p) ec59007_541_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_541_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_46 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_541_1_214 p).2.1

private theorem ec59007_541_1_247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_241 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec59007_541_1_241 p)

private theorem ec59007_541_1_255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_541_1_250 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_541_1_250 p))) (ec59007_541_1_250 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_541_1_250 p)

private theorem ec59007_541_1_263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_541_1_248 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_541_1_248 p))) (ec59007_541_1_248 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_541_1_248 p)

private theorem ec59007_541_1_264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_541_1_248 p))) (ec59007_541_1_248 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_541_1_263 p).2

private theorem ec59007_541_1_265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_541_1_248 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_541_1_263 p).1

private theorem ec59007_541_1_266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_541_1_250 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_541_1_255 p).1

private theorem ec59007_541_1_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_241 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_64 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_241 p) → @LT.lt Real Real.instLT (ec59007_541_1_64 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_541_1_241 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_64 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_541_1_241 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_541_1_64 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_241 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_64 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_241 p) → @LE.le Real Real.instLE (ec59007_541_1_64 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_541_1_241 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_64 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_541_1_241 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_541_1_64 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_241 p) → @LE.le Real Real.instLE (ec59007_541_1_241 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_64 p) → @LE.le Real Real.instLE (ec59007_541_1_64 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_241 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_64 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_241 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_64 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_541_1_241 p) (ec59007_541_1_64 p)

private theorem ec59007_541_1_299 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec59007_541_1_231 ec59007_541_1_32) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec59007_541_1_32) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec59007_541_1_32) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec59007_541_1_231 ec59007_541_1_32 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec59007_541_1_300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (ec59007_541_1_15 p)) (@Nat.cast Real Real.instNatCast (ec59007_541_1_237 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natEq_q842 (ec59007_541_1_15 p) (ec59007_541_1_237 p) (ec59007_541_1_51 p).2.1

private theorem ec59007_541_1_322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_314 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_314 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec59007_541_1_314 p)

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

private theorem ec59007_541_1_390 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_541_1_45 ec59007_541_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec59007_541_1_45 ec59007_541_1_354) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_45 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec59007_541_1_45 ec59007_541_1_354

private theorem ec59007_541_1_392 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_541_1_45 ec59007_541_1_354 ec59007_541_1_45 ec59007_541_1_354 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec59007_541_1_45 ec59007_541_1_354

private theorem ec59007_541_1_393 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_541_1_45 ec59007_541_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec59007_541_1_45 ec59007_541_1_354) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_45 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec59007_541_1_45 ec59007_541_1_354

private theorem ec59007_541_1_397 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_391 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_541_1_391

private theorem ec59007_541_1_398 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_541_1_391

private theorem ec59007_541_1_430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_541_1_262 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_541_1_266 p) (ec59007_541_1_24 p)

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

private theorem ec59007_541_1_445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_253 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_47 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_541_1_253 p) (ec59007_541_1_47 p) (ec59007_541_1_10 p) (ec59007_541_1_265 p)

private theorem ec59007_541_1_446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_541_1_47 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_541_1_253 p) (ec59007_541_1_47 p) (ec59007_541_1_265 p) (ec59007_541_1_10 p)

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

private theorem ec59007_541_1_469 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_541_1_48 ec59007_541_1_420 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_541_1_48 ec59007_541_1_420) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec59007_541_1_48 ec59007_541_1_420

private theorem ec59007_541_1_470 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_541_1_48 ec59007_541_1_420 ec59007_541_1_48 ec59007_541_1_420 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec59007_541_1_48 ec59007_541_1_420

private theorem ec59007_541_1_471 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_541_1_48 ec59007_541_1_420 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_541_1_48 ec59007_541_1_420) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec59007_541_1_48 ec59007_541_1_420

private theorem ec59007_541_1_474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_541_1_473 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_541_1_473 p))) (ec59007_541_1_473 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_541_1_473 p)

private theorem ec59007_541_1_479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_81 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p)

private theorem ec59007_541_1_480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p) ec59007_541_1_81 (ec59007_541_1_429 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p)

private theorem ec59007_541_1_481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p)

private theorem ec59007_541_1_483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_81 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p)

private theorem ec59007_541_1_484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_482 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_482 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_541_1_482 p)

private theorem ec59007_541_1_485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_482 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_482 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_541_1_482 p)

private theorem ec59007_541_1_486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_482 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_482 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_541_1_482 p)

private theorem ec59007_541_1_493 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_541_1_52) ec59007_541_1_158 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_541_1_52)) (Nat.mul n ec59007_541_1_158) :=
  ec59007_541_1_443 ec59007_541_1_52 ec59007_541_1_158

private theorem ec59007_541_1_495 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 ec59007_541_1_487 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_541_1_76 ec59007_541_1_487) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_76 d) :=
  ec59007_541_1_121 ec59007_541_1_487

private theorem ec59007_541_1_496 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 ec59007_541_1_487 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_541_1_76 ec59007_541_1_487) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_76 d) :=
  ec59007_541_1_107 ec59007_541_1_487

private theorem ec59007_541_1_497 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 ec59007_541_1_487 ec59007_541_1_76 ec59007_541_1_487 :=
  ec59007_541_1_128 ec59007_541_1_487

private theorem ec59007_541_1_499 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 ec59007_541_1_487 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 ec59007_541_1_487 d t :=
  ec59007_541_1_119 ec59007_541_1_487

private theorem ec59007_541_1_500 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_498 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_498 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_541_1_498

private theorem ec59007_541_1_501 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_498 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_498 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_541_1_498

private theorem ec59007_541_1_503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 (ec59007_541_1_488 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_541_1_76 (ec59007_541_1_488 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_76 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_121 (ec59007_541_1_488 p)

private theorem ec59007_541_1_505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 (ec59007_541_1_488 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_541_1_76 (ec59007_541_1_488 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_76 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_107 (ec59007_541_1_488 p)

private theorem ec59007_541_1_506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 (ec59007_541_1_488 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 (ec59007_541_1_488 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_119 (ec59007_541_1_488 p)

private theorem ec59007_541_1_508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 (ec59007_541_1_488 p) ec59007_541_1_76 (ec59007_541_1_488 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_128 (ec59007_541_1_488 p)

private theorem ec59007_541_1_509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_507 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_507 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_541_1_507 p)

private theorem ec59007_541_1_510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_507 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_507 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_541_1_507 p)

private theorem ec59007_541_1_539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_112 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p)

private theorem ec59007_541_1_541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_112 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p)

private theorem ec59007_541_1_542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p) ec59007_541_1_112 (ec59007_541_1_515 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p)

private theorem ec59007_541_1_543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p)

private theorem ec59007_541_1_544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_538 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_538 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_541_1_538 p)

private theorem ec59007_541_1_545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_541_1_538 p)

private theorem ec59007_541_1_546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_538 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_538 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_541_1_538 p)

private theorem ec59007_541_1_547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_538 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_538 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_541_1_538 p)

private theorem ec59007_541_1_550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_541_1_538 p)

private theorem ec59007_541_1_565 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 ec59007_541_1_37 ec59007_541_1_240 :=
  ec59007_541_1_369 ec59007_541_1_37 ec59007_541_1_26 ec59007_541_1_240 ec59007_541_1_375

private theorem ec59007_541_1_577 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_541_1_45 ec59007_541_1_354 ec59007_541_1_22 ec59007_541_1_148 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec59007_541_1_45 ec59007_541_1_354 ec59007_541_1_22 ec59007_541_1_245 ec59007_541_1_148 ec59007_541_1_392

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

private theorem ec59007_541_1_596 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_541_1_48 ec59007_541_1_420 ec59007_541_1_2 ec59007_541_1_153 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec59007_541_1_48 ec59007_541_1_420 ec59007_541_1_2 ec59007_541_1_348 ec59007_541_1_153 ec59007_541_1_470

private theorem ec59007_541_1_598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p) ec59007_541_1_38 (ec59007_541_1_371 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_481 p ec59007_541_1_38 (ec59007_541_1_65 p) (ec59007_541_1_371 p) (ec59007_541_1_480 p)

private theorem ec59007_541_1_609 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 ec59007_541_1_487 ec59007_541_1_50 ec59007_541_1_243 :=
  ec59007_541_1_499 ec59007_541_1_50 ec59007_541_1_361 ec59007_541_1_243 ec59007_541_1_497

private theorem ec59007_541_1_610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 (ec59007_541_1_488 p) ec59007_541_1_50 (ec59007_541_1_257 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_506 p ec59007_541_1_50 ec59007_541_1_361 (ec59007_541_1_257 p) (ec59007_541_1_508 p)

private theorem ec59007_541_1_613 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 ec59007_541_1_20 ec59007_541_1_125 :=
  ec59007_541_1_449 ec59007_541_1_20 ec59007_541_1_52 ec59007_541_1_125 ec59007_541_1_593

private theorem ec59007_541_1_614 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 ec59007_541_1_40 ec59007_541_1_242 :=
  ec59007_541_1_435 ec59007_541_1_40 ec59007_541_1_26 ec59007_541_1_242 ec59007_541_1_589

private theorem ec59007_541_1_616 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 ec59007_541_1_0 ec59007_541_1_163 :=
  ec59007_541_1_453 ec59007_541_1_0 ec59007_541_1_245 ec59007_541_1_163 ec59007_541_1_592

private theorem ec59007_541_1_620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p) ec59007_541_1_75 ec59007_541_1_421 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_543 p ec59007_541_1_75 (ec59007_541_1_269 p) ec59007_541_1_421 (ec59007_541_1_542 p)

private theorem ec59007_541_1_622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p) ec59007_541_1_8 ec59007_541_1_164 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_481 p ec59007_541_1_8 (ec59007_541_1_269 p) ec59007_541_1_164 (ec59007_541_1_598 p)

private theorem ec59007_541_1_623 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 ec59007_541_1_487 ec59007_541_1_12 ec59007_541_1_143 :=
  ec59007_541_1_499 ec59007_541_1_12 ec59007_541_1_28 ec59007_541_1_143 ec59007_541_1_609

private theorem ec59007_541_1_624 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 ec59007_541_1_7 ec59007_541_1_140 :=
  ec59007_541_1_435 ec59007_541_1_7 ec59007_541_1_28 ec59007_541_1_140 ec59007_541_1_614

private theorem ec59007_541_1_625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 (ec59007_541_1_488 p) ec59007_541_1_12 ec59007_541_1_143 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_506 p ec59007_541_1_12 (ec59007_541_1_65 p) ec59007_541_1_143 (ec59007_541_1_610 p)

private theorem ec59007_541_1_629 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_541_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_122 (nat_lit 1)) :=
  ec59007_541_1_439 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_541_1_624

private theorem ec59007_541_1_635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p) ec59007_541_1_35 ec59007_541_1_267 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_543 p ec59007_541_1_35 ec59007_541_1_245 ec59007_541_1_267 (ec59007_541_1_620 p)

private theorem ec59007_541_1_643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_297 (ec59007_541_1_640 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)

private theorem ec59007_541_1_644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1812300694339616188729943654400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1812300694339616188729943654400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_297 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)

private theorem ec59007_541_1_645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1812300694339616188729943654400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1812300694339616188729943654400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)

private theorem ec59007_541_1_647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1812300694339616188729943654400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1812300694339616188729943654400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_297 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)

private theorem ec59007_541_1_648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_541_1_646 p)

private theorem ec59007_541_1_649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_541_1_646 p)

private theorem ec59007_541_1_650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_541_1_646 p)

private theorem ec59007_541_1_651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_541_1_646 p)

private theorem ec59007_541_1_652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_541_1_646 p)

private theorem ec59007_541_1_653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_541_1_646 p)

private theorem ec59007_541_1_654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_541_1_646 p)

private theorem ec59007_541_1_655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_541_1_646 p)

private theorem ec59007_541_1_656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_541_1_646 p)

private theorem ec59007_541_1_657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p) ec59007_541_1_23 ec59007_541_1_152 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_543 p ec59007_541_1_23 ec59007_541_1_83 ec59007_541_1_152 (ec59007_541_1_635 p)

private theorem ec59007_541_1_658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) ec59007_541_1_52 ec59007_541_1_311 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_541_1_52) (Nat.mul n ec59007_541_1_311) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_650 p ec59007_541_1_52 ec59007_541_1_311

private theorem ec59007_541_1_664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p)) ec59007_541_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_112 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_539 p (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec59007_541_1_657 p)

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

private theorem ec59007_541_1_671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_541_1_669 p)

private theorem ec59007_541_1_672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_541_1_669 p)

private theorem ec59007_541_1_673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_541_1_669 p)

private theorem ec59007_541_1_674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_541_1_669 p)

private theorem ec59007_541_1_675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_541_1_669 p)

private theorem ec59007_541_1_676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_541_1_669 p)

private theorem ec59007_541_1_677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_541_1_669 p)

private theorem ec59007_541_1_678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_541_1_669 p)

private theorem ec59007_541_1_679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_541_1_669 p)

private theorem ec59007_541_1_680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) ec59007_541_1_52 ec59007_541_1_321 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_541_1_52) (Nat.mul n ec59007_541_1_321) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_674 p ec59007_541_1_52 ec59007_541_1_321

private theorem ec59007_541_1_683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_287 (ec59007_541_1_636 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_287 (ec59007_541_1_93 p) (ec59007_541_1_636 p) (ec59007_541_1_643 p)

private theorem ec59007_541_1_684 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_541_1_348 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec59007_541_1_48 ec59007_541_1_420 (Nat.add ec59007_541_1_173 ec59007_541_1_229) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_541_1_348 (nat_lit 0) (ec59007_541_1_63 ec59007_541_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_541_1_467) (ec59007_541_1_471 ec59007_541_1_2 ec59007_541_1_348 ec59007_541_1_153 ec59007_541_1_470) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_467 ec59007_541_1_173 ec59007_541_1_229 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_541_1_467 ec59007_541_1_116 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_467 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_541_1_52 (nat_lit 0) ec59007_541_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_541_1_467) (ec59007_541_1_469 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_541_1_596) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_541_1_467 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec59007_541_1_52) ec59007_541_1_348 ec59007_541_1_113 ec59007_541_1_123 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_541_1_467 ec59007_541_1_52 ec59007_541_1_72 (nat_lit 10000000000) (ec59007_541_1_471 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_541_1_596)) (ec59007_541_1_469 ec59007_541_1_2 ec59007_541_1_348 ec59007_541_1_153 ec59007_541_1_470) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec59007_541_1_348 ec59007_541_1_52 Bool.false (nat_lit 10000000000) (nat_lit 0) ec59007_541_1_299)))

private theorem ec59007_541_1_685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_541_1_46 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_541_1_348 (ec59007_541_1_46 p) ec59007_541_1_684 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec59007_541_1_686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_296 (ec59007_541_1_663 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_296 ec59007_541_1_25 (ec59007_541_1_663 p) (ec59007_541_1_670 p)

private theorem ec59007_541_1_687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_275 (ec59007_541_1_634 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_275 (ec59007_541_1_44 p) (ec59007_541_1_634 p) (ec59007_541_1_683 p)

private theorem ec59007_541_1_688 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_261 (ec59007_541_1_628 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_261 (ec59007_541_1_248 p) (ec59007_541_1_628 p) (ec59007_541_1_687 p)

private theorem ec59007_541_1_689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)) (ec59007_541_1_248 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_297 ec59007_541_1_261) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_647 p ec59007_541_1_261 (ec59007_541_1_248 p) (ec59007_541_1_628 p) (ec59007_541_1_687 p)

private theorem ec59007_541_1_690 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_283 (ec59007_541_1_661 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_283 (ec59007_541_1_29 p) (ec59007_541_1_661 p) (ec59007_541_1_686 p)

private theorem ec59007_541_1_691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_246 (ec59007_541_1_626 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_246 (ec59007_541_1_251 p) (ec59007_541_1_626 p) (ec59007_541_1_688 p)

private theorem ec59007_541_1_692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_278 (ec59007_541_1_659 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_278 (ec59007_541_1_250 p) (ec59007_541_1_659 p) (ec59007_541_1_690 p)

private theorem ec59007_541_1_693 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (ec59007_541_1_250 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307 ec59007_541_1_278) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_666 p ec59007_541_1_278 (ec59007_541_1_250 p) (ec59007_541_1_659 p) (ec59007_541_1_690 p)

private theorem ec59007_541_1_694 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_233 (ec59007_541_1_619 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_233 (ec59007_541_1_273 p) (ec59007_541_1_619 p) (ec59007_541_1_691 p)

private theorem ec59007_541_1_695 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_227 (ec59007_541_1_612 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_227 (ec59007_541_1_268 p) (ec59007_541_1_612 p) (ec59007_541_1_694 p)

private theorem ec59007_541_1_696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_258 (ec59007_541_1_642 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_258 (ec59007_541_1_276 p) (ec59007_541_1_642 p) (ec59007_541_1_692 p)

private theorem ec59007_541_1_697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_201 (ec59007_541_1_604 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_201 (ec59007_541_1_71 p) (ec59007_541_1_604 p) (ec59007_541_1_695 p)

private theorem ec59007_541_1_698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)) (ec59007_541_1_71 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_297 ec59007_541_1_201) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_647 p ec59007_541_1_201 (ec59007_541_1_71 p) (ec59007_541_1_604 p) (ec59007_541_1_695 p)

private theorem ec59007_541_1_699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_244 (ec59007_541_1_639 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_244 (ec59007_541_1_248 p) (ec59007_541_1_639 p) (ec59007_541_1_696 p)

private theorem ec59007_541_1_700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_180 (ec59007_541_1_595 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_180 (ec59007_541_1_271 p) (ec59007_541_1_595 p) (ec59007_541_1_697 p)

private theorem ec59007_541_1_701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_141 (ec59007_541_1_580 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_141 (ec59007_541_1_270 p) (ec59007_541_1_580 p) (ec59007_541_1_700 p)

private theorem ec59007_541_1_702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_238 (ec59007_541_1_633 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_238 (ec59007_541_1_273 p) (ec59007_541_1_633 p) (ec59007_541_1_699 p)

private theorem ec59007_541_1_703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_117 (ec59007_541_1_570 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_117 (ec59007_541_1_65 p) (ec59007_541_1_570 p) (ec59007_541_1_701 p)

private theorem ec59007_541_1_704 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_79 (ec59007_541_1_512 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_79 (ec59007_541_1_269 p) (ec59007_541_1_512 p) (ec59007_541_1_703 p)

private theorem ec59007_541_1_705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_226 (ec59007_541_1_627 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_226 (ec59007_541_1_473 p) (ec59007_541_1_627 p) (ec59007_541_1_702 p)

private theorem ec59007_541_1_706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_33 ec59007_541_1_359 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_33 (ec59007_541_1_336 p) ec59007_541_1_359 (ec59007_541_1_704 p)

private theorem ec59007_541_1_707 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 2457599)) ec59007_541_1_556) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_556 Bool.false (nat_lit 2457599) (ec59007_541_1_648 p (ec59007_541_1_93 p) (ec59007_541_1_271 p) ec59007_541_1_456 ec59007_541_1_388 (ec59007_541_1_644 p ec59007_541_1_287 (ec59007_541_1_93 p) (ec59007_541_1_636 p) (ec59007_541_1_643 p)) (ec59007_541_1_647 p ec59007_541_1_180 (ec59007_541_1_271 p) (ec59007_541_1_595 p) (ec59007_541_1_697 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_541_1_64 p) (ec59007_541_1_249 p) (ec59007_541_1_300 p)))

private theorem ec59007_541_1_708 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_541_1_276 p) (ec59007_541_1_29 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_433 ec59007_541_1_468) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_679 p (ec59007_541_1_276 p) (ec59007_541_1_29 p) ec59007_541_1_433 ec59007_541_1_468 (ec59007_541_1_668 p ec59007_541_1_258 (ec59007_541_1_276 p) (ec59007_541_1_642 p) (ec59007_541_1_692 p)) (ec59007_541_1_666 p ec59007_541_1_283 (ec59007_541_1_29 p) (ec59007_541_1_661 p) (ec59007_541_1_686 p))

private theorem ec59007_541_1_709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_433 ec59007_541_1_468) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_708 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_541_1_262 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_541_1_24 p) (ec59007_541_1_266 p))

private theorem ec59007_541_1_710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (ec59007_541_1_340 p) ec59007_541_1_363 → @Eq Real (ec59007_541_1_473 p) (ec59007_541_1_340 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_415 ec59007_541_1_363) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_676 p (ec59007_541_1_473 p) (ec59007_541_1_340 p) ec59007_541_1_415 ec59007_541_1_363 (ec59007_541_1_668 p ec59007_541_1_226 (ec59007_541_1_473 p) (ec59007_541_1_627 p) (ec59007_541_1_702 p))

private theorem ec59007_541_1_711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_541_1_245) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_297 ec59007_541_1_11) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_644 p ec59007_541_1_11 ec59007_541_1_245 ec59007_541_1_166 (ec59007_541_1_706 p)

private theorem ec59007_541_1_712 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_11 ec59007_541_1_166 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_11 ec59007_541_1_245 ec59007_541_1_166 (ec59007_541_1_706 p)

private theorem ec59007_541_1_713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)) ec59007_541_1_245 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_297 ec59007_541_1_11) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_647 p ec59007_541_1_11 ec59007_541_1_245 ec59007_541_1_166 (ec59007_541_1_706 p)

private theorem ec59007_541_1_714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (ec59007_541_1_478 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307 ec59007_541_1_211) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_666 p ec59007_541_1_211 (ec59007_541_1_478 p) (ec59007_541_1_617 p) (ec59007_541_1_705 p)

private theorem ec59007_541_1_715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_541_1_478 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_307 ec59007_541_1_211) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_668 p ec59007_541_1_211 (ec59007_541_1_478 p) (ec59007_541_1_617 p) (ec59007_541_1_705 p)

private theorem ec59007_541_1_716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_211 (ec59007_541_1_617 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_211 (ec59007_541_1_478 p) (ec59007_541_1_617 p) (ec59007_541_1_705 p)

private theorem ec59007_541_1_717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) ec59007_541_1_256 ec59007_541_1_339 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_336 p) ec59007_541_1_256) (Nat.add ec59007_541_1_345 ec59007_541_1_339) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_656 p (ec59007_541_1_336 p) ec59007_541_1_256 ec59007_541_1_345 ec59007_541_1_339 (ec59007_541_1_647 p ec59007_541_1_33 (ec59007_541_1_336 p) ec59007_541_1_359 (ec59007_541_1_704 p))

private theorem ec59007_541_1_718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_248 p) ec59007_541_1_97) ec59007_541_1_518 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_541_1_269 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_248 p) ec59007_541_1_97) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_368 ec59007_541_1_518) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_655 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_541_1_269 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_248 p) ec59007_541_1_97) ec59007_541_1_368 ec59007_541_1_518 (ec59007_541_1_649 p (ec59007_541_1_269 p) ec59007_541_1_356 (nat_lit 65536) (ec59007_541_1_644 p ec59007_541_1_79 (ec59007_541_1_269 p) (ec59007_541_1_512 p) (ec59007_541_1_703 p)))

private theorem ec59007_541_1_719 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_251 p) (ec59007_541_1_93 p)) ec59007_541_1_564 → @Eq Real (ec59007_541_1_336 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_251 p) (ec59007_541_1_93 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_338 ec59007_541_1_564) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_648 p (ec59007_541_1_336 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_251 p) (ec59007_541_1_93 p)) ec59007_541_1_338 ec59007_541_1_564 (ec59007_541_1_644 p ec59007_541_1_33 (ec59007_541_1_336 p) ec59007_541_1_359 (ec59007_541_1_704 p))

private theorem ec59007_541_1_720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_561 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_559 ec59007_541_1_561) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_559 ec59007_541_1_561 Bool.false Bool.false (ec59007_541_1_707 p)

private theorem ec59007_541_1_721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)) ec59007_541_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_297 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_647 p (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1812300694339616188729943654400)) (ec59007_541_1_712 p)

private theorem ec59007_541_1_722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_541_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_297 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_644 p (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1812300694339616188729943654400)) (ec59007_541_1_712 p)

private theorem ec59007_541_1_723 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec59007_541_1_245) (Nat.mul (nat_lit 8) ec59007_541_1_325) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_650 p ec59007_541_1_245 ec59007_541_1_325 (nat_lit 8) (ec59007_541_1_713 p)

private theorem ec59007_541_1_724 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_541_1_245)) (Nat.mul (nat_lit 100) ec59007_541_1_326) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_649 p ec59007_541_1_245 ec59007_541_1_326 (nat_lit 100) (ec59007_541_1_711 p)

private theorem ec59007_541_1_725 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 1599)) ec59007_541_1_573) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_573 Bool.false (nat_lit 1599) (ec59007_541_1_709 p)

private theorem ec59007_541_1_726 :
    @LT.lt Real Real.instLT ec59007_541_1_95 ec59007_541_1_58 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 (Nat.add ec59007_541_1_349 ec59007_541_1_519) ec59007_541_1_95 ec59007_541_1_58 (Nat.mul (nat_lit 5865) ec59007_541_1_138) (Nat.mul (nat_lit 256) ec59007_541_1_189) (ec59007_541_1_444 ec59007_541_1_52 ec59007_541_1_138 (nat_lit 5865) (ec59007_541_1_431 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_541_1_624)) (ec59007_541_1_443 ec59007_541_1_28 ec59007_541_1_189 (nat_lit 256) (ec59007_541_1_439 ec59007_541_1_7 ec59007_541_1_28 ec59007_541_1_140 ec59007_541_1_614)) (nat_lit 499) ((by decide +kernel)) (ec59007_541_1_440 ec59007_541_1_349 ec59007_541_1_519 Bool.true Bool.true (ec59007_541_1_441 ec59007_541_1_319 Bool.true (nat_lit 12799) (ec59007_541_1_442 ec59007_541_1_85 ec59007_541_1_57 ec59007_541_1_187 ec59007_541_1_234 (ec59007_541_1_493 (nat_lit 69) ec59007_541_1_629) (ec59007_541_1_444 ec59007_541_1_25 ec59007_541_1_223 (nat_lit 100) (ec59007_541_1_431 ec59007_541_1_74 ec59007_541_1_25 ec59007_541_1_308 ec59007_541_1_438)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 (Nat.add ec59007_541_1_274 ec59007_541_1_293) ec59007_541_1_85 ec59007_541_1_57 (Nat.mul (nat_lit 69) ec59007_541_1_120) (Nat.mul (nat_lit 100) ec59007_541_1_181) (ec59007_541_1_462 ec59007_541_1_52 ec59007_541_1_120 (nat_lit 69) (ec59007_541_1_452 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_541_1_616)) (ec59007_541_1_464 ec59007_541_1_25 ec59007_541_1_181 (nat_lit 100) (ec59007_541_1_447 ec59007_541_1_39 ec59007_541_1_25 ec59007_541_1_358 ec59007_541_1_455)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_460 ec59007_541_1_274 ec59007_541_1_293 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_460 ec59007_541_1_85 ec59007_541_1_254 ec59007_541_1_162 ec59007_541_1_194 (ec59007_541_1_464 ec59007_541_1_52 ec59007_541_1_124 (nat_lit 69) (ec59007_541_1_447 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_541_1_616)) (ec59007_541_1_462 ec59007_541_1_245 ec59007_541_1_159 (nat_lit 100) (ec59007_541_1_452 ec59007_541_1_0 ec59007_541_1_245 ec59007_541_1_163 ec59007_541_1_592)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_541_1_460 ec59007_541_1_281 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_541_1_460 ec59007_541_1_245 ec59007_541_1_25 ec59007_541_1_156 ec59007_541_1_192 (ec59007_541_1_447 ec59007_541_1_0 ec59007_541_1_245 ec59007_541_1_163 ec59007_541_1_592) (ec59007_541_1_452 ec59007_541_1_39 ec59007_541_1_25 ec59007_541_1_358 ec59007_541_1_455) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec59007_541_1_440 ec59007_541_1_332 ec59007_541_1_422 Bool.true Bool.false (ec59007_541_1_441 ec59007_541_1_309 Bool.true (nat_lit 99) (ec59007_541_1_442 ec59007_541_1_96 ec59007_541_1_62 ec59007_541_1_199 ec59007_541_1_221 (ec59007_541_1_493 (nat_lit 20493) ec59007_541_1_629) (ec59007_541_1_444 ec59007_541_1_26 ec59007_541_1_210 (nat_lit 1280) (ec59007_541_1_431 ec59007_541_1_40 ec59007_541_1_26 ec59007_541_1_242 ec59007_541_1_589)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 (Nat.add ec59007_541_1_294 ec59007_541_1_301) ec59007_541_1_96 ec59007_541_1_62 (Nat.mul (nat_lit 20493) ec59007_541_1_105) (Nat.mul (nat_lit 1280) ec59007_541_1_198) (ec59007_541_1_381 ec59007_541_1_52 ec59007_541_1_105 (nat_lit 20493) (ec59007_541_1_374 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_541_1_594)) (ec59007_541_1_382 ec59007_541_1_26 ec59007_541_1_198 (nat_lit 1280) (ec59007_541_1_372 ec59007_541_1_37 ec59007_541_1_26 ec59007_541_1_240 ec59007_541_1_375)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_370 ec59007_541_1_294 ec59007_541_1_301 Bool.true Bool.false (ec59007_541_1_379 ec59007_541_1_279 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_370 ec59007_541_1_96 ec59007_541_1_53 ec59007_541_1_147 ec59007_541_1_197 (ec59007_541_1_382 ec59007_541_1_52 ec59007_541_1_108 (nat_lit 20493) (ec59007_541_1_372 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_541_1_594)) (ec59007_541_1_381 ec59007_541_1_27 ec59007_541_1_151 (nat_lit 12800) (ec59007_541_1_374 ec59007_541_1_18 ec59007_541_1_27 ec59007_541_1_160 ec59007_541_1_565)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 (Nat.add ec59007_541_1_317 ec59007_541_1_304) ec59007_541_1_96 ec59007_541_1_53 (Nat.mul (nat_lit 20493) ec59007_541_1_157) (Nat.mul (nat_lit 12800) ec59007_541_1_130) (ec59007_541_1_466 ec59007_541_1_52 ec59007_541_1_157 (nat_lit 20493) (ec59007_541_1_448 ec59007_541_1_20 ec59007_541_1_52 ec59007_541_1_125 ec59007_541_1_593)) (ec59007_541_1_465 ec59007_541_1_27 ec59007_541_1_130 (nat_lit 12800) (ec59007_541_1_458 (nat_lit 1) ec59007_541_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_541_1_613)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_461 ec59007_541_1_317 ec59007_541_1_304 Bool.true Bool.false (ec59007_541_1_463 ec59007_541_1_298 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_461 ec59007_541_1_85 ec59007_541_1_254 ec59007_541_1_188 ec59007_541_1_202 (ec59007_541_1_465 ec59007_541_1_52 ec59007_541_1_165 (nat_lit 69) (ec59007_541_1_458 ec59007_541_1_20 ec59007_541_1_52 ec59007_541_1_125 ec59007_541_1_593)) (ec59007_541_1_466 ec59007_541_1_245 ec59007_541_1_176 (nat_lit 100) (ec59007_541_1_448 ec59007_541_1_42 ec59007_541_1_245 ec59007_541_1_239 ec59007_541_1_450)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec59007_541_1_463 ec59007_541_1_284 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_541_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec59007_541_1_245) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_541_1_27) ec59007_541_1_205 ec59007_541_1_145 (ec59007_541_1_465 ec59007_541_1_245 ec59007_541_1_191 (nat_lit 594) (ec59007_541_1_458 ec59007_541_1_42 ec59007_541_1_245 ec59007_541_1_239 ec59007_541_1_450)) (ec59007_541_1_466 ec59007_541_1_27 ec59007_541_1_126 (nat_lit 256) (ec59007_541_1_448 (nat_lit 1) ec59007_541_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_541_1_613)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)))))) (ec59007_541_1_379 ec59007_541_1_285 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_541_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_541_1_27) ec59007_541_1_26 ec59007_541_1_186 ec59007_541_1_184 (ec59007_541_1_382 ec59007_541_1_27 ec59007_541_1_169 (nat_lit 10) (ec59007_541_1_372 ec59007_541_1_18 ec59007_541_1_27 ec59007_541_1_160 ec59007_541_1_565)) (ec59007_541_1_374 ec59007_541_1_37 ec59007_541_1_26 ec59007_541_1_240 ec59007_541_1_375) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))))))))) (ec59007_541_1_441 ec59007_541_1_412 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_541_1_60 ec59007_541_1_26) ec59007_541_1_28 ec59007_541_1_344 ec59007_541_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec59007_541_1_437 ec59007_541_1_60 ec59007_541_1_26 ec59007_541_1_232 ec59007_541_1_206 (ec59007_541_1_443 ec59007_541_1_25 ec59007_541_1_220 (nat_lit 10) (ec59007_541_1_439 ec59007_541_1_74 ec59007_541_1_25 ec59007_541_1_308 ec59007_541_1_438)) (ec59007_541_1_439 ec59007_541_1_40 ec59007_541_1_26 ec59007_541_1_242 ec59007_541_1_589)) (ec59007_541_1_431 ec59007_541_1_7 ec59007_541_1_28 ec59007_541_1_140 ec59007_541_1_614) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))))))

private theorem ec59007_541_1_727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) ec59007_541_1_25 ec59007_541_1_476 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) (Nat.add ec59007_541_1_407 ec59007_541_1_476) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_678 p (ec59007_541_1_478 p) ec59007_541_1_25 ec59007_541_1_407 ec59007_541_1_476 (ec59007_541_1_714 p)

private theorem ec59007_541_1_728 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (ec59007_541_1_473 p) ec59007_541_1_414 → @Eq Real (ec59007_541_1_478 p) (ec59007_541_1_473 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_406 ec59007_541_1_414) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_676 p (ec59007_541_1_478 p) (ec59007_541_1_473 p) ec59007_541_1_406 ec59007_541_1_414 (ec59007_541_1_715 p)

private theorem ec59007_541_1_729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_193 (ec59007_541_1_588 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_193 (ec59007_541_1_521 p) (ec59007_541_1_588 p) (ec59007_541_1_716 p)

private theorem ec59007_541_1_730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (ec59007_541_1_521 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307 ec59007_541_1_193) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_666 p ec59007_541_1_193 (ec59007_541_1_521 p) (ec59007_541_1_588 p) (ec59007_541_1_716 p)

private theorem ec59007_541_1_731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_541_1_521 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_307 ec59007_541_1_193) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_668 p ec59007_541_1_193 (ec59007_541_1_521 p) (ec59007_541_1_588 p) (ec59007_541_1_716 p)

private theorem ec59007_541_1_732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec59007_541_1_52) (Nat.mul (nat_lit 70) ec59007_541_1_311) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_658 p (nat_lit 70) (ec59007_541_1_721 p)

private theorem ec59007_541_1_733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec59007_541_1_52) (Nat.mul (nat_lit 1048576) ec59007_541_1_311) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_658 p (nat_lit 1048576) (ec59007_541_1_721 p)

private theorem ec59007_541_1_734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec59007_541_1_52)) (Nat.mul (nat_lit 18446744073709551616) ec59007_541_1_312) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_649 p ec59007_541_1_52 ec59007_541_1_312 (nat_lit 18446744073709551616) (ec59007_541_1_722 p)

private theorem ec59007_541_1_735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_276 p) (ec59007_541_1_250 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_459 ec59007_541_1_436) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_671 p (ec59007_541_1_250 p) (ec59007_541_1_276 p) ec59007_541_1_459 ec59007_541_1_436 (ec59007_541_1_668 p ec59007_541_1_278 (ec59007_541_1_250 p) (ec59007_541_1_659 p) (ec59007_541_1_690 p)) (ec59007_541_1_666 p ec59007_541_1_258 (ec59007_541_1_276 p) (ec59007_541_1_642 p) (ec59007_541_1_692 p))

private theorem ec59007_541_1_736 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_459 ec59007_541_1_436) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_735 p (ec59007_541_1_255 p).2

private theorem ec59007_541_1_737 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) ec59007_541_1_98 ec59007_541_1_328 → @LT.lt Real Real.instLT ec59007_541_1_254 ec59007_541_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_341 ec59007_541_1_328) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_655 p ec59007_541_1_254 ec59007_541_1_98 ec59007_541_1_341 ec59007_541_1_328 (ec59007_541_1_724 p)

private theorem ec59007_541_1_738 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_44 p) (ec59007_541_1_65 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_432 ec59007_541_1_362) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_648 p (ec59007_541_1_44 p) (ec59007_541_1_65 p) ec59007_541_1_432 ec59007_541_1_362 (ec59007_541_1_644 p ec59007_541_1_275 (ec59007_541_1_44 p) (ec59007_541_1_634 p) (ec59007_541_1_683 p)) (ec59007_541_1_647 p ec59007_541_1_117 (ec59007_541_1_65 p) (ec59007_541_1_570 p) (ec59007_541_1_701 p))

private theorem ec59007_541_1_739 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_432 ec59007_541_1_362) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_738 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_541_1_4 p) (ec59007_541_1_46 p) (ec59007_541_1_54 p))

private theorem ec59007_541_1_740 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_541_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add (nat_lit 0) ec59007_541_1_311) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_655 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_541_1_52 (nat_lit 0) ec59007_541_1_311 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_541_1_646 p)) (ec59007_541_1_721 p)

private theorem ec59007_541_1_741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add (nat_lit 0) ec59007_541_1_311) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_740 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec59007_541_1_742 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_584 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_576 ec59007_541_1_584) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_576 ec59007_541_1_584 Bool.false Bool.true (ec59007_541_1_725 p)

private theorem ec59007_541_1_743 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_498 (Nat.add ec59007_541_1_142 ec59007_541_1_196) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_498 ec59007_541_1_95 ec59007_541_1_58 ec59007_541_1_142 ec59007_541_1_196 (ec59007_541_1_500 ec59007_541_1_52 ec59007_541_1_118 (nat_lit 5865) (ec59007_541_1_496 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec59007_541_1_623)) (ec59007_541_1_501 ec59007_541_1_28 ec59007_541_1_155 (nat_lit 256) (ec59007_541_1_495 ec59007_541_1_12 ec59007_541_1_28 ec59007_541_1_143 ec59007_541_1_609)) ec59007_541_1_726

private theorem ec59007_541_1_744 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (ec59007_541_1_248 p) ec59007_541_1_426 → @LT.lt Real Real.instLT ec59007_541_1_82 (ec59007_541_1_248 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_330 ec59007_541_1_426) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_655 p ec59007_541_1_82 (ec59007_541_1_248 p) ec59007_541_1_330 ec59007_541_1_426 (ec59007_541_1_734 p)

private theorem ec59007_541_1_745 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_498 ec59007_541_1_295 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_498 (Nat.add ec59007_541_1_280 ec59007_541_1_295) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_498 ec59007_541_1_280 ec59007_541_1_295 Bool.true Bool.false ec59007_541_1_743

private theorem ec59007_541_1_746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_139 (ec59007_541_1_579 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_139 (ec59007_541_1_92 p) (ec59007_541_1_579 p) (ec59007_541_1_729 p)

private theorem ec59007_541_1_747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_541_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_307 ec59007_541_1_139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_668 p ec59007_541_1_139 (ec59007_541_1_92 p) (ec59007_541_1_579 p) (ec59007_541_1_729 p)

private theorem ec59007_541_1_748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (ec59007_541_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307 ec59007_541_1_139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_666 p ec59007_541_1_139 (ec59007_541_1_92 p) (ec59007_541_1_579 p) (ec59007_541_1_729 p)

private theorem ec59007_541_1_749 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_541_1_273 p) (ec59007_541_1_71 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_413 ec59007_541_1_401) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_654 p (ec59007_541_1_273 p) (ec59007_541_1_71 p) ec59007_541_1_413 ec59007_541_1_401 (ec59007_541_1_644 p ec59007_541_1_233 (ec59007_541_1_273 p) (ec59007_541_1_619 p) (ec59007_541_1_691 p)) (ec59007_541_1_698 p)

private theorem ec59007_541_1_750 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 491519999)) ec59007_541_1_537) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_537 Bool.false (nat_lit 491519999) (ec59007_541_1_739 p)

private theorem ec59007_541_1_751 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 1599)) ec59007_541_1_572) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_572 Bool.false (nat_lit 1599) (ec59007_541_1_736 p)

private theorem ec59007_541_1_752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_413 ec59007_541_1_401) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_749 p (ec59007_541_1_445 p)

private theorem ec59007_541_1_753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) ec59007_541_1_566 → @Eq Real (ec59007_541_1_521 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_396 ec59007_541_1_566) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_676 p (ec59007_541_1_521 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) ec59007_541_1_396 ec59007_541_1_566 (ec59007_541_1_731 p)

private theorem ec59007_541_1_754 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 453075173584904047107728343039)) ec59007_541_1_324) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_324 Bool.true (nat_lit 453075173584904047107728343039) (ec59007_541_1_741 p)

private theorem ec59007_541_1_755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 24561254399)) ec59007_541_1_535) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_535 Bool.false (nat_lit 24561254399) (ec59007_541_1_752 p)

private theorem ec59007_541_1_756 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_498 (Nat.add ec59007_541_1_280 ec59007_541_1_295) (Bool.or Bool.true Bool.false) :=
  ec59007_541_1_745 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_541_1_498 ec59007_541_1_272 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_541_1_498 ec59007_541_1_28 ec59007_541_1_361 ec59007_541_1_154 ec59007_541_1_195 (ec59007_541_1_496 ec59007_541_1_12 ec59007_541_1_28 ec59007_541_1_143 ec59007_541_1_609) (ec59007_541_1_495 ec59007_541_1_50 ec59007_541_1_361 ec59007_541_1_243 ec59007_541_1_497) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec59007_541_1_348 Bool.false (nat_lit 10000000000) (nat_lit 1) ec59007_541_1_299)))

private theorem ec59007_541_1_757 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_131 (ec59007_541_1_568 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_131 (ec59007_541_1_71 p) (ec59007_541_1_568 p) (ec59007_541_1_746 p)

private theorem ec59007_541_1_758 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_541_1_71 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_307 ec59007_541_1_131) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_668 p ec59007_541_1_131 (ec59007_541_1_71 p) (ec59007_541_1_568 p) (ec59007_541_1_746 p)

private theorem ec59007_541_1_759 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (ec59007_541_1_71 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307 ec59007_541_1_131) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_666 p ec59007_541_1_131 (ec59007_541_1_71 p) (ec59007_541_1_568 p) (ec59007_541_1_746 p)

private theorem ec59007_541_1_760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (ec59007_541_1_521 p) ec59007_541_1_399 → @LE.le Real Real.instLE (ec59007_541_1_92 p) (ec59007_541_1_521 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_389 ec59007_541_1_399) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_679 p (ec59007_541_1_92 p) (ec59007_541_1_521 p) ec59007_541_1_389 ec59007_541_1_399 (ec59007_541_1_747 p)

private theorem ec59007_541_1_761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_551 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_347 ec59007_541_1_551) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_347 ec59007_541_1_551 Bool.true Bool.false (ec59007_541_1_754 p)

private theorem ec59007_541_1_762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_517 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_574 ec59007_541_1_517) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_574 ec59007_541_1_517 Bool.false Bool.false (ec59007_541_1_751 p)

private theorem ec59007_541_1_763 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) (Nat.add ec59007_541_1_407 ec59007_541_1_476) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_727 p (ec59007_541_1_666 p ec59007_541_1_296 ec59007_541_1_25 (ec59007_541_1_663 p) (ec59007_541_1_670 p))

private theorem ec59007_541_1_764 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_268 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec59007_541_1_71 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_408 ec59007_541_1_403) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_648 p (ec59007_541_1_268 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec59007_541_1_71 p)) ec59007_541_1_408 ec59007_541_1_403 (ec59007_541_1_644 p ec59007_541_1_227 (ec59007_541_1_268 p) (ec59007_541_1_612 p) (ec59007_541_1_694 p)) (ec59007_541_1_650 p (ec59007_541_1_71 p) ec59007_541_1_401 (nat_lit 6) (ec59007_541_1_698 p))

private theorem ec59007_541_1_765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_408 ec59007_541_1_403) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_764 p (ec59007_541_1_215 p).2.1

private theorem ec59007_541_1_766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec59007_541_1_71 p))) (Nat.mul (nat_lit 10000) ec59007_541_1_383) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_677 p (ec59007_541_1_71 p) ec59007_541_1_383 (nat_lit 10000) (ec59007_541_1_758 p)

private theorem ec59007_541_1_767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_271 p) (ec59007_541_1_268 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_385 ec59007_541_1_405) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_648 p (ec59007_541_1_271 p) (ec59007_541_1_268 p) ec59007_541_1_385 ec59007_541_1_405 (ec59007_541_1_644 p ec59007_541_1_180 (ec59007_541_1_271 p) (ec59007_541_1_595 p) (ec59007_541_1_697 p)) (ec59007_541_1_647 p ec59007_541_1_227 (ec59007_541_1_268 p) (ec59007_541_1_612 p) (ec59007_541_1_694 p))

private theorem ec59007_541_1_768 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_78 (ec59007_541_1_504 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_78 (ec59007_541_1_270 p) (ec59007_541_1_504 p) (ec59007_541_1_757 p)

private theorem ec59007_541_1_769 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (ec59007_541_1_270 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307 ec59007_541_1_78) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_666 p ec59007_541_1_78 (ec59007_541_1_270 p) (ec59007_541_1_504 p) (ec59007_541_1_757 p)

private theorem ec59007_541_1_770 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_541_1_270 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_307 ec59007_541_1_78) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_668 p ec59007_541_1_78 (ec59007_541_1_270 p) (ec59007_541_1_504 p) (ec59007_541_1_757 p)

private theorem ec59007_541_1_771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_385 ec59007_541_1_405) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_767 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_541_1_249 p) (ec59007_541_1_252 p) (ec59007_541_1_101 p))

private theorem ec59007_541_1_772 :
    @LT.lt Real Real.instLT ec59007_541_1_95 ec59007_541_1_373 :=
  ec59007_541_1_132 ec59007_541_1_487 (Nat.add ec59007_541_1_280 ec59007_541_1_295) ec59007_541_1_95 ec59007_541_1_373 ec59007_541_1_150 (Nat.mul (nat_lit 256) ec59007_541_1_182) (ec59007_541_1_501 ec59007_541_1_52 ec59007_541_1_111 (nat_lit 5865) (ec59007_541_1_495 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec59007_541_1_623)) (ec59007_541_1_500 ec59007_541_1_361 ec59007_541_1_182 (nat_lit 256) (ec59007_541_1_496 ec59007_541_1_50 ec59007_541_1_361 ec59007_541_1_243 ec59007_541_1_497)) (nat_lit 0) ((by decide +kernel)) ec59007_541_1_756

private theorem ec59007_541_1_773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 2457599)) ec59007_541_1_536) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_536 Bool.false (nat_lit 2457599) (ec59007_541_1_765 p)

private theorem ec59007_541_1_774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 2457599)) ec59007_541_1_527) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_527 Bool.false (nat_lit 2457599) (ec59007_541_1_771 p)

private theorem ec59007_541_1_775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (ec59007_541_1_270 p) ec59007_541_1_365 → @Eq Real (ec59007_541_1_270 p) (ec59007_541_1_104 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_387 ec59007_541_1_365) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_671 p (ec59007_541_1_104 p) (ec59007_541_1_270 p) ec59007_541_1_387 ec59007_541_1_365 (ec59007_541_1_766 p)

private theorem ec59007_541_1_776 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_541_1_270 p))) (Nat.mul (nat_lit 65536) ec59007_541_1_367) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_677 p (ec59007_541_1_270 p) ec59007_541_1_367 (nat_lit 65536) (ec59007_541_1_770 p)

private theorem ec59007_541_1_777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_31 ec59007_541_1_353 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_31 (ec59007_541_1_327 p) ec59007_541_1_353 (ec59007_541_1_768 p)

private theorem ec59007_541_1_778 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_541_1_327 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_307 ec59007_541_1_31) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_668 p ec59007_541_1_31 (ec59007_541_1_327 p) ec59007_541_1_353 (ec59007_541_1_768 p)

private theorem ec59007_541_1_779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (ec59007_541_1_327 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307 ec59007_541_1_31) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_666 p ec59007_541_1_31 (ec59007_541_1_327 p) ec59007_541_1_353 (ec59007_541_1_768 p)

private theorem ec59007_541_1_780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_507 p) (Nat.add ec59007_541_1_142 ec59007_541_1_204) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_541_1_507 p) ec59007_541_1_95 ec59007_541_1_373 ec59007_541_1_142 ec59007_541_1_204 (ec59007_541_1_509 p ec59007_541_1_52 ec59007_541_1_118 (nat_lit 5865) (ec59007_541_1_505 p (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_541_1_625 p))) (ec59007_541_1_510 p ec59007_541_1_361 ec59007_541_1_195 (nat_lit 256) (ec59007_541_1_503 p ec59007_541_1_50 ec59007_541_1_361 (ec59007_541_1_257 p) (ec59007_541_1_508 p))) ec59007_541_1_772

private theorem ec59007_541_1_781 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_507 p) ec59007_541_1_292 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_507 p) (Nat.add ec59007_541_1_290 ec59007_541_1_292) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_541_1_507 p) ec59007_541_1_290 ec59007_541_1_292 Bool.true Bool.false (ec59007_541_1_780 p)

private theorem ec59007_541_1_782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_513 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_534 ec59007_541_1_513) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_534 ec59007_541_1_513 Bool.false Bool.false (ec59007_541_1_774 p)

private theorem ec59007_541_1_783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) ec59007_541_1_245 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307 ec59007_541_1_5) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_666 p ec59007_541_1_5 ec59007_541_1_245 ec59007_541_1_168 (ec59007_541_1_777 p)

private theorem ec59007_541_1_784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_541_1_245) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_307 ec59007_541_1_5) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_668 p ec59007_541_1_5 ec59007_541_1_245 ec59007_541_1_168 (ec59007_541_1_777 p)

private theorem ec59007_541_1_785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_5 ec59007_541_1_168 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_5 ec59007_541_1_245 ec59007_541_1_168 (ec59007_541_1_777 p)

private theorem ec59007_541_1_786 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec59007_541_1_327 p)) (Nat.mul (nat_lit 100) ec59007_541_1_351) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_674 p (ec59007_541_1_327 p) ec59007_541_1_351 (nat_lit 100) (ec59007_541_1_779 p)

private theorem ec59007_541_1_787 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec59007_541_1_327 p))) (Nat.mul (nat_lit 256) ec59007_541_1_355) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_677 p (ec59007_541_1_327 p) ec59007_541_1_355 (nat_lit 256) (ec59007_541_1_778 p)

private theorem ec59007_541_1_788 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_248 p) ec59007_541_1_97) (Nat.add ec59007_541_1_426 ec59007_541_1_320) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_656 p (ec59007_541_1_248 p) ec59007_541_1_97 ec59007_541_1_426 ec59007_541_1_320 (ec59007_541_1_689 p) (ec59007_541_1_733 p)

private theorem ec59007_541_1_789 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_541_1_82 (ec59007_541_1_248 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_330 ec59007_541_1_426) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_744 p (ec59007_541_1_689 p)

private theorem ec59007_541_1_790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_250 p) ec59007_541_1_97) ec59007_541_1_533 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_541_1_270 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_250 p) ec59007_541_1_97) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_376 ec59007_541_1_533) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_675 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_541_1_270 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_250 p) ec59007_541_1_97) ec59007_541_1_376 ec59007_541_1_533 (ec59007_541_1_776 p)

private theorem ec59007_541_1_791 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_270 p) (ec59007_541_1_104 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_404 ec59007_541_1_384) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_651 p (ec59007_541_1_104 p) (ec59007_541_1_270 p) ec59007_541_1_404 ec59007_541_1_384 (ec59007_541_1_649 p (ec59007_541_1_71 p) ec59007_541_1_400 (nat_lit 10000) (ec59007_541_1_644 p ec59007_541_1_201 (ec59007_541_1_71 p) (ec59007_541_1_604 p) (ec59007_541_1_695 p))) (ec59007_541_1_647 p ec59007_541_1_141 (ec59007_541_1_270 p) (ec59007_541_1_580 p) (ec59007_541_1_700 p))

private theorem ec59007_541_1_792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_404 ec59007_541_1_384) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_791 p (ec59007_541_1_217 p)

private theorem ec59007_541_1_793 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_541_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_307 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_668 p (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 47148106964970537821208832288000)) (ec59007_541_1_785 p)

private theorem ec59007_541_1_794 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) ec59007_541_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_666 p (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 47148106964970537821208832288000)) (ec59007_541_1_785 p)

private theorem ec59007_541_1_795 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_541_1_245)) (Nat.mul (nat_lit 100) ec59007_541_1_342) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_677 p ec59007_541_1_245 ec59007_541_1_342 (nat_lit 100) (ec59007_541_1_784 p)

private theorem ec59007_541_1_796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_273 p) (ec59007_541_1_248 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_423 ec59007_541_1_417) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_671 p (ec59007_541_1_248 p) (ec59007_541_1_273 p) ec59007_541_1_423 ec59007_541_1_417 (ec59007_541_1_668 p ec59007_541_1_244 (ec59007_541_1_248 p) (ec59007_541_1_639 p) (ec59007_541_1_696 p)) (ec59007_541_1_666 p ec59007_541_1_238 (ec59007_541_1_273 p) (ec59007_541_1_633 p) (ec59007_541_1_699 p))

private theorem ec59007_541_1_797 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_423 ec59007_541_1_417) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_796 p (ec59007_541_1_264 p)

private theorem ec59007_541_1_798 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 2457599)) ec59007_541_1_523) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_523 Bool.false (nat_lit 2457599) (ec59007_541_1_792 p)

private theorem ec59007_541_1_799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_541_1_29 p) (ec59007_541_1_92 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_472 ec59007_541_1_386) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_675 p (ec59007_541_1_29 p) (ec59007_541_1_92 p) ec59007_541_1_472 ec59007_541_1_386 (ec59007_541_1_668 p ec59007_541_1_283 (ec59007_541_1_29 p) (ec59007_541_1_661 p) (ec59007_541_1_686 p)) (ec59007_541_1_748 p)

private theorem ec59007_541_1_800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec59007_541_1_52) (Nat.mul (nat_lit 1048576) ec59007_541_1_321) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_680 p (nat_lit 1048576) (ec59007_541_1_794 p)

private theorem ec59007_541_1_801 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec59007_541_1_52)) (Nat.mul (nat_lit 18446744073709551616) ec59007_541_1_331) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_677 p ec59007_541_1_52 ec59007_541_1_331 (nat_lit 18446744073709551616) (ec59007_541_1_793 p)

private theorem ec59007_541_1_802 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec59007_541_1_52) (Nat.mul (nat_lit 70) ec59007_541_1_321) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_680 p (nat_lit 70) (ec59007_541_1_794 p)

private theorem ec59007_541_1_803 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) ec59007_541_1_98 ec59007_541_1_337 → @LT.lt Real Real.instLT ec59007_541_1_254 ec59007_541_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_357 ec59007_541_1_337) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_675 p ec59007_541_1_254 ec59007_541_1_98 ec59007_541_1_357 ec59007_541_1_337 (ec59007_541_1_795 p)

private theorem ec59007_541_1_804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_336 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_251 p) (ec59007_541_1_93 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_338 ec59007_541_1_564) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_719 p (ec59007_541_1_656 p (ec59007_541_1_251 p) (ec59007_541_1_93 p) ec59007_541_1_418 ec59007_541_1_454 (ec59007_541_1_647 p ec59007_541_1_246 (ec59007_541_1_251 p) (ec59007_541_1_626 p) (ec59007_541_1_688 p)) (ec59007_541_1_647 p ec59007_541_1_287 (ec59007_541_1_93 p) (ec59007_541_1_636 p) (ec59007_541_1_643 p)))

private theorem ec59007_541_1_805 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_552 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_529 ec59007_541_1_552) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_529 ec59007_541_1_552 Bool.false Bool.false (ec59007_541_1_798 p)

private theorem ec59007_541_1_806 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 638975999999)) ec59007_541_1_560) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_560 Bool.false (nat_lit 638975999999) (ec59007_541_1_797 p)

private theorem ec59007_541_1_807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_541_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add (nat_lit 0) ec59007_541_1_321) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_675 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_541_1_52 (nat_lit 0) ec59007_541_1_321 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_541_1_669 p)) (ec59007_541_1_794 p)

private theorem ec59007_541_1_808 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add (nat_lit 0) ec59007_541_1_321) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_807 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec59007_541_1_809 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_507 p) (Nat.add ec59007_541_1_290 ec59007_541_1_292) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_781 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_541_1_507 p) ec59007_541_1_277 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_541_1_507 p) ec59007_541_1_361 (ec59007_541_1_65 p) ec59007_541_1_182 ec59007_541_1_155 (ec59007_541_1_505 p ec59007_541_1_50 ec59007_541_1_361 (ec59007_541_1_257 p) (ec59007_541_1_508 p)) (ec59007_541_1_503 p ec59007_541_1_12 (ec59007_541_1_65 p) ec59007_541_1_143 (ec59007_541_1_610 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec59007_541_1_348 (ec59007_541_1_46 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec59007_541_1_684)))

private theorem ec59007_541_1_810 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (ec59007_541_1_248 p) ec59007_541_1_425 → @LT.lt Real Real.instLT ec59007_541_1_82 (ec59007_541_1_248 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_346 ec59007_541_1_425) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_675 p ec59007_541_1_82 (ec59007_541_1_248 p) ec59007_541_1_346 ec59007_541_1_425 (ec59007_541_1_801 p)

private theorem ec59007_541_1_811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_541_1_25 ec59007_541_1_245 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_477 ec59007_541_1_334) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_676 p ec59007_541_1_25 ec59007_541_1_245 ec59007_541_1_477 ec59007_541_1_334 (ec59007_541_1_668 p ec59007_541_1_296 ec59007_541_1_25 (ec59007_541_1_663 p) (ec59007_541_1_670 p)) (ec59007_541_1_783 p)

private theorem ec59007_541_1_812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_477 ec59007_541_1_334) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_811 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec59007_541_1_813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 11787026741242634453384193637279)) ec59007_541_1_335) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_335 Bool.true (nat_lit 11787026741242634453384193637279) (ec59007_541_1_808 p)

private theorem ec59007_541_1_814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_541_1_95 (ec59007_541_1_110 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_132 (ec59007_541_1_488 p) (Nat.add ec59007_541_1_290 ec59007_541_1_292) ec59007_541_1_95 (ec59007_541_1_110 p) ec59007_541_1_150 (Nat.mul (nat_lit 256) ec59007_541_1_154) (ec59007_541_1_510 p ec59007_541_1_52 ec59007_541_1_111 (nat_lit 5865) (ec59007_541_1_503 p (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_541_1_625 p))) (ec59007_541_1_509 p (ec59007_541_1_65 p) ec59007_541_1_154 (nat_lit 256) (ec59007_541_1_505 p ec59007_541_1_12 (ec59007_541_1_65 p) ec59007_541_1_143 (ec59007_541_1_610 p))) (nat_lit 0) ((by decide +kernel)) (ec59007_541_1_809 p)

private theorem ec59007_541_1_815 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_338 ec59007_541_1_564) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_804 p ((ec59007_541_1_291 p).2.2.2.2.2.2.2.2.2.2.1 ((ec59007_541_1_291 p).1 ((ec59007_541_1_200 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_541_1_46 p) (ec59007_541_1_4 p) (ec59007_541_1_685 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_541_1_4 p) (ec59007_541_1_46 p) (ec59007_541_1_54 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_541_1_249 p) (ec59007_541_1_64 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_541_1_252 p) (ec59007_541_1_249 p) ((ec59007_541_1_215 p).1 (ec59007_541_1_446 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_541_1_249 p) (ec59007_541_1_252 p) (ec59007_541_1_101 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_541_1_64 p) (ec59007_541_1_249 p) (ec59007_541_1_300 p)))))

private theorem ec59007_541_1_816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_269 p) (ec59007_541_1_129 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_378 ec59007_541_1_352) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_651 p (ec59007_541_1_129 p) (ec59007_541_1_269 p) ec59007_541_1_378 ec59007_541_1_352 (ec59007_541_1_649 p (ec59007_541_1_65 p) ec59007_541_1_366 (nat_lit 300) (ec59007_541_1_644 p ec59007_541_1_117 (ec59007_541_1_65 p) (ec59007_541_1_570 p) (ec59007_541_1_701 p))) (ec59007_541_1_647 p ec59007_541_1_79 (ec59007_541_1_269 p) (ec59007_541_1_512 p) (ec59007_541_1_703 p))

private theorem ec59007_541_1_817 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 1599)) ec59007_541_1_548) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_548 Bool.false (nat_lit 1599) (ec59007_541_1_812 p)

private theorem ec59007_541_1_818 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_378 ec59007_541_1_352) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_816 p (ec59007_541_1_218 p)

private theorem ec59007_541_1_819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_563 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_360 ec59007_541_1_563) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_360 ec59007_541_1_563 Bool.true Bool.false (ec59007_541_1_813 p)

private theorem ec59007_541_1_820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_482 p) (Nat.add ec59007_541_1_149 ec59007_541_1_209) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_541_1_482 p) ec59007_541_1_95 (ec59007_541_1_110 p) ec59007_541_1_149 ec59007_541_1_209 (ec59007_541_1_486 p ec59007_541_1_52 ec59007_541_1_114 (nat_lit 5865) (ec59007_541_1_479 p (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec59007_541_1_622 p))) (ec59007_541_1_484 p (ec59007_541_1_65 p) ec59007_541_1_179 (nat_lit 256) (ec59007_541_1_483 p ec59007_541_1_38 (ec59007_541_1_65 p) (ec59007_541_1_371 p) (ec59007_541_1_480 p))) (ec59007_541_1_814 p)

private theorem ec59007_541_1_821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_482 p) (Nat.mul (Nat.succ (nat_lit 299)) ec59007_541_1_288) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_485 p ec59007_541_1_288 Bool.true (nat_lit 299) (ec59007_541_1_820 p)

private theorem ec59007_541_1_822 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 2457599)) ec59007_541_1_585) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_585 Bool.false (nat_lit 2457599) (ec59007_541_1_815 p)

private theorem ec59007_541_1_823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec59007_541_1_511) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_511 Bool.false (nat_lit 1638399) (ec59007_541_1_818 p)

private theorem ec59007_541_1_824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_482 p) ec59007_541_1_303 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_482 p) (Nat.add ec59007_541_1_306 ec59007_541_1_303) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_541_1_482 p) ec59007_541_1_306 ec59007_541_1_303 Bool.true Bool.false (ec59007_541_1_821 p)

private theorem ec59007_541_1_825 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_482 p) (Nat.add ec59007_541_1_306 ec59007_541_1_303) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_824 p (ec59007_541_1_485 p ec59007_541_1_289 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_541_1_482 p) (ec59007_541_1_129 p) (ec59007_541_1_269 p) ec59007_541_1_208 ec59007_541_1_146 (ec59007_541_1_486 p (ec59007_541_1_65 p) ec59007_541_1_183 (nat_lit 300) (ec59007_541_1_479 p ec59007_541_1_38 (ec59007_541_1_65 p) (ec59007_541_1_371 p) (ec59007_541_1_480 p))) (ec59007_541_1_483 p ec59007_541_1_8 (ec59007_541_1_269 p) ec59007_541_1_164 (ec59007_541_1_598 p)) (ec59007_541_1_218 p)))

private theorem ec59007_541_1_826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_559 ec59007_541_1_561) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_720 p (ec59007_541_1_653 p ec59007_541_1_558 Bool.false (nat_lit 24561254399) (ec59007_541_1_651 p (ec59007_541_1_248 p) (ec59007_541_1_273 p) ec59007_541_1_427 ec59007_541_1_411 (ec59007_541_1_644 p ec59007_541_1_261 (ec59007_541_1_248 p) (ec59007_541_1_628 p) (ec59007_541_1_687 p)) (ec59007_541_1_647 p ec59007_541_1_233 (ec59007_541_1_273 p) (ec59007_541_1_619 p) (ec59007_541_1_691 p)) (ec59007_541_1_264 p)))

private theorem ec59007_541_1_827 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_478 p) (ec59007_541_1_473 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_406 ec59007_541_1_414) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_728 p (ec59007_541_1_666 p ec59007_541_1_226 (ec59007_541_1_473 p) (ec59007_541_1_627 p) (ec59007_541_1_702 p))

private theorem ec59007_541_1_828 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_406 ec59007_541_1_414) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_827 p (ec59007_541_1_474 p).2

private theorem ec59007_541_1_829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_336 p) ec59007_541_1_256) (Nat.add ec59007_541_1_345 ec59007_541_1_339) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_717 p (ec59007_541_1_723 p)

private theorem ec59007_541_1_830 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_541_1_91 (ec59007_541_1_282 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p) (Nat.add ec59007_541_1_306 ec59007_541_1_303) ec59007_541_1_91 (ec59007_541_1_282 p) (Nat.mul (nat_lit 439875) ec59007_541_1_127) (Nat.mul (nat_lit 64) ec59007_541_1_161) (ec59007_541_1_484 p ec59007_541_1_52 ec59007_541_1_127 (nat_lit 439875) (ec59007_541_1_483 p (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec59007_541_1_622 p))) (ec59007_541_1_486 p (ec59007_541_1_269 p) ec59007_541_1_161 (nat_lit 64) (ec59007_541_1_479 p ec59007_541_1_8 (ec59007_541_1_269 p) ec59007_541_1_164 (ec59007_541_1_598 p))) (nat_lit 3) ((by decide +kernel)) (ec59007_541_1_825 p)

private theorem ec59007_541_1_831 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_597 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_607 ec59007_541_1_597) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_607 ec59007_541_1_597 Bool.false Bool.false (ec59007_541_1_826 p)

private theorem ec59007_541_1_832 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 1599)) ec59007_541_1_549) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_549 Bool.false (nat_lit 1599) (ec59007_541_1_828 p)

private theorem ec59007_541_1_833 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_541_1_273 p) (ec59007_541_1_71 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_419 ec59007_541_1_377) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_679 p (ec59007_541_1_273 p) (ec59007_541_1_71 p) ec59007_541_1_419 ec59007_541_1_377 (ec59007_541_1_668 p ec59007_541_1_238 (ec59007_541_1_273 p) (ec59007_541_1_633 p) (ec59007_541_1_699 p)) (ec59007_541_1_759 p)

private theorem ec59007_541_1_834 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_419 ec59007_541_1_377) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_833 p (ec59007_541_1_445 p)

private theorem ec59007_541_1_835 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_569 ec59007_541_1_553) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_569 ec59007_541_1_553 Bool.false Bool.false (ec59007_541_1_653 p ec59007_541_1_567 Bool.false (nat_lit 2457599) (ec59007_541_1_648 p (ec59007_541_1_251 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec59007_541_1_44 p)) ec59007_541_1_416 ec59007_541_1_451 (ec59007_541_1_644 p ec59007_541_1_246 (ec59007_541_1_251 p) (ec59007_541_1_626 p) (ec59007_541_1_688 p)) (ec59007_541_1_650 p (ec59007_541_1_44 p) ec59007_541_1_434 (nat_lit 200) (ec59007_541_1_647 p ec59007_541_1_275 (ec59007_541_1_44 p) (ec59007_541_1_634 p) (ec59007_541_1_683 p))) (ec59007_541_1_200 p).2.1)) (ec59007_541_1_755 p)

private theorem ec59007_541_1_836 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_250 p) ec59007_541_1_97) (Nat.add ec59007_541_1_457 ec59007_541_1_343) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_678 p (ec59007_541_1_250 p) ec59007_541_1_97 ec59007_541_1_457 ec59007_541_1_343 (ec59007_541_1_693 p) (ec59007_541_1_800 p)

private theorem ec59007_541_1_837 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (Nat.add (Nat.add ec59007_541_1_662 ec59007_541_1_682) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec59007_541_1_355) ec59007_541_1_457)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (Nat.add ec59007_541_1_662 ec59007_541_1_682) s → @LE.le Real Real.instLE (ec59007_541_1_250 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec59007_541_1_327 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) (Nat.add ec59007_541_1_662 ec59007_541_1_682) (ec59007_541_1_250 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec59007_541_1_327 p)) ec59007_541_1_457 (Nat.mul (nat_lit 256) ec59007_541_1_355) (ec59007_541_1_693 p) (ec59007_541_1_787 p)

private theorem ec59007_541_1_838 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (Nat.add (Nat.add ec59007_541_1_662 ec59007_541_1_682) (Nat.mul (Nat.succ (nat_lit 624)) (Nat.add (Nat.mul (nat_lit 256) ec59007_541_1_355) ec59007_541_1_457)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (Nat.add ec59007_541_1_662 ec59007_541_1_682) s → @LE.le Real Real.instLE (ec59007_541_1_250 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec59007_541_1_327 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_837 p (nat_lit 624)

private theorem ec59007_541_1_839 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (Nat.add ec59007_541_1_662 ec59007_541_1_682) s → @LE.le Real Real.instLE (ec59007_541_1_250 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec59007_541_1_327 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_838 p ((by decide +kernel))

private theorem ec59007_541_1_840 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (Nat.add ec59007_541_1_662 ec59007_541_1_682) Bool.true → @LE.le Real Real.instLE (ec59007_541_1_250 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec59007_541_1_327 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_839 p Bool.true

private theorem ec59007_541_1_841 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_554 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_555 ec59007_541_1_554) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_555 ec59007_541_1_554 Bool.false Bool.false (ec59007_541_1_832 p)

private theorem ec59007_541_1_842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) (Nat.add ec59007_541_1_174 ec59007_541_1_230) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_547 p ec59007_541_1_91 (ec59007_541_1_282 p) ec59007_541_1_174 ec59007_541_1_230 (ec59007_541_1_544 p ec59007_541_1_52 ec59007_541_1_144 (nat_lit 439875) (ec59007_541_1_541 p (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec59007_541_1_657 p))) (ec59007_541_1_546 p (ec59007_541_1_269 p) ec59007_541_1_219 (nat_lit 64) (ec59007_541_1_539 p ec59007_541_1_75 (ec59007_541_1_269 p) ec59007_541_1_421 (ec59007_541_1_542 p))) (ec59007_541_1_830 p)

private theorem ec59007_541_1_843 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) (Nat.mul (Nat.succ (nat_lit 9)) ec59007_541_1_329) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_545 p ec59007_541_1_329 Bool.true (nat_lit 9) (ec59007_541_1_842 p)

private theorem ec59007_541_1_844 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_541_1_254 ec59007_541_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_341 ec59007_541_1_328) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_737 p (ec59007_541_1_732 p)

private theorem ec59007_541_1_845 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_341 ec59007_541_1_328) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_844 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

private theorem ec59007_541_1_846 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 638975999999)) ec59007_541_1_532) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_532 Bool.false (nat_lit 638975999999) (ec59007_541_1_834 p)

private theorem ec59007_541_1_847 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) ec59007_541_1_216 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) (Nat.add ec59007_541_1_350 ec59007_541_1_216) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_550 p ec59007_541_1_350 ec59007_541_1_216 Bool.true Bool.true (ec59007_541_1_843 p)

private theorem ec59007_541_1_848 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 196607)) ec59007_541_1_489) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_489 Bool.true (nat_lit 196607) (ec59007_541_1_845 p)

private theorem ec59007_541_1_849 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) (Nat.add ec59007_541_1_350 ec59007_541_1_216) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_847 p (ec59007_541_1_545 p ec59007_541_1_175 Bool.true (nat_lit 4370077) (ec59007_541_1_547 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_541_1_52 (nat_lit 0) ec59007_541_1_170 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_541_1_538 p)) (ec59007_541_1_664 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec59007_541_1_850 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_583 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_491 ec59007_541_1_583) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_491 ec59007_541_1_583 Bool.true Bool.true (ec59007_541_1_848 p)

private theorem ec59007_541_1_851 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_541_1_92 p) (ec59007_541_1_521 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_389 ec59007_541_1_399) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_760 p (ec59007_541_1_730 p)

private theorem ec59007_541_1_852 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_541_1_82 (ec59007_541_1_248 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_346 ec59007_541_1_425) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_810 p (ec59007_541_1_666 p ec59007_541_1_244 (ec59007_541_1_248 p) (ec59007_541_1_639 p) (ec59007_541_1_696 p))

private theorem ec59007_541_1_853 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_347 ec59007_541_1_551) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_761 p (ec59007_541_1_750 p)

private theorem ec59007_541_1_854 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_473 p) (ec59007_541_1_340 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_415 ec59007_541_1_363) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_710 p (ec59007_541_1_786 p)

private theorem ec59007_541_1_855 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_521 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_396 ec59007_541_1_566) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_753 p (ec59007_541_1_763 p)

private theorem ec59007_541_1_856 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_541_1_269 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_248 p) ec59007_541_1_97) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_368 ec59007_541_1_518) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_718 p (ec59007_541_1_788 p)

private theorem ec59007_541_1_857 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_368 ec59007_541_1_518) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_856 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_541_1_248 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec59007_541_1_46 p) ec59007_541_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)

private theorem ec59007_541_1_858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_396 ec59007_541_1_566) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_855 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec59007_541_1_516 p) (ec59007_541_1_475 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec59007_541_1_235 (ec59007_541_1_475 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))) ((by decide +kernel))).1 (ec59007_541_1_474 p).1)

private theorem ec59007_541_1_859 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 24)) ec59007_541_1_578) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_578 Bool.true (nat_lit 24) (ec59007_541_1_857 p)

private theorem ec59007_541_1_860 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 1599)) ec59007_541_1_590) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_590 Bool.false (nat_lit 1599) (ec59007_541_1_858 p)

private theorem ec59007_541_1_861 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_415 ec59007_541_1_363) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_854 p (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec59007_541_1_241 p) (ec59007_541_1_314 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec59007_541_1_64 p)) (ec59007_541_1_473 p) (ec59007_541_1_340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_q842 (ec59007_541_1_286 p (ec59007_541_1_314 p)) (ec59007_541_1_473 p) (ec59007_541_1_492 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec59007_541_1_241 p) (ec59007_541_1_314 p) (ec59007_541_1_323 p) (ec59007_541_1_402 p) (ec59007_541_1_492 p) (ec59007_541_1_247 p) (ec59007_541_1_322 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec59007_541_1_314 p) (ec59007_541_1_323 p) ec59007_541_1_52 (ec59007_541_1_323 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_q842 (ec59007_541_1_323 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec59007_541_1_314 p) (ec59007_541_1_241 p) (ec59007_541_1_402 p) (ec59007_541_1_323 p) (ec59007_541_1_492 p) (ec59007_541_1_322 p) (ec59007_541_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec59007_541_1_314 p) ec59007_541_1_52 (ec59007_541_1_323 p) (ec59007_541_1_323 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec59007_541_1_323 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale_q842 (ec59007_541_1_241 p) (nat_lit 100) (ec59007_541_1_64 p) (ec59007_541_1_327 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_541_1_327 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec59007_541_1_314 p) (ec59007_541_1_64 p) Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec59007_541_1_236 (ec59007_541_1_64 p) Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 100)))))

private theorem ec59007_541_1_862 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_587 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_581 ec59007_541_1_587) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_581 ec59007_541_1_587 Bool.true Bool.false (ec59007_541_1_859 p)

private theorem ec59007_541_1_863 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 1599)) ec59007_541_1_524) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_524 Bool.false (nat_lit 1599) (ec59007_541_1_861 p)

private theorem ec59007_541_1_864 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_531 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_591 ec59007_541_1_531) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_591 ec59007_541_1_531 Bool.false Bool.false (ec59007_541_1_860 p)

private theorem ec59007_541_1_865 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) (Nat.add ec59007_541_1_428 ec59007_541_1_424) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_550 p ec59007_541_1_428 ec59007_541_1_424 Bool.true Bool.true (ec59007_541_1_550 p ec59007_541_1_228 ec59007_541_1_333 Bool.false Bool.true (ec59007_541_1_545 p ec59007_541_1_212 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_541_1_538 p) ec59007_541_1_83 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_541_1_185 (nat_lit 0) (ec59007_541_1_541 p ec59007_541_1_23 ec59007_541_1_83 ec59007_541_1_152 (ec59007_541_1_635 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_541_1_538 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec59007_541_1_83 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)))) (ec59007_541_1_545 p ec59007_541_1_310 Bool.true (nat_lit 4095) (ec59007_541_1_547 p ec59007_541_1_259 ec59007_541_1_87 ec59007_541_1_222 ec59007_541_1_190 (ec59007_541_1_544 p ec59007_541_1_245 ec59007_541_1_207 (nat_lit 10) (ec59007_541_1_541 p ec59007_541_1_35 ec59007_541_1_245 ec59007_541_1_267 (ec59007_541_1_620 p))) (ec59007_541_1_546 p ec59007_541_1_52 ec59007_541_1_170 (nat_lit 7) (ec59007_541_1_664 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec59007_541_1_45 ec59007_541_1_354 (Nat.add ec59007_541_1_167 ec59007_541_1_115) ec59007_541_1_259 ec59007_541_1_87 (Nat.mul (nat_lit 10) ec59007_541_1_133) (Nat.mul (nat_lit 7) ec59007_541_1_77) (ec59007_541_1_397 ec59007_541_1_245 ec59007_541_1_133 (nat_lit 10) (ec59007_541_1_393 ec59007_541_1_22 ec59007_541_1_245 ec59007_541_1_148 ec59007_541_1_392)) (ec59007_541_1_398 ec59007_541_1_52 ec59007_541_1_77 (nat_lit 7) (ec59007_541_1_390 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec59007_541_1_577)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_391 ec59007_541_1_254 ec59007_541_1_98 ec59007_541_1_167 ec59007_541_1_115 (ec59007_541_1_398 ec59007_541_1_245 ec59007_541_1_109 (nat_lit 100) (ec59007_541_1_390 ec59007_541_1_22 ec59007_541_1_245 ec59007_541_1_148 ec59007_541_1_392)) (ec59007_541_1_397 ec59007_541_1_52 ec59007_541_1_69 (nat_lit 70) (ec59007_541_1_393 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec59007_541_1_577)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2))))) (ec59007_541_1_849 p)

private theorem ec59007_541_1_866 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_270 p) (ec59007_541_1_104 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_387 ec59007_541_1_365) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_775 p (ec59007_541_1_769 p)

private theorem ec59007_541_1_867 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_387 ec59007_541_1_365) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_866 p (ec59007_541_1_217 p)

private theorem ec59007_541_1_868 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_540 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_530 ec59007_541_1_540) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_530 ec59007_541_1_540 Bool.false Bool.false (ec59007_541_1_863 p)

private theorem ec59007_541_1_869 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 63897599)) ec59007_541_1_514) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_514 Bool.false (nat_lit 63897599) (ec59007_541_1_867 p)

private theorem ec59007_541_1_870 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_541_1_316 (ec59007_541_1_269 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p) (Nat.add ec59007_541_1_428 ec59007_541_1_424) ec59007_541_1_316 (ec59007_541_1_269 p) (Nat.add ec59007_541_1_178 ec59007_541_1_225) (ec59007_541_1_136 ec59007_541_1_75) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_541_1_538 p) ec59007_541_1_83 ec59007_541_1_260 ec59007_541_1_178 ec59007_541_1_225 (ec59007_541_1_539 p ec59007_541_1_23 ec59007_541_1_83 ec59007_541_1_152 (ec59007_541_1_635 p)) (ec59007_541_1_546 p ec59007_541_1_245 ec59007_541_1_203 (nat_lit 64) (ec59007_541_1_539 p ec59007_541_1_35 ec59007_541_1_245 ec59007_541_1_267 (ec59007_541_1_620 p)))) (ec59007_541_1_541 p ec59007_541_1_75 (ec59007_541_1_269 p) ec59007_541_1_421 (ec59007_541_1_542 p)) (nat_lit 639) ((by decide +kernel)) (ec59007_541_1_865 p)

private theorem ec59007_541_1_871 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_541_1_270 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_336 p) ec59007_541_1_256) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_380 ec59007_541_1_490) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_654 p (ec59007_541_1_270 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_336 p) ec59007_541_1_256) ec59007_541_1_380 ec59007_541_1_490 (ec59007_541_1_644 p ec59007_541_1_141 (ec59007_541_1_270 p) (ec59007_541_1_580 p) (ec59007_541_1_700 p)) (ec59007_541_1_829 p)

private theorem ec59007_541_1_872 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_529 ec59007_541_1_552) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_805 p (ec59007_541_1_773 p)

private theorem ec59007_541_1_873 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_541_1_248 p) ec59007_541_1_82 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_541_1_248 p) ec59007_541_1_82) (ec59007_541_1_269 p) ec59007_541_1_316 (ec59007_541_1_41 (nat_lit 64) (ec59007_541_1_248 p) ec59007_541_1_52 ((ec59007_541_1_214 p).1 (ec59007_541_1_685 p))) (ec59007_541_1_870 p)

private theorem ec59007_541_1_874 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_541_1_82 (ec59007_541_1_248 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_541_1_248 p) ec59007_541_1_82 (ec59007_541_1_873 p)

private theorem ec59007_541_1_875 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_608 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_600 ec59007_541_1_608) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_600 ec59007_541_1_608 Bool.false Bool.false (ec59007_541_1_872 p)

private theorem ec59007_541_1_876 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_541_1_254 ec59007_541_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_357 ec59007_541_1_337) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_803 p (ec59007_541_1_802 p)

private theorem ec59007_541_1_877 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_357 ec59007_541_1_337) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_876 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

private theorem ec59007_541_1_878 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 15)) ec59007_541_1_494) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_494 Bool.true (nat_lit 15) (ec59007_541_1_877 p)

private theorem ec59007_541_1_879 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_534 ec59007_541_1_513) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_782 p (ec59007_541_1_823 p)

private theorem ec59007_541_1_880 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_586 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_502 ec59007_541_1_586) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_502 ec59007_541_1_586 Bool.true Bool.true (ec59007_541_1_878 p)

private theorem ec59007_541_1_881 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_360 ec59007_541_1_563) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_819 p (ec59007_541_1_806 p)

private theorem ec59007_541_1_882 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_541_1_270 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_250 p) ec59007_541_1_97) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_376 ec59007_541_1_533) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_790 p (ec59007_541_1_836 p)

private theorem ec59007_541_1_883 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_376 ec59007_541_1_533) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_882 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_541_1_250 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec59007_541_1_47 p) ec59007_541_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1)

private theorem ec59007_541_1_884 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 974)) ec59007_541_1_582) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_582 Bool.true (nat_lit 974) (ec59007_541_1_883 p)

private theorem ec59007_541_1_885 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_555 ec59007_541_1_554) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_841 p (ec59007_541_1_817 p)

private theorem ec59007_541_1_886 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_574 ec59007_541_1_517) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_762 p (ec59007_541_1_869 p)

private theorem ec59007_541_1_887 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_602 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_603 ec59007_541_1_602) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_603 ec59007_541_1_602 Bool.false Bool.false (ec59007_541_1_886 p)

private theorem ec59007_541_1_888 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_581 ec59007_541_1_587) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_862 p (ec59007_541_1_822 p)

private theorem ec59007_541_1_889 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_330 ec59007_541_1_426) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_789 p (ec59007_541_1_874 p)

private theorem ec59007_541_1_890 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 24561254374)) ec59007_541_1_520) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_520 Bool.true (nat_lit 24561254374) (ec59007_541_1_889 p)

private theorem ec59007_541_1_891 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_605 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_621 ec59007_541_1_605) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_621 ec59007_541_1_605 Bool.true Bool.true (ec59007_541_1_888 p)

private theorem ec59007_541_1_892 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_575 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_526 ec59007_541_1_575) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_526 ec59007_541_1_575 Bool.true Bool.false (ec59007_541_1_890 p)

private theorem ec59007_541_1_893 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_491 ec59007_541_1_583) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_850 p (ec59007_541_1_853 p)

private theorem ec59007_541_1_894 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_576 ec59007_541_1_584) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_742 p (ec59007_541_1_884 p)

private theorem ec59007_541_1_895 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_630 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_606 ec59007_541_1_630) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_606 ec59007_541_1_630 Bool.true Bool.false (ec59007_541_1_893 p)

private theorem ec59007_541_1_896 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_530 ec59007_541_1_540) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_868 p (ec59007_541_1_846 p)

private theorem ec59007_541_1_897 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_618 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_599 ec59007_541_1_618) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_599 ec59007_541_1_618 Bool.false Bool.true (ec59007_541_1_896 p)

private theorem ec59007_541_1_898 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_600 ec59007_541_1_608) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_875 p (ec59007_541_1_835 p)

private theorem ec59007_541_1_899 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_641 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_631 ec59007_541_1_641) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_631 ec59007_541_1_641 Bool.false Bool.true (ec59007_541_1_898 p)

private theorem ec59007_541_1_900 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_607 ec59007_541_1_597) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_831 p (ec59007_541_1_879 p)

private theorem ec59007_541_1_901 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_346 ec59007_541_1_425) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_852 p (ec59007_541_1_874 p)

private theorem ec59007_541_1_902 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 638975999999)) ec59007_541_1_525) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_525 Bool.true (nat_lit 638975999999) (ec59007_541_1_901 p)

private theorem ec59007_541_1_903 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_502 ec59007_541_1_586) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_880 p (ec59007_541_1_881 p)

private theorem ec59007_541_1_904 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_632 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_611 ec59007_541_1_632) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_611 ec59007_541_1_632 Bool.true Bool.false (ec59007_541_1_903 p)

private theorem ec59007_541_1_905 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_603 ec59007_541_1_602) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_887 p (ec59007_541_1_885 p)

private theorem ec59007_541_1_906 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_599 ec59007_541_1_618) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_897 p (ec59007_541_1_894 p)

private theorem ec59007_541_1_907 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_638 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_637 ec59007_541_1_638) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_637 ec59007_541_1_638 Bool.true Bool.true (ec59007_541_1_906 p)

private theorem ec59007_541_1_908 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_606 ec59007_541_1_630) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_895 p (ec59007_541_1_900 p)

private theorem ec59007_541_1_909 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_681 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_660 ec59007_541_1_681) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_660 ec59007_541_1_681 Bool.true Bool.true (ec59007_541_1_908 p)

private theorem ec59007_541_1_910 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_611 ec59007_541_1_632) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_904 p (ec59007_541_1_905 p)

private theorem ec59007_541_1_911 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_682 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_662 ec59007_541_1_682) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_662 ec59007_541_1_682 Bool.true Bool.true (ec59007_541_1_910 p)

private theorem ec59007_541_1_912 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_541_1_55 p) (OAI.NumberTheory.ABC.Effective.Params.X p)) → @LT.lt Real Real.instLT (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_541_1_55 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_541_1_55 p) (OAI.NumberTheory.ABC.Effective.Params.X p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec59007_541_1_55 p) (OAI.NumberTheory.ABC.Effective.Params.X p) h

private theorem ec59007_541_1_913 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_541_1_55 p) (OAI.NumberTheory.ABC.Effective.Params.X p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_541_1_55 p) (OAI.NumberTheory.ABC.Effective.Params.X p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) (Nat.add ec59007_541_1_660 ec59007_541_1_681) (ec59007_541_1_909 p (ec59007_541_1_899 p (ec59007_541_1_891 p (ec59007_541_1_892 p (ec59007_541_1_653 p ec59007_541_1_571 Bool.false (nat_lit 2457599) (ec59007_541_1_871 p (ec59007_541_1_41 (nat_lit 8) (ec59007_541_1_250 p) (ec59007_541_1_327 p) ((ec59007_541_1_213 p).1 (ec59007_541_1_446 p)) (ec59007_541_1_840 p (ec59007_541_1_911 p (ec59007_541_1_907 p (ec59007_541_1_673 p ec59007_541_1_615 ec59007_541_1_601 Bool.false Bool.true (ec59007_541_1_864 p (ec59007_541_1_672 p ec59007_541_1_522 Bool.false (nat_lit 1599) (ec59007_541_1_851 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_541_1_55 p) (ec59007_541_1_516 p) (OAI.NumberTheory.ABC.Scale.mstar_le_q842 (OAI.NumberTheory.ABC.Effective.Params.σ p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_541_1_55 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_541_1_430 p)) (ec59007_541_1_912 p h)))))) (ec59007_541_1_673 p ec59007_541_1_562 ec59007_541_1_528 Bool.true Bool.true (ec59007_541_1_672 p ec59007_541_1_557 Bool.true (nat_lit 1599) (ec59007_541_1_799 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_541_1_55 p) (ec59007_541_1_912 p h) (ec59007_541_1_430 p)))) (ec59007_541_1_902 p))))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- The jump scale itself, not merely its logarithm, fits. -/
private lemma mstar : p.σ.mstar ≤ p.X := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec59007_541_1_55 p) (OAI.NumberTheory.ABC.Effective.Params.X p)) (ec59007_541_1_913 p))

private theorem ec59007_799_1_7 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec59007_799_1_30 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_799_1_7 p).1

private theorem ec59007_799_1_31 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_799_1_7 p).2

private theorem ec59007_799_1_32 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1

private theorem ec59007_799_1_37 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_799_1_31 p).1

private theorem ec59007_799_1_39 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec59007_799_1_50 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_799_1_16 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_16 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_16 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_799_1_16 p))) (And (@LT.lt Real Real.instLT (ec59007_799_1_16 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec59007_799_1_16 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_16 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_799_1_16 p))) (@LE.le Real Real.instLE (ec59007_799_1_16 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec59007_799_1_16 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec59007_799_1_16 p)

private theorem ec59007_799_1_59 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec59007_799_1_71 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_799_1_16 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_16 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_799_1_50 p).1

private theorem ec59007_799_1_84 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_799_1_31 p).2.2.2.2.1

private theorem ec59007_799_1_102 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_58 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_58 p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_799_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_799_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_58 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_58 p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_799_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_799_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_58 p) → @LE.le Real Real.instLE (ec59007_799_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_58 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_58 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_799_1_58 p)

private theorem ec59007_799_1_151 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_799_1_100) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec59007_799_1_100

private theorem ec59007_799_1_158 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_799_1_100), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 s ec59007_799_1_100 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec59007_799_1_100

private theorem ec59007_799_1_159 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_799_1_100) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_799_1_100 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_100 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec59007_799_1_100

private theorem ec59007_799_1_162 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_799_1_100) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_799_1_100 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_100 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec59007_799_1_100

private theorem ec59007_799_1_186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_58 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_58 p) → @LT.lt Real Real.instLT (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_799_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_799_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_58 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_58 p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_799_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_799_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_58 p) → @LE.le Real Real.instLE (ec59007_799_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_58 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_58 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_102 p (OAI.NumberTheory.ABC.Effective.Params.H p)

private theorem ec59007_799_1_189 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_799_1_100) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_799_1_100 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_799_1_100 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec59007_799_1_100 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_799_1_100 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec59007_799_1_100

private theorem ec59007_799_1_229 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_58 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_58 p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_799_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_799_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_58 p) → @LE.le Real Real.instLE (ec59007_799_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_58 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_58 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_799_1_186 p).2.2.2.2

private theorem ec59007_799_1_251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_799_1_42)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_799_1_42)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_799_1_42)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_799_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_799_1_42) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_39 p ec59007_799_1_42 ((by decide +kernel))

private theorem ec59007_799_1_254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_799_1_68)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_799_1_68)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_799_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_799_1_68) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_799_1_39 p ec59007_799_1_68 ((by decide +kernel))).2

private theorem ec59007_799_1_311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_64 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_799_1_64 p) ec59007_799_1_60)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_799_1_64 p) ec59007_799_1_60)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_799_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_64 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_64 p) → @LE.le Real Real.instLE (ec59007_799_1_64 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_799_1_64 p) ec59007_799_1_60) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_799_1_64 p) ec59007_799_1_60 ((by decide +kernel))).2

private theorem ec59007_799_1_313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_16 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_64 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_799_1_16 p) (ec59007_799_1_64 p) (ec59007_799_1_84 p)

private theorem ec59007_799_1_314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_799_1_64 p) ec59007_799_1_60)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_799_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_64 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_799_1_311 p).2.1

private theorem ec59007_799_1_339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_799_1_324 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_324 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_324 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_799_1_324 p))) (And (@LT.lt Real Real.instLT (ec59007_799_1_324 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec59007_799_1_324 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_324 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_799_1_324 p))) (@LE.le Real Real.instLE (ec59007_799_1_324 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec59007_799_1_324 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec59007_799_1_324 p)

private theorem ec59007_799_1_341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec59007_799_1_119 (ec59007_799_1_72 p)) (ec59007_799_1_72 p) Bool.false (nat_lit 64) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec59007_799_1_119 (ec59007_799_1_72 p) Bool.false (nat_lit 64) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 64))

private theorem ec59007_799_1_342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_799_1_324 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_324 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_799_1_339 p).1

private theorem ec59007_799_1_354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_799_1_346 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_346 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec59007_799_1_346 p)

private theorem ec59007_799_1_356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_799_1_343 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_343 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec59007_799_1_343 p)

private theorem ec59007_799_1_361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_799_1_352 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_799_1_352 p))) (ec59007_799_1_352 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_799_1_352 p)

private theorem ec59007_799_1_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_799_1_355 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_799_1_355 p))) (ec59007_799_1_355 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_799_1_355 p)

private theorem ec59007_799_1_371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_799_1_352 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_799_1_361 p).1

private theorem ec59007_799_1_391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_799_1_331 p) (OAI.NumberTheory.ABC.Effective.Params.H p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec59007_799_1_331 p) (ec59007_799_1_37 p)

private theorem ec59007_799_1_401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_58 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_335 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (ec59007_799_1_335 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_58 p) → @LE.le Real Real.instLE (ec59007_799_1_335 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (ec59007_799_1_335 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_799_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_335 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (ec59007_799_1_335 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_799_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_799_1_335 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (ec59007_799_1_335 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_58 p) → @LE.le Real Real.instLE (ec59007_799_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (ec59007_799_1_335 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_335 p) → @LE.le Real Real.instLE (ec59007_799_1_335 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (ec59007_799_1_335 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (ec59007_799_1_335 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (ec59007_799_1_335 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_58 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_335 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (ec59007_799_1_335 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (ec59007_799_1_335 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_58 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_335 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_799_1_102 p (ec59007_799_1_335 p)).2.2.2.2

private theorem ec59007_799_1_418 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec59007_799_1_326 ec59007_799_1_46) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec59007_799_1_46) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec59007_799_1_46) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec59007_799_1_326 ec59007_799_1_46 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec59007_799_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_343 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_72 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_343 p) (ec59007_799_1_72 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_343 p) → @LT.lt Real Real.instLT (ec59007_799_1_72 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_343 p) (ec59007_799_1_72 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_799_1_343 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_72 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_343 p) (ec59007_799_1_72 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_799_1_343 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_799_1_72 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_343 p) (ec59007_799_1_72 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_343 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_72 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_343 p) (ec59007_799_1_72 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_343 p) → @LE.le Real Real.instLE (ec59007_799_1_72 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_343 p) (ec59007_799_1_72 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_799_1_343 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_72 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_343 p) (ec59007_799_1_72 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_799_1_343 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_799_1_72 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_343 p) (ec59007_799_1_72 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_343 p) → @LE.le Real Real.instLE (ec59007_799_1_343 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_343 p) (ec59007_799_1_72 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_72 p) → @LE.le Real Real.instLE (ec59007_799_1_72 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_343 p) (ec59007_799_1_72 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_343 p) (ec59007_799_1_72 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_343 p) (ec59007_799_1_72 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_343 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_72 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_343 p) (ec59007_799_1_72 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_343 p) (ec59007_799_1_72 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_343 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_72 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_799_1_343 p) (ec59007_799_1_72 p)

private theorem ec59007_799_1_422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (ec59007_799_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_335 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (ec59007_799_1_335 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_799_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_799_1_335 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (ec59007_799_1_335 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_58 p) → @LE.le Real Real.instLE (ec59007_799_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (ec59007_799_1_335 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_335 p) → @LE.le Real Real.instLE (ec59007_799_1_335 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (ec59007_799_1_335 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (ec59007_799_1_335 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (ec59007_799_1_335 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_58 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_335 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (ec59007_799_1_335 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (ec59007_799_1_335 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_58 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_335 p)))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_799_1_401 p).2.2

private theorem ec59007_799_1_469 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_799_1_98 ec59007_799_1_430 ec59007_799_1_98 ec59007_799_1_430 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec59007_799_1_98 ec59007_799_1_430

private theorem ec59007_799_1_470 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_799_1_98 ec59007_799_1_430 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_799_1_98 ec59007_799_1_430) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_98 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec59007_799_1_98 ec59007_799_1_430

private theorem ec59007_799_1_471 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_799_1_98 ec59007_799_1_430 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_799_1_98 ec59007_799_1_430) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_98 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec59007_799_1_98 ec59007_799_1_430

private theorem ec59007_799_1_473 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_799_1_98 ec59007_799_1_430 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_799_1_98 ec59007_799_1_430 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec59007_799_1_98 ec59007_799_1_430

private theorem ec59007_799_1_474 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_799_1_466 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_799_1_466 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_799_1_466

private theorem ec59007_799_1_476 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_799_1_466

private theorem ec59007_799_1_477 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_466 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_799_1_466

private theorem ec59007_799_1_481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec59007_799_1_51 (ec59007_799_1_453 p) ec59007_799_1_51 (ec59007_799_1_453 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 260) ec59007_799_1_51 (ec59007_799_1_453 p)

private theorem ec59007_799_1_483 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_799_1_63 ec59007_799_1_456 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec59007_799_1_63 ec59007_799_1_456) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_63 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec59007_799_1_63 ec59007_799_1_456

private theorem ec59007_799_1_484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_346 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_343 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_346 p) (ec59007_799_1_343 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_346 p) → @LT.lt Real Real.instLT (ec59007_799_1_343 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_346 p) (ec59007_799_1_343 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_799_1_346 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_343 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_346 p) (ec59007_799_1_343 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_799_1_346 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_799_1_343 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_346 p) (ec59007_799_1_343 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_346 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_343 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_346 p) (ec59007_799_1_343 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_346 p) → @LE.le Real Real.instLE (ec59007_799_1_343 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_346 p) (ec59007_799_1_343 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_799_1_346 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_343 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_346 p) (ec59007_799_1_343 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_799_1_346 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_799_1_343 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_346 p) (ec59007_799_1_343 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_346 p) → @LE.le Real Real.instLE (ec59007_799_1_346 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_346 p) (ec59007_799_1_343 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_343 p) → @LE.le Real Real.instLE (ec59007_799_1_343 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_346 p) (ec59007_799_1_343 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_346 p) (ec59007_799_1_343 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_346 p) (ec59007_799_1_343 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_346 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_343 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_346 p) (ec59007_799_1_343 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_346 p) (ec59007_799_1_343 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_346 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_343 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_799_1_346 p) (ec59007_799_1_343 p)

private theorem ec59007_799_1_485 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_799_1_63 ec59007_799_1_456 ec59007_799_1_63 ec59007_799_1_456 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec59007_799_1_63 ec59007_799_1_456

private theorem ec59007_799_1_486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_446 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_151 (ec59007_799_1_446 p)

private theorem ec59007_799_1_487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_446 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_100 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_162 (ec59007_799_1_446 p)

private theorem ec59007_799_1_488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_446 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_100 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_159 (ec59007_799_1_446 p)

private theorem ec59007_799_1_490 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_799_1_63 ec59007_799_1_456 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec59007_799_1_63 ec59007_799_1_456) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_63 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec59007_799_1_63 ec59007_799_1_456

private theorem ec59007_799_1_491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec59007_799_1_51 (ec59007_799_1_453 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec59007_799_1_51 (ec59007_799_1_453 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_51 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 260) ec59007_799_1_51 (ec59007_799_1_453 p)

private theorem ec59007_799_1_493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec59007_799_1_51 (ec59007_799_1_453 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec59007_799_1_51 (ec59007_799_1_453 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_51 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 260) ec59007_799_1_51 (ec59007_799_1_453 p)

private theorem ec59007_799_1_494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_446 p) ec59007_799_1_100 (ec59007_799_1_446 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_158 (ec59007_799_1_446 p)

private theorem ec59007_799_1_497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_450 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_450 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_100 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_159 (ec59007_799_1_450 p)

private theorem ec59007_799_1_498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_482 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_482 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_799_1_482 p)

private theorem ec59007_799_1_499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_482 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_482 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_799_1_482 p)

private theorem ec59007_799_1_500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_450 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_450 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_100 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_162 (ec59007_799_1_450 p)

private theorem ec59007_799_1_501 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_489 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_489 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_799_1_489

private theorem ec59007_799_1_502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_450 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_450 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_151 (ec59007_799_1_450 p)

private theorem ec59007_799_1_503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_450 p) ec59007_799_1_100 (ec59007_799_1_450 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_158 (ec59007_799_1_450 p)

private theorem ec59007_799_1_504 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_489 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_489 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_799_1_489

private theorem ec59007_799_1_505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_495 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_495 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_799_1_495 p)

private theorem ec59007_799_1_506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec59007_799_1_325 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec59007_799_1_74 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec59007_799_1_325 p) (ec59007_799_1_74 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec59007_799_1_89 (ec59007_799_1_74 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

private theorem ec59007_799_1_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec59007_799_1_346 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 64) (ec59007_799_1_72 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec59007_799_1_346 p) (ec59007_799_1_72 p) Bool.false (nat_lit 64) (nat_lit 0) (ec59007_799_1_341 p)

private theorem ec59007_799_1_527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_799_1_365 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_799_1_371 p) (ec59007_799_1_30 p)

private theorem ec59007_799_1_528 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_799_1_167 ec59007_799_1_492 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_799_1_167 ec59007_799_1_492) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_167 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec59007_799_1_167 ec59007_799_1_492

private theorem ec59007_799_1_529 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_799_1_167 ec59007_799_1_492 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_799_1_167 ec59007_799_1_492 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec59007_799_1_167 ec59007_799_1_492

private theorem ec59007_799_1_531 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_799_1_167 ec59007_799_1_492 ec59007_799_1_167 ec59007_799_1_492 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec59007_799_1_167 ec59007_799_1_492

private theorem ec59007_799_1_532 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_799_1_167 ec59007_799_1_492 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_799_1_167 ec59007_799_1_492) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_167 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec59007_799_1_167 ec59007_799_1_492

private theorem ec59007_799_1_535 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_533 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_799_1_533 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_799_1_533

private theorem ec59007_799_1_536 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_799_1_533

private theorem ec59007_799_1_537 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_799_1_533 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_799_1_533 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_799_1_533

private theorem ec59007_799_1_538 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_533 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_799_1_533

private theorem ec59007_799_1_540 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_799_1_533 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_799_1_533 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_799_1_533 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_799_1_533

private theorem ec59007_799_1_541 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_799_1_116 ec59007_799_1_511 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_799_1_116 ec59007_799_1_511) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_116 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec59007_799_1_116 ec59007_799_1_511

private theorem ec59007_799_1_542 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_799_1_116 ec59007_799_1_511 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_799_1_116 ec59007_799_1_511 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec59007_799_1_116 ec59007_799_1_511

private theorem ec59007_799_1_544 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_799_1_116 ec59007_799_1_511 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_799_1_116 ec59007_799_1_511) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_116 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec59007_799_1_116 ec59007_799_1_511

private theorem ec59007_799_1_545 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_799_1_107 ec59007_799_1_509 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_799_1_107 ec59007_799_1_509) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_107 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec59007_799_1_107 ec59007_799_1_509

private theorem ec59007_799_1_546 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_799_1_116 ec59007_799_1_511 ec59007_799_1_116 ec59007_799_1_511 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec59007_799_1_116 ec59007_799_1_511

private theorem ec59007_799_1_548 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_799_1_107 ec59007_799_1_509 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_799_1_107 ec59007_799_1_509) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_107 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec59007_799_1_107 ec59007_799_1_509

private theorem ec59007_799_1_549 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_799_1_107 ec59007_799_1_509 ec59007_799_1_107 ec59007_799_1_509 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec59007_799_1_107 ec59007_799_1_509

private theorem ec59007_799_1_551 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_799_1_107 ec59007_799_1_509 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_799_1_107 ec59007_799_1_509 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec59007_799_1_107 ec59007_799_1_509

private theorem ec59007_799_1_552 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_550 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_550 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_799_1_550

private theorem ec59007_799_1_554 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_799_1_543 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_799_1_543 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_799_1_543

private theorem ec59007_799_1_555 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_550 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_550 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_799_1_550

private theorem ec59007_799_1_557 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_543 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_543 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_799_1_543

private theorem ec59007_799_1_558 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_543 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_543 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_799_1_543

private theorem ec59007_799_1_562 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_799_1_66 ec59007_799_1_521 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_799_1_66 ec59007_799_1_521) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec59007_799_1_66 ec59007_799_1_521

private theorem ec59007_799_1_563 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_799_1_66 ec59007_799_1_521 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_799_1_66 ec59007_799_1_521) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec59007_799_1_66 ec59007_799_1_521

private theorem ec59007_799_1_565 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_799_1_66 ec59007_799_1_521 ec59007_799_1_66 ec59007_799_1_521 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec59007_799_1_66 ec59007_799_1_521

private theorem ec59007_799_1_568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_522 p) ec59007_799_1_100 (ec59007_799_1_522 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_158 (ec59007_799_1_522 p)

private theorem ec59007_799_1_574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_522 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_522 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_100 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_162 (ec59007_799_1_522 p)

private theorem ec59007_799_1_575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_522 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_522 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_100 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_159 (ec59007_799_1_522 p)

private theorem ec59007_799_1_577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_522 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_522 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_151 (ec59007_799_1_522 p)

private theorem ec59007_799_1_578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_799_1_72 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_799_1_125 (ec59007_799_1_72 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec59007_799_1_125 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear_q842 ec59007_799_1_125 ec59007_799_1_89 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 ec59007_799_1_65))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt_q842 ec59007_799_1_65 (ec59007_799_1_1 p) (OAI.NumberTheory.ABC.Scale.mstar_pos_q842 (OAI.NumberTheory.ABC.Effective.Params.σ p))).1

private theorem ec59007_799_1_579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_573 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_573 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_799_1_573 p)

private theorem ec59007_799_1_580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_573 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_573 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_799_1_573 p)

private theorem ec59007_799_1_582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_799_1_96 (ec59007_799_1_526 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec59007_799_1_96 (ec59007_799_1_526 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_96 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec59007_799_1_96 (ec59007_799_1_526 p)

private theorem ec59007_799_1_586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_799_1_96 (ec59007_799_1_526 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_799_1_96 (ec59007_799_1_526 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec59007_799_1_96 (ec59007_799_1_526 p)

private theorem ec59007_799_1_587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_799_1_96 (ec59007_799_1_526 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec59007_799_1_96 (ec59007_799_1_526 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_96 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec59007_799_1_96 (ec59007_799_1_526 p)

private theorem ec59007_799_1_589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_799_1_96 (ec59007_799_1_526 p) ec59007_799_1_96 (ec59007_799_1_526 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec59007_799_1_96 (ec59007_799_1_526 p)

private theorem ec59007_799_1_590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_585 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_585 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_799_1_585 p)

private theorem ec59007_799_1_592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_585 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_585 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_799_1_585 p)

private theorem ec59007_799_1_593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_585 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_585 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_799_1_585 p)

private theorem ec59007_799_1_609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_799_1_42) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_799_1_251 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_799_1_527 p))

private theorem ec59007_799_1_613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115933188) ec59007_799_1_70 (ec59007_799_1_597 p) ec59007_799_1_70 (ec59007_799_1_597 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 115933188) ec59007_799_1_70 (ec59007_799_1_597 p)

private theorem ec59007_799_1_614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115933188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115933188) ec59007_799_1_70 (ec59007_799_1_597 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115933188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115933188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115933188) ec59007_799_1_70 (ec59007_799_1_597 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_70 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 115933188) ec59007_799_1_70 (ec59007_799_1_597 p)

private theorem ec59007_799_1_615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115933188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115933188) ec59007_799_1_70 (ec59007_799_1_597 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115933188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115933188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115933188) ec59007_799_1_70 (ec59007_799_1_597 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_70 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 115933188) ec59007_799_1_70 (ec59007_799_1_597 p)

private theorem ec59007_799_1_616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_325 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_74 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_799_1_325 p) (ec59007_799_1_74 p) (ec59007_799_1_506 p)

private theorem ec59007_799_1_619 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_799_1_89) ec59007_799_1_214 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_799_1_89)) (Nat.mul n ec59007_799_1_214) :=
  ec59007_799_1_536 ec59007_799_1_89 ec59007_799_1_214

private theorem ec59007_799_1_621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_612 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_612 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_612 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_799_1_612 p)

private theorem ec59007_799_1_622 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 ec59007_799_1_594 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_799_1_100 ec59007_799_1_594) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_100 d) :=
  ec59007_799_1_162 ec59007_799_1_594

private theorem ec59007_799_1_624 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 ec59007_799_1_594 ec59007_799_1_100 ec59007_799_1_594 :=
  ec59007_799_1_158 ec59007_799_1_594

private theorem ec59007_799_1_625 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 ec59007_799_1_594 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_799_1_100 ec59007_799_1_594) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_100 d) :=
  ec59007_799_1_159 ec59007_799_1_594

private theorem ec59007_799_1_626 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 ec59007_799_1_594 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 ec59007_799_1_594 d t :=
  ec59007_799_1_151 ec59007_799_1_594

private theorem ec59007_799_1_627 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_623 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_623 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_799_1_623

private theorem ec59007_799_1_630 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_623 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_799_1_623 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_799_1_623

private theorem ec59007_799_1_631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_600 p) ec59007_799_1_100 (ec59007_799_1_600 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_158 (ec59007_799_1_600 p)

private theorem ec59007_799_1_632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_600 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_600 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_151 (ec59007_799_1_600 p)

private theorem ec59007_799_1_634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_600 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_600 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_100 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_162 (ec59007_799_1_600 p)

private theorem ec59007_799_1_635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_600 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_600 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_100 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_159 (ec59007_799_1_600 p)

private theorem ec59007_799_1_636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_605 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_605 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_100 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_162 (ec59007_799_1_605 p)

private theorem ec59007_799_1_637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_605 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_605 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_100 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_159 (ec59007_799_1_605 p)

private theorem ec59007_799_1_638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_605 p) ec59007_799_1_100 (ec59007_799_1_605 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_158 (ec59007_799_1_605 p)

private theorem ec59007_799_1_639 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_605 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_605 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_151 (ec59007_799_1_605 p)

private theorem ec59007_799_1_640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_633 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_633 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_799_1_633 p)

private theorem ec59007_799_1_645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_644 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_644 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_799_1_644 p)

private theorem ec59007_799_1_646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_644 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_644 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_799_1_644 p)

private theorem ec59007_799_1_671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_799_1_168 (ec59007_799_1_656 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_799_1_168 (ec59007_799_1_656 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_168 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17763960) ec59007_799_1_168 (ec59007_799_1_656 p)

private theorem ec59007_799_1_673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_799_1_168 (ec59007_799_1_656 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_799_1_168 (ec59007_799_1_656 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17763960) ec59007_799_1_168 (ec59007_799_1_656 p)

private theorem ec59007_799_1_674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_799_1_168 (ec59007_799_1_656 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_799_1_168 (ec59007_799_1_656 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_168 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17763960) ec59007_799_1_168 (ec59007_799_1_656 p)

private theorem ec59007_799_1_675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_799_1_168 (ec59007_799_1_656 p) ec59007_799_1_168 (ec59007_799_1_656 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17763960) ec59007_799_1_168 (ec59007_799_1_656 p)

private theorem ec59007_799_1_676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_672 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_672 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_799_1_672 p)

private theorem ec59007_799_1_677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_672 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_672 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_672 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_799_1_672 p)

private theorem ec59007_799_1_679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_672 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_672 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_799_1_672 p)

private theorem ec59007_799_1_680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_672 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_672 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_799_1_672 p)

private theorem ec59007_799_1_681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (ec59007_799_1_571 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_428 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_571 p) (ec59007_799_1_428 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_799_1_571 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_799_1_428 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_571 p) (ec59007_799_1_428 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_571 p) → @LE.le Real Real.instLE (ec59007_799_1_571 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_571 p) (ec59007_799_1_428 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_428 p) → @LE.le Real Real.instLE (ec59007_799_1_428 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_571 p) (ec59007_799_1_428 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_571 p) (ec59007_799_1_428 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_571 p) (ec59007_799_1_428 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_571 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_428 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_571 p) (ec59007_799_1_428 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_571 p) (ec59007_799_1_428 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_571 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_428 p)))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_799_1_571 p) (ec59007_799_1_428 p)).2.2.2.2.2.2

private theorem ec59007_799_1_683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_672 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_672 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_672 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_799_1_672 p)

private theorem ec59007_799_1_684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_799_1_428 p) → @LE.le Real Real.instLE (ec59007_799_1_428 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_571 p) (ec59007_799_1_428 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_571 p) (ec59007_799_1_428 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_571 p) (ec59007_799_1_428 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_571 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_428 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_571 p) (ec59007_799_1_428 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_571 p) (ec59007_799_1_428 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_571 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_799_1_428 p))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_799_1_681 p).2.2.2

private theorem ec59007_799_1_693 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1604584448) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1604584448) ec59007_799_1_95 (ec59007_799_1_666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1604584448) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1604584448) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1604584448) ec59007_799_1_95 (ec59007_799_1_666 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_95 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1604584448) ec59007_799_1_95 (ec59007_799_1_666 p)

private theorem ec59007_799_1_694 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1604584448) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1604584448) ec59007_799_1_95 (ec59007_799_1_666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1604584448) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1604584448) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1604584448) ec59007_799_1_95 (ec59007_799_1_666 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1604584448) ec59007_799_1_95 (ec59007_799_1_666 p)

private theorem ec59007_799_1_695 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1604584448) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1604584448) ec59007_799_1_95 (ec59007_799_1_666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1604584448) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1604584448) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1604584448) ec59007_799_1_95 (ec59007_799_1_666 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_95 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1604584448) ec59007_799_1_95 (ec59007_799_1_666 p)

private theorem ec59007_799_1_697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1604584448) ec59007_799_1_95 (ec59007_799_1_666 p) ec59007_799_1_95 (ec59007_799_1_666 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1604584448) ec59007_799_1_95 (ec59007_799_1_666 p)

private theorem ec59007_799_1_698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (ec59007_799_1_335 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_799_1_401 p).1 (ec59007_799_1_32 p) (ec59007_799_1_609 p)

private theorem ec59007_799_1_699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_696 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_696 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_696 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_799_1_696 p)

private theorem ec59007_799_1_702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_696 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_696 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_799_1_696 p)

private theorem ec59007_799_1_703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_696 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_696 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_799_1_696 p)

private theorem ec59007_799_1_704 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_696 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_696 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_799_1_696 p)

private theorem ec59007_799_1_715 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_799_1_98 ec59007_799_1_430 ec59007_799_1_52 ec59007_799_1_337 :=
  ec59007_799_1_473 ec59007_799_1_52 ec59007_799_1_34 ec59007_799_1_337 ec59007_799_1_469

private theorem ec59007_799_1_716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec59007_799_1_150 (ec59007_799_1_688 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26532) ec59007_799_1_150 (ec59007_799_1_688 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_150 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 26532) ec59007_799_1_150 (ec59007_799_1_688 p)

private theorem ec59007_799_1_718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec59007_799_1_150 (ec59007_799_1_688 p) ec59007_799_1_150 (ec59007_799_1_688 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 26532) ec59007_799_1_150 (ec59007_799_1_688 p)

private theorem ec59007_799_1_719 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec59007_799_1_150 (ec59007_799_1_688 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26532) ec59007_799_1_150 (ec59007_799_1_688 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_150 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 26532) ec59007_799_1_150 (ec59007_799_1_688 p)

private theorem ec59007_799_1_720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec59007_799_1_150 (ec59007_799_1_688 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26532) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec59007_799_1_150 (ec59007_799_1_688 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 26532) ec59007_799_1_150 (ec59007_799_1_688 p)

private theorem ec59007_799_1_722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_717 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_717 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_799_1_717 p)

private theorem ec59007_799_1_724 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_717 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_717 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_799_1_717 p)

private theorem ec59007_799_1_725 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_717 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_717 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_717 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_799_1_717 p)

private theorem ec59007_799_1_727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_717 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_717 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_799_1_717 p)

private theorem ec59007_799_1_731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115933444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115933444) ec59007_799_1_93 (ec59007_799_1_708 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115933444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115933444) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115933444) ec59007_799_1_93 (ec59007_799_1_708 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_93 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 115933444) ec59007_799_1_93 (ec59007_799_1_708 p)

private theorem ec59007_799_1_732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115933444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115933444) ec59007_799_1_93 (ec59007_799_1_708 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115933444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115933444) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115933444) ec59007_799_1_93 (ec59007_799_1_708 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 115933444) ec59007_799_1_93 (ec59007_799_1_708 p)

private theorem ec59007_799_1_733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115933444) ec59007_799_1_93 (ec59007_799_1_708 p) ec59007_799_1_93 (ec59007_799_1_708 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 115933444) ec59007_799_1_93 (ec59007_799_1_708 p)

private theorem ec59007_799_1_734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115933444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115933444) ec59007_799_1_93 (ec59007_799_1_708 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115933444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115933444) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115933444) ec59007_799_1_93 (ec59007_799_1_708 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_93 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 115933444) ec59007_799_1_93 (ec59007_799_1_708 p)

private theorem ec59007_799_1_735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_730 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_730 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_799_1_730 p)

private theorem ec59007_799_1_736 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_696 p) ec59007_799_1_89 ec59007_799_1_181 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_696 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_799_1_89) (Nat.mul n ec59007_799_1_181) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_704 p ec59007_799_1_89 ec59007_799_1_181

private theorem ec59007_799_1_737 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_446 p) ec59007_799_1_48 (ec59007_799_1_360 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_486 p ec59007_799_1_48 (ec59007_799_1_44 p) (ec59007_799_1_360 p) (ec59007_799_1_494 p)

private theorem ec59007_799_1_738 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_799_1_63 ec59007_799_1_456 ec59007_799_1_28 ec59007_799_1_242 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec59007_799_1_63 ec59007_799_1_456 ec59007_799_1_28 ec59007_799_1_347 ec59007_799_1_242 ec59007_799_1_485

private theorem ec59007_799_1_739 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec59007_799_1_51 (ec59007_799_1_453 p) ec59007_799_1_2 (ec59007_799_1_205 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 260) ec59007_799_1_51 (ec59007_799_1_453 p) ec59007_799_1_2 (ec59007_799_1_346 p) (ec59007_799_1_205 p) (ec59007_799_1_481 p)

private theorem ec59007_799_1_740 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_450 p) ec59007_799_1_48 (ec59007_799_1_372 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_502 p ec59007_799_1_48 (ec59007_799_1_44 p) (ec59007_799_1_372 p) (ec59007_799_1_503 p)

private theorem ec59007_799_1_752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec59007_799_1_113 (ec59007_799_1_746 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec59007_799_1_113 (ec59007_799_1_746 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 16) ec59007_799_1_113 (ec59007_799_1_746 p)

private theorem ec59007_799_1_753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec59007_799_1_113 (ec59007_799_1_746 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec59007_799_1_113 (ec59007_799_1_746 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_113 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 16) ec59007_799_1_113 (ec59007_799_1_746 p)

private theorem ec59007_799_1_754 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec59007_799_1_113 (ec59007_799_1_746 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec59007_799_1_113 (ec59007_799_1_746 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_113 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 16) ec59007_799_1_113 (ec59007_799_1_746 p)

private theorem ec59007_799_1_755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec59007_799_1_113 (ec59007_799_1_746 p) ec59007_799_1_113 (ec59007_799_1_746 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 16) ec59007_799_1_113 (ec59007_799_1_746 p)

private theorem ec59007_799_1_766 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_799_1_167 ec59007_799_1_492 ec59007_799_1_104 ec59007_799_1_426 :=
  ec59007_799_1_529 ec59007_799_1_104 ec59007_799_1_41 ec59007_799_1_426 ec59007_799_1_531

private theorem ec59007_799_1_769 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_799_1_107 ec59007_799_1_509 ec59007_799_1_56 ec59007_799_1_454 :=
  ec59007_799_1_551 ec59007_799_1_56 ec59007_799_1_34 ec59007_799_1_454 ec59007_799_1_549

private theorem ec59007_799_1_770 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_799_1_116 ec59007_799_1_511 ec59007_799_1_55 ec59007_799_1_452 :=
  ec59007_799_1_542 ec59007_799_1_55 ec59007_799_1_40 ec59007_799_1_452 ec59007_799_1_546

private theorem ec59007_799_1_774 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_799_1_98 ec59007_799_1_430 ec59007_799_1_22 ec59007_799_1_230 :=
  ec59007_799_1_473 ec59007_799_1_22 ec59007_799_1_41 ec59007_799_1_230 ec59007_799_1_715

private theorem ec59007_799_1_775 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_799_1_66 ec59007_799_1_521 ec59007_799_1_3 ec59007_799_1_241 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec59007_799_1_66 ec59007_799_1_521 ec59007_799_1_3 ec59007_799_1_449 ec59007_799_1_241 ec59007_799_1_565

private theorem ec59007_799_1_779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_522 p) ec59007_799_1_48 (ec59007_799_1_455 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_577 p ec59007_799_1_48 (ec59007_799_1_142 p) (ec59007_799_1_455 p) (ec59007_799_1_568 p)

private theorem ec59007_799_1_782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_799_1_96 (ec59007_799_1_526 p) ec59007_799_1_67 (ec59007_799_1_472 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_586 p ec59007_799_1_67 (ec59007_799_1_106 p) (ec59007_799_1_472 p) (ec59007_799_1_589 p)

private theorem ec59007_799_1_790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_446 p) ec59007_799_1_13 ec59007_799_1_222 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_486 p ec59007_799_1_13 (ec59007_799_1_106 p) ec59007_799_1_222 (ec59007_799_1_737 p)

private theorem ec59007_799_1_794 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_450 p) ec59007_799_1_13 ec59007_799_1_222 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_502 p ec59007_799_1_13 (ec59007_799_1_142 p) ec59007_799_1_222 (ec59007_799_1_740 p)

private theorem ec59007_799_1_805 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115933188) ec59007_799_1_70 (ec59007_799_1_597 p) ec59007_799_1_29 ec59007_799_1_221 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 115933188) ec59007_799_1_70 (ec59007_799_1_597 p) ec59007_799_1_29 (ec59007_799_1_513 p) ec59007_799_1_221 (ec59007_799_1_613 p)

private theorem ec59007_799_1_806 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 ec59007_799_1_594 ec59007_799_1_48 ec59007_799_1_525 :=
  ec59007_799_1_626 ec59007_799_1_48 ec59007_799_1_38 ec59007_799_1_525 ec59007_799_1_624

private theorem ec59007_799_1_809 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_600 p) ec59007_799_1_48 (ec59007_799_1_465 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_632 p ec59007_799_1_48 (ec59007_799_1_349 p) (ec59007_799_1_465 p) (ec59007_799_1_631 p)

private theorem ec59007_799_1_812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_605 p) ec59007_799_1_48 (ec59007_799_1_360 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_639 p ec59007_799_1_48 ec59007_799_1_460 (ec59007_799_1_360 p) (ec59007_799_1_638 p)

private theorem ec59007_799_1_814 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_799_1_167 ec59007_799_1_492 ec59007_799_1_43 ec59007_799_1_338 :=
  ec59007_799_1_529 ec59007_799_1_43 ec59007_799_1_38 ec59007_799_1_338 ec59007_799_1_766

private theorem ec59007_799_1_819 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_799_1_107 ec59007_799_1_509 ec59007_799_1_17 ec59007_799_1_235 :=
  ec59007_799_1_551 ec59007_799_1_17 ec59007_799_1_347 ec59007_799_1_235 ec59007_799_1_769

private theorem ec59007_799_1_820 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_799_1_116 ec59007_799_1_511 ec59007_799_1_14 ec59007_799_1_208 :=
  ec59007_799_1_542 ec59007_799_1_14 ec59007_799_1_347 ec59007_799_1_208 ec59007_799_1_770

private theorem ec59007_799_1_823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_522 p) ec59007_799_1_13 ec59007_799_1_222 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_577 p ec59007_799_1_13 (ec59007_799_1_349 p) ec59007_799_1_222 (ec59007_799_1_779 p)

private theorem ec59007_799_1_824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_799_1_168 (ec59007_799_1_656 p) ec59007_799_1_103 (ec59007_799_1_530 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_673 p ec59007_799_1_103 ec59007_799_1_347 (ec59007_799_1_530 p) (ec59007_799_1_675 p)

private theorem ec59007_799_1_825 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_799_1_96 (ec59007_799_1_526 p) ec59007_799_1_10 (ec59007_799_1_414 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_586 p ec59007_799_1_10 ec59007_799_1_89 (ec59007_799_1_414 p) (ec59007_799_1_782 p)

private theorem ec59007_799_1_830 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115933188) ec59007_799_1_70 (ec59007_799_1_597 p)) ec59007_799_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_70 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_614 p (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115933188)) (ec59007_799_1_805 p)

private theorem ec59007_799_1_832 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1604584448) ec59007_799_1_95 (ec59007_799_1_666 p) ec59007_799_1_57 (ec59007_799_1_523 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_694 p ec59007_799_1_57 (ec59007_799_1_440 p) (ec59007_799_1_523 p) (ec59007_799_1_697 p)

private theorem ec59007_799_1_836 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_799_1_167 ec59007_799_1_492 ec59007_799_1_9 ec59007_799_1_200 :=
  ec59007_799_1_529 ec59007_799_1_9 ec59007_799_1_40 ec59007_799_1_200 ec59007_799_1_814

private theorem ec59007_799_1_839 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec59007_799_1_150 (ec59007_799_1_688 p) ec59007_799_1_92 (ec59007_799_1_651 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_720 p ec59007_799_1_92 (ec59007_799_1_132 p) (ec59007_799_1_651 p) (ec59007_799_1_718 p)

private theorem ec59007_799_1_840 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_605 p) ec59007_799_1_13 ec59007_799_1_222 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_639 p ec59007_799_1_13 (ec59007_799_1_106 p) ec59007_799_1_222 (ec59007_799_1_812 p)

private theorem ec59007_799_1_841 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 (ec59007_799_1_600 p) ec59007_799_1_13 ec59007_799_1_222 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_632 p ec59007_799_1_13 (ec59007_799_1_358 p) ec59007_799_1_222 (ec59007_799_1_809 p)

private theorem ec59007_799_1_842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115933444) ec59007_799_1_93 (ec59007_799_1_708 p) ec59007_799_1_69 (ec59007_799_1_595 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_732 p ec59007_799_1_69 (ec59007_799_1_440 p) (ec59007_799_1_595 p) (ec59007_799_1_733 p)

private theorem ec59007_799_1_845 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_799_1_100 ec59007_799_1_594 ec59007_799_1_13 ec59007_799_1_222 :=
  ec59007_799_1_626 ec59007_799_1_13 ec59007_799_1_460 ec59007_799_1_222 ec59007_799_1_806

private theorem ec59007_799_1_850 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_799_1_167 ec59007_799_1_492) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_799_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_167 (nat_lit 1)) :=
  ec59007_799_1_528 (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_799_1_836

private theorem ec59007_799_1_852 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec59007_799_1_113 (ec59007_799_1_746 p) ec59007_799_1_62 (ec59007_799_1_599 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_752 p ec59007_799_1_62 (ec59007_799_1_571 p) (ec59007_799_1_599 p) (ec59007_799_1_755 p)

private theorem ec59007_799_1_853 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_799_1_168 (ec59007_799_1_656 p) ec59007_799_1_49 (ec59007_799_1_468 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_673 p ec59007_799_1_49 ec59007_799_1_144 (ec59007_799_1_468 p) (ec59007_799_1_824 p)

private theorem ec59007_799_1_858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1604584448) ec59007_799_1_95 (ec59007_799_1_666 p) ec59007_799_1_20 ec59007_799_1_213 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_694 p ec59007_799_1_20 (ec59007_799_1_447 p) ec59007_799_1_213 (ec59007_799_1_832 p)

private theorem ec59007_799_1_863 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec59007_799_1_150 (ec59007_799_1_688 p) ec59007_799_1_45 (ec59007_799_1_462 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_720 p ec59007_799_1_45 (ec59007_799_1_447 p) (ec59007_799_1_462 p) (ec59007_799_1_839 p)

private theorem ec59007_799_1_864 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115933444) ec59007_799_1_93 (ec59007_799_1_708 p) ec59007_799_1_26 ec59007_799_1_204 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_732 p ec59007_799_1_26 (ec59007_799_1_513 p) ec59007_799_1_204 (ec59007_799_1_842 p)

private theorem ec59007_799_1_867 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1604584448) ec59007_799_1_95 (ec59007_799_1_666 p)) ec59007_799_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_95 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_695 p (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1604584448)) (ec59007_799_1_858 p)

private theorem ec59007_799_1_868 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_799_1_168 (ec59007_799_1_656 p)) ec59007_799_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_168 ec59007_799_1_25) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_674 p ec59007_799_1_25 ec59007_799_1_89 (ec59007_799_1_421 p) (ec59007_799_1_853 p)

private theorem ec59007_799_1_869 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_799_1_168 (ec59007_799_1_656 p) ec59007_799_1_25 (ec59007_799_1_421 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_673 p ec59007_799_1_25 ec59007_799_1_89 (ec59007_799_1_421 p) (ec59007_799_1_853 p)

private theorem ec59007_799_1_871 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec59007_799_1_113 (ec59007_799_1_746 p) ec59007_799_1_8 ec59007_799_1_216 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_752 p ec59007_799_1_8 (ec59007_799_1_513 p) ec59007_799_1_216 (ec59007_799_1_852 p)

private theorem ec59007_799_1_873 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec59007_799_1_113 (ec59007_799_1_746 p)) (ec59007_799_1_513 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_113 ec59007_799_1_8) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_753 p ec59007_799_1_8 (ec59007_799_1_513 p) ec59007_799_1_216 (ec59007_799_1_852 p)

private theorem ec59007_799_1_876 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec59007_799_1_150 (ec59007_799_1_688 p) ec59007_799_1_0 ec59007_799_1_227 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_720 p ec59007_799_1_0 (ec59007_799_1_358 p) ec59007_799_1_227 (ec59007_799_1_863 p)

private theorem ec59007_799_1_894 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)

private theorem ec59007_799_1_895 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_547 (ec59007_799_1_893 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)

private theorem ec59007_799_1_897 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)

private theorem ec59007_799_1_898 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688131321629309388718080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688131321629309388718080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688131321629309388718080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)

private theorem ec59007_799_1_899 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_799_1_896 p)

private theorem ec59007_799_1_900 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_799_1_896 p)

private theorem ec59007_799_1_901 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_799_1_896 p)

private theorem ec59007_799_1_902 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_799_1_896 p)

private theorem ec59007_799_1_903 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_799_1_896 p)

private theorem ec59007_799_1_904 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_799_1_896 p)

private theorem ec59007_799_1_905 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_799_1_896 p)

private theorem ec59007_799_1_906 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_799_1_896 p)

private theorem ec59007_799_1_907 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_799_1_896 p)

private theorem ec59007_799_1_908 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) ec59007_799_1_89 ec59007_799_1_559 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_799_1_89) (Nat.mul n ec59007_799_1_559) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_899 p ec59007_799_1_89 ec59007_799_1_559

private theorem ec59007_799_1_909 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_799_1_449 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec59007_799_1_66 ec59007_799_1_521 (Nat.add ec59007_799_1_252 ec59007_799_1_328) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_799_1_449 (nat_lit 0) (ec59007_799_1_88 ec59007_799_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_799_1_561) (ec59007_799_1_563 ec59007_799_1_3 ec59007_799_1_449 ec59007_799_1_241 ec59007_799_1_565) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_799_1_561 ec59007_799_1_252 ec59007_799_1_328 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_799_1_561 ec59007_799_1_160 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_799_1_561 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_799_1_89 (nat_lit 0) ec59007_799_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_799_1_561) (ec59007_799_1_562 (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_799_1_775) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_799_1_561 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec59007_799_1_89) ec59007_799_1_449 ec59007_799_1_152 ec59007_799_1_171 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_799_1_561 ec59007_799_1_89 ec59007_799_1_114 (nat_lit 10000000000) (ec59007_799_1_563 (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_799_1_775)) (ec59007_799_1_562 ec59007_799_1_3 ec59007_799_1_449 ec59007_799_1_241 ec59007_799_1_565) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec59007_799_1_449 ec59007_799_1_89 Bool.false (nat_lit 10000000000) (nat_lit 0) ec59007_799_1_418)))

private theorem ec59007_799_1_910 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_799_1_64 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_799_1_449 (ec59007_799_1_64 p) ec59007_799_1_909 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec59007_799_1_912 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_799_1_324 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_799_1_339 p).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_799_1_74 p) (ec59007_799_1_325 p) ((ec59007_799_1_50 p).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_799_1_64 p) (ec59007_799_1_16 p) (ec59007_799_1_910 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_799_1_16 p) (ec59007_799_1_64 p) (ec59007_799_1_84 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_799_1_325 p) (ec59007_799_1_74 p) (ec59007_799_1_506 p)))

private theorem ec59007_799_1_913 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_343 p) (ec59007_799_1_72 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_799_1_420 p).1 (ec59007_799_1_912 p) (ec59007_799_1_578 p)

private theorem ec59007_799_1_916 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_534 (ec59007_799_1_891 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_534 (ec59007_799_1_518 p) (ec59007_799_1_891 p) (ec59007_799_1_895 p)

private theorem ec59007_799_1_917 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_524 (ec59007_799_1_889 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_524 (ec59007_799_1_344 p) (ec59007_799_1_889 p) (ec59007_799_1_916 p)

private theorem ec59007_799_1_918 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_516 (ec59007_799_1_888 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_516 (ec59007_799_1_109 p) (ec59007_799_1_888 p) (ec59007_799_1_917 p)

private theorem ec59007_799_1_919 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_109 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_516) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_516 (ec59007_799_1_109 p) (ec59007_799_1_888 p) (ec59007_799_1_917 p)

private theorem ec59007_799_1_920 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (ec59007_799_1_109 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_516) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_516 (ec59007_799_1_109 p) (ec59007_799_1_888 p) (ec59007_799_1_917 p)

private theorem ec59007_799_1_921 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_799_1_533 (Nat.add ec59007_799_1_432 ec59007_799_1_661) (Bool.or Bool.true Bool.true) :=
  ec59007_799_1_540 ec59007_799_1_432 ec59007_799_1_661 Bool.true Bool.true (ec59007_799_1_537 ec59007_799_1_413 Bool.true (nat_lit 12799) (ec59007_799_1_535 ec59007_799_1_117 ec59007_799_1_77 ec59007_799_1_260 ec59007_799_1_302 (ec59007_799_1_619 (nat_lit 69) ec59007_799_1_850) (ec59007_799_1_538 ec59007_799_1_40 ec59007_799_1_278 (nat_lit 100) (ec59007_799_1_532 ec59007_799_1_9 ec59007_799_1_40 ec59007_799_1_200 ec59007_799_1_814)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec59007_799_1_116 ec59007_799_1_511 (Nat.add ec59007_799_1_375 ec59007_799_1_406) ec59007_799_1_117 ec59007_799_1_77 (Nat.mul (nat_lit 69) ec59007_799_1_174) (Nat.mul (nat_lit 100) ec59007_799_1_285) (ec59007_799_1_552 ec59007_799_1_89 ec59007_799_1_174 (nat_lit 69) (ec59007_799_1_541 (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_799_1_820)) (ec59007_799_1_555 ec59007_799_1_40 ec59007_799_1_285 (nat_lit 100) (ec59007_799_1_544 ec59007_799_1_55 ec59007_799_1_40 ec59007_799_1_452 ec59007_799_1_546)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_799_1_550 ec59007_799_1_375 ec59007_799_1_406 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_799_1_550 ec59007_799_1_117 ec59007_799_1_370 ec59007_799_1_225 ec59007_799_1_275 (ec59007_799_1_555 ec59007_799_1_89 ec59007_799_1_177 (nat_lit 69) (ec59007_799_1_544 (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_799_1_820)) (ec59007_799_1_552 ec59007_799_1_347 ec59007_799_1_203 (nat_lit 100) (ec59007_799_1_541 ec59007_799_1_14 ec59007_799_1_347 ec59007_799_1_208 ec59007_799_1_770)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_799_1_550 ec59007_799_1_386 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_799_1_550 ec59007_799_1_347 ec59007_799_1_40 ec59007_799_1_209 ec59007_799_1_277 (ec59007_799_1_544 ec59007_799_1_14 ec59007_799_1_347 ec59007_799_1_208 ec59007_799_1_770) (ec59007_799_1_541 ec59007_799_1_55 ec59007_799_1_40 ec59007_799_1_452 ec59007_799_1_546) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec59007_799_1_540 ec59007_799_1_448 ec59007_799_1_520 Bool.true Bool.false (ec59007_799_1_537 ec59007_799_1_436 Bool.true (nat_lit 99) (ec59007_799_1_535 ec59007_799_1_146 ec59007_799_1_73 ec59007_799_1_266 ec59007_799_1_334 (ec59007_799_1_619 (nat_lit 20493) ec59007_799_1_850) (ec59007_799_1_538 ec59007_799_1_41 ec59007_799_1_316 (nat_lit 1280) (ec59007_799_1_532 ec59007_799_1_104 ec59007_799_1_41 ec59007_799_1_426 ec59007_799_1_531)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec59007_799_1_98 ec59007_799_1_430 (Nat.add ec59007_799_1_424 ec59007_799_1_425) ec59007_799_1_146 ec59007_799_1_73 (Nat.mul (nat_lit 20493) ec59007_799_1_176) (Nat.mul (nat_lit 1280) ec59007_799_1_243) (ec59007_799_1_477 ec59007_799_1_89 ec59007_799_1_176 (nat_lit 20493) (ec59007_799_1_471 (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_799_1_774)) (ec59007_799_1_476 ec59007_799_1_41 ec59007_799_1_243 (nat_lit 1280) (ec59007_799_1_470 ec59007_799_1_22 ec59007_799_1_41 ec59007_799_1_230 ec59007_799_1_715)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_799_1_466 ec59007_799_1_424 ec59007_799_1_425 Bool.true Bool.false (ec59007_799_1_474 ec59007_799_1_393 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_799_1_466 ec59007_799_1_146 ec59007_799_1_81 ec59007_799_1_219 ec59007_799_1_292 (ec59007_799_1_476 ec59007_799_1_89 ec59007_799_1_163 (nat_lit 20493) (ec59007_799_1_470 (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_799_1_774)) (ec59007_799_1_477 ec59007_799_1_34 ec59007_799_1_276 (nat_lit 12800) (ec59007_799_1_471 ec59007_799_1_52 ec59007_799_1_34 ec59007_799_1_337 ec59007_799_1_469)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec59007_799_1_107 ec59007_799_1_509 (Nat.add ec59007_799_1_400 ec59007_799_1_431) ec59007_799_1_146 ec59007_799_1_81 (Nat.mul (nat_lit 20493) ec59007_799_1_180) (Nat.mul (nat_lit 12800) ec59007_799_1_279) (ec59007_799_1_557 ec59007_799_1_89 ec59007_799_1_180 (nat_lit 20493) (ec59007_799_1_548 (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_799_1_819)) (ec59007_799_1_558 ec59007_799_1_34 ec59007_799_1_279 (nat_lit 12800) (ec59007_799_1_545 ec59007_799_1_56 ec59007_799_1_34 ec59007_799_1_454 ec59007_799_1_549)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_799_1_543 ec59007_799_1_400 ec59007_799_1_431 Bool.true Bool.false (ec59007_799_1_554 ec59007_799_1_382 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_799_1_543 ec59007_799_1_117 ec59007_799_1_370 ec59007_799_1_238 ec59007_799_1_256 (ec59007_799_1_558 ec59007_799_1_89 ec59007_799_1_156 (nat_lit 69) (ec59007_799_1_545 (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_799_1_819)) (ec59007_799_1_557 ec59007_799_1_347 ec59007_799_1_236 (nat_lit 100) (ec59007_799_1_548 ec59007_799_1_17 ec59007_799_1_347 ec59007_799_1_235 ec59007_799_1_769)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec59007_799_1_554 ec59007_799_1_415 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_799_1_543 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec59007_799_1_347) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_799_1_34) ec59007_799_1_261 ec59007_799_1_295 (ec59007_799_1_558 ec59007_799_1_347 ec59007_799_1_212 (nat_lit 594) (ec59007_799_1_545 ec59007_799_1_17 ec59007_799_1_347 ec59007_799_1_235 ec59007_799_1_769)) (ec59007_799_1_557 ec59007_799_1_34 ec59007_799_1_257 (nat_lit 256) (ec59007_799_1_548 ec59007_799_1_56 ec59007_799_1_34 ec59007_799_1_454 ec59007_799_1_549)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)))))) (ec59007_799_1_474 ec59007_799_1_394 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_799_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_799_1_34) ec59007_799_1_41 ec59007_799_1_290 ec59007_799_1_232 (ec59007_799_1_476 ec59007_799_1_34 ec59007_799_1_259 (nat_lit 10) (ec59007_799_1_470 ec59007_799_1_52 ec59007_799_1_34 ec59007_799_1_337 ec59007_799_1_469)) (ec59007_799_1_471 ec59007_799_1_22 ec59007_799_1_41 ec59007_799_1_230 ec59007_799_1_715) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))))))))) (ec59007_799_1_537 ec59007_799_1_514 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_799_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_799_1_79 ec59007_799_1_41) ec59007_799_1_38 ec59007_799_1_437 ec59007_799_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec59007_799_1_533 ec59007_799_1_79 ec59007_799_1_41 ec59007_799_1_291 ec59007_799_1_317 (ec59007_799_1_536 ec59007_799_1_40 ec59007_799_1_267 (nat_lit 10) (ec59007_799_1_528 ec59007_799_1_9 ec59007_799_1_40 ec59007_799_1_200 ec59007_799_1_814)) (ec59007_799_1_528 ec59007_799_1_104 ec59007_799_1_41 ec59007_799_1_426 ec59007_799_1_531)) (ec59007_799_1_532 ec59007_799_1_43 ec59007_799_1_38 ec59007_799_1_338 ec59007_799_1_766) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))))))

private theorem ec59007_799_1_922 :
    @LT.lt Real Real.instLT ec59007_799_1_135 ec59007_799_1_78 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec59007_799_1_167 ec59007_799_1_492 (Nat.add ec59007_799_1_432 ec59007_799_1_661) ec59007_799_1_135 ec59007_799_1_78 (Nat.mul (nat_lit 5865) ec59007_799_1_228) (Nat.mul (nat_lit 256) ec59007_799_1_301) (ec59007_799_1_538 ec59007_799_1_89 ec59007_799_1_228 (nat_lit 5865) (ec59007_799_1_532 (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_799_1_836)) (ec59007_799_1_536 ec59007_799_1_38 ec59007_799_1_301 (nat_lit 256) (ec59007_799_1_528 ec59007_799_1_43 ec59007_799_1_38 ec59007_799_1_338 ec59007_799_1_766)) (nat_lit 499) ((by decide +kernel)) ec59007_799_1_921

private theorem ec59007_799_1_923 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec59007_799_1_109 p))) (Nat.mul (nat_lit 10000) ec59007_799_1_712) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_907 p (ec59007_799_1_109 p) ec59007_799_1_712 (nat_lit 10000) (ec59007_799_1_919 p)

private theorem ec59007_799_1_924 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_799_1_623 (Nat.add ec59007_799_1_217 ec59007_799_1_300) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_799_1_623 ec59007_799_1_135 ec59007_799_1_78 ec59007_799_1_217 ec59007_799_1_300 (ec59007_799_1_627 ec59007_799_1_89 ec59007_799_1_172 (nat_lit 5865) (ec59007_799_1_622 (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec59007_799_1_845)) (ec59007_799_1_630 ec59007_799_1_38 ec59007_799_1_273 (nat_lit 256) (ec59007_799_1_625 ec59007_799_1_48 ec59007_799_1_38 ec59007_799_1_525 ec59007_799_1_624)) ec59007_799_1_922

private theorem ec59007_799_1_925 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_799_1_623 ec59007_799_1_411 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_799_1_623 (Nat.add ec59007_799_1_398 ec59007_799_1_411) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_799_1_623 ec59007_799_1_398 ec59007_799_1_411 Bool.true Bool.false ec59007_799_1_924

private theorem ec59007_799_1_926 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_512 (ec59007_799_1_887 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_512 (ec59007_799_1_373 p) (ec59007_799_1_887 p) (ec59007_799_1_918 p)

private theorem ec59007_799_1_927 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_373 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_512) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_512 (ec59007_799_1_373 p) (ec59007_799_1_887 p) (ec59007_799_1_918 p)

private theorem ec59007_799_1_928 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (ec59007_799_1_373 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_512) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_512 (ec59007_799_1_373 p) (ec59007_799_1_887 p) (ec59007_799_1_918 p)

private theorem ec59007_799_1_929 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_799_1_623 (Nat.add ec59007_799_1_398 ec59007_799_1_411) (Bool.or Bool.true Bool.false) :=
  ec59007_799_1_925 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_799_1_623 ec59007_799_1_385 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_799_1_623 ec59007_799_1_38 ec59007_799_1_460 ec59007_799_1_271 ec59007_799_1_211 (ec59007_799_1_622 ec59007_799_1_48 ec59007_799_1_38 ec59007_799_1_525 ec59007_799_1_624) (ec59007_799_1_625 ec59007_799_1_13 ec59007_799_1_460 ec59007_799_1_222 ec59007_799_1_806) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec59007_799_1_449 Bool.false (nat_lit 10000000000) (nat_lit 1) ec59007_799_1_418)))

private theorem ec59007_799_1_930 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (ec59007_799_1_373 p) ec59007_799_1_710 → @Eq Real (ec59007_799_1_373 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec59007_799_1_109 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_723 ec59007_799_1_710) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_904 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec59007_799_1_109 p)) (ec59007_799_1_373 p) ec59007_799_1_723 ec59007_799_1_710 (ec59007_799_1_923 p)

private theorem ec59007_799_1_931 :
    @LT.lt Real Real.instLT ec59007_799_1_135 ec59007_799_1_467 :=
  ec59007_799_1_189 ec59007_799_1_594 ec59007_799_1_539 ec59007_799_1_135 ec59007_799_1_467 ec59007_799_1_231 ec59007_799_1_286 (ec59007_799_1_630 ec59007_799_1_89 ec59007_799_1_178 (nat_lit 5865) (ec59007_799_1_625 (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec59007_799_1_845)) (ec59007_799_1_627 ec59007_799_1_460 ec59007_799_1_202 (nat_lit 256) (ec59007_799_1_622 ec59007_799_1_13 ec59007_799_1_460 ec59007_799_1_222 ec59007_799_1_806)) (nat_lit 0) ((by decide +kernel)) ec59007_799_1_929

private theorem ec59007_799_1_932 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_799_1_373 p))) (Nat.mul (nat_lit 65536) ec59007_799_1_711) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_907 p (ec59007_799_1_373 p) ec59007_799_1_711 (nat_lit 65536) (ec59007_799_1_927 p)

private theorem ec59007_799_1_933 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_644 p) (Nat.add ec59007_799_1_217 ec59007_799_1_300) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_799_1_644 p) ec59007_799_1_135 ec59007_799_1_467 ec59007_799_1_217 ec59007_799_1_300 (ec59007_799_1_646 p ec59007_799_1_89 ec59007_799_1_172 (nat_lit 5865) (ec59007_799_1_636 p (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_799_1_840 p))) (ec59007_799_1_645 p ec59007_799_1_460 ec59007_799_1_273 (nat_lit 256) (ec59007_799_1_637 p ec59007_799_1_48 ec59007_799_1_460 (ec59007_799_1_360 p) (ec59007_799_1_638 p))) ec59007_799_1_931

private theorem ec59007_799_1_934 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (ec59007_799_1_106 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_508) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_508 (ec59007_799_1_106 p) (ec59007_799_1_885 p) (ec59007_799_1_926 p)

private theorem ec59007_799_1_935 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_508 (ec59007_799_1_885 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_508 (ec59007_799_1_106 p) (ec59007_799_1_885 p) (ec59007_799_1_926 p)

private theorem ec59007_799_1_936 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_106 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_508) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_508 (ec59007_799_1_106 p) (ec59007_799_1_885 p) (ec59007_799_1_926 p)

private theorem ec59007_799_1_937 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_644 p) ec59007_799_1_411 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_644 p) (Nat.add ec59007_799_1_398 ec59007_799_1_411) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_799_1_644 p) ec59007_799_1_398 ec59007_799_1_411 Bool.true Bool.false (ec59007_799_1_933 p)

private theorem ec59007_799_1_938 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_352 p) ec59007_799_1_122) ec59007_799_1_761 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_799_1_373 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_352 p) ec59007_799_1_122) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_713 ec59007_799_1_761) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_900 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_799_1_373 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_352 p) ec59007_799_1_122) ec59007_799_1_713 ec59007_799_1_761 (ec59007_799_1_932 p)

private theorem ec59007_799_1_939 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_799_1_106 p))) (Nat.mul (nat_lit 300) ec59007_799_1_707) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_907 p (ec59007_799_1_106 p) ec59007_799_1_707 (nat_lit 300) (ec59007_799_1_936 p)

private theorem ec59007_799_1_940 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_644 p) (Nat.add ec59007_799_1_398 ec59007_799_1_411) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_937 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_799_1_644 p) ec59007_799_1_385 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_799_1_644 p) ec59007_799_1_460 (ec59007_799_1_106 p) ec59007_799_1_271 ec59007_799_1_211 (ec59007_799_1_636 p ec59007_799_1_48 ec59007_799_1_460 (ec59007_799_1_360 p) (ec59007_799_1_638 p)) (ec59007_799_1_637 p ec59007_799_1_13 (ec59007_799_1_106 p) ec59007_799_1_222 (ec59007_799_1_812 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec59007_799_1_449 (ec59007_799_1_64 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec59007_799_1_909)))

private theorem ec59007_799_1_941 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_374 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_496) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_496 (ec59007_799_1_374 p) (ec59007_799_1_884 p) (ec59007_799_1_935 p)

private theorem ec59007_799_1_942 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (ec59007_799_1_374 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_496) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_496 (ec59007_799_1_374 p) (ec59007_799_1_884 p) (ec59007_799_1_935 p)

private theorem ec59007_799_1_943 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_496 (ec59007_799_1_884 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_496 (ec59007_799_1_374 p) (ec59007_799_1_884 p) (ec59007_799_1_935 p)

private theorem ec59007_799_1_944 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (ec59007_799_1_374 p) ec59007_799_1_701 → @Eq Real (ec59007_799_1_374 p) (ec59007_799_1_153 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_709 ec59007_799_1_701) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_904 p (ec59007_799_1_153 p) (ec59007_799_1_374 p) ec59007_799_1_709 ec59007_799_1_701 (ec59007_799_1_939 p)

private theorem ec59007_799_1_945 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_799_1_135 (ec59007_799_1_164 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_189 (ec59007_799_1_605 p) ec59007_799_1_539 ec59007_799_1_135 (ec59007_799_1_164 p) ec59007_799_1_231 ec59007_799_1_286 (ec59007_799_1_645 p ec59007_799_1_89 ec59007_799_1_178 (nat_lit 5865) (ec59007_799_1_637 p (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_799_1_840 p))) (ec59007_799_1_646 p (ec59007_799_1_106 p) ec59007_799_1_202 (nat_lit 256) (ec59007_799_1_636 p ec59007_799_1_13 (ec59007_799_1_106 p) ec59007_799_1_222 (ec59007_799_1_812 p))) (nat_lit 0) ((by decide +kernel)) (ec59007_799_1_940 p)

private theorem ec59007_799_1_946 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_482 p) (Nat.add ec59007_799_1_217 ec59007_799_1_284) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_799_1_482 p) ec59007_799_1_135 (ec59007_799_1_164 p) ec59007_799_1_217 ec59007_799_1_284 (ec59007_799_1_498 p ec59007_799_1_89 ec59007_799_1_172 (nat_lit 5865) (ec59007_799_1_487 p (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_799_1_790 p))) (ec59007_799_1_499 p (ec59007_799_1_106 p) ec59007_799_1_211 (nat_lit 256) (ec59007_799_1_488 p ec59007_799_1_13 (ec59007_799_1_106 p) ec59007_799_1_222 (ec59007_799_1_737 p))) (ec59007_799_1_945 p)

private theorem ec59007_799_1_947 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_799_1_374 p))) (Nat.mul (nat_lit 65536) ec59007_799_1_700) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_907 p (ec59007_799_1_374 p) ec59007_799_1_700 (nat_lit 65536) (ec59007_799_1_941 p)

private theorem ec59007_799_1_948 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_585 p) (Nat.add ec59007_799_1_258 ec59007_799_1_304) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_799_1_585 p) ec59007_799_1_135 (ec59007_799_1_164 p) ec59007_799_1_258 ec59007_799_1_304 (ec59007_799_1_592 p ec59007_799_1_89 ec59007_799_1_220 (nat_lit 5865) (ec59007_799_1_582 p ec59007_799_1_10 ec59007_799_1_89 (ec59007_799_1_414 p) (ec59007_799_1_782 p))) (ec59007_799_1_590 p (ec59007_799_1_106 p) ec59007_799_1_262 (nat_lit 256) (ec59007_799_1_587 p ec59007_799_1_67 (ec59007_799_1_106 p) (ec59007_799_1_472 p) (ec59007_799_1_589 p))) (ec59007_799_1_945 p)

private theorem ec59007_799_1_949 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_482 p) ec59007_799_1_402 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_482 p) (Nat.add ec59007_799_1_376 ec59007_799_1_402) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_799_1_482 p) ec59007_799_1_376 ec59007_799_1_402 Bool.true Bool.false (ec59007_799_1_946 p)

private theorem ec59007_799_1_950 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_585 p) (Nat.mul (Nat.succ (nat_lit 299)) ec59007_799_1_417) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_593 p ec59007_799_1_417 Bool.true (nat_lit 299) (ec59007_799_1_948 p)

private theorem ec59007_799_1_951 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_585 p) ec59007_799_1_408 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_585 p) (Nat.add ec59007_799_1_433 ec59007_799_1_408) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_799_1_585 p) ec59007_799_1_433 ec59007_799_1_408 Bool.true Bool.false (ec59007_799_1_950 p)

private theorem ec59007_799_1_952 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_482 p) (Nat.add ec59007_799_1_376 ec59007_799_1_402) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_949 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_799_1_482 p) ec59007_799_1_377 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_799_1_482 p) (ec59007_799_1_106 p) (ec59007_799_1_44 p) ec59007_799_1_202 ec59007_799_1_273 (ec59007_799_1_487 p ec59007_799_1_13 (ec59007_799_1_106 p) ec59007_799_1_222 (ec59007_799_1_737 p)) (ec59007_799_1_488 p ec59007_799_1_48 (ec59007_799_1_44 p) (ec59007_799_1_360 p) (ec59007_799_1_494 p)) (ec59007_799_1_313 p)))

private theorem ec59007_799_1_953 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_439 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_479) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_479 (ec59007_799_1_439 p) (ec59007_799_1_883 p) (ec59007_799_1_943 p)

private theorem ec59007_799_1_954 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_479 (ec59007_799_1_883 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_479 (ec59007_799_1_439 p) (ec59007_799_1_883 p) (ec59007_799_1_943 p)

private theorem ec59007_799_1_955 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (ec59007_799_1_439 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_479) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_479 (ec59007_799_1_439 p) (ec59007_799_1_883 p) (ec59007_799_1_943 p)

private theorem ec59007_799_1_956 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_585 p) (Nat.add ec59007_799_1_433 ec59007_799_1_408) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_951 p (ec59007_799_1_593 p ec59007_799_1_380 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_799_1_585 p) (ec59007_799_1_153 p) (ec59007_799_1_374 p) ec59007_799_1_309 ec59007_799_1_173 (ec59007_799_1_592 p (ec59007_799_1_106 p) ec59007_799_1_283 (nat_lit 300) (ec59007_799_1_582 p ec59007_799_1_67 (ec59007_799_1_106 p) (ec59007_799_1_472 p) (ec59007_799_1_589 p))) (ec59007_799_1_587 p (nat_lit 1) (ec59007_799_1_374 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec59007_799_1_825 p)) (ec59007_799_1_314 p)))

private theorem ec59007_799_1_957 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_799_1_135 (ec59007_799_1_108 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_189 (ec59007_799_1_446 p) (Nat.add ec59007_799_1_376 ec59007_799_1_402) ec59007_799_1_135 (ec59007_799_1_108 p) ec59007_799_1_231 ec59007_799_1_299 (ec59007_799_1_499 p ec59007_799_1_89 ec59007_799_1_178 (nat_lit 5865) (ec59007_799_1_488 p (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_799_1_790 p))) (ec59007_799_1_498 p (ec59007_799_1_44 p) ec59007_799_1_271 (nat_lit 256) (ec59007_799_1_487 p ec59007_799_1_48 (ec59007_799_1_44 p) (ec59007_799_1_360 p) (ec59007_799_1_494 p))) (nat_lit 0) ((by decide +kernel)) (ec59007_799_1_952 p)

private theorem ec59007_799_1_958 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_495 p) (Nat.add ec59007_799_1_217 ec59007_799_1_300) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_799_1_495 p) ec59007_799_1_135 (ec59007_799_1_108 p) ec59007_799_1_217 ec59007_799_1_300 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_799_1_495 p) ec59007_799_1_89 ec59007_799_1_172 (nat_lit 5865) (ec59007_799_1_500 p (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_799_1_794 p))) (ec59007_799_1_505 p (ec59007_799_1_44 p) ec59007_799_1_273 (nat_lit 256) (ec59007_799_1_497 p ec59007_799_1_48 (ec59007_799_1_44 p) (ec59007_799_1_372 p) (ec59007_799_1_503 p))) (ec59007_799_1_957 p)

private theorem ec59007_799_1_959 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_355 p) ec59007_799_1_122) ec59007_799_1_757 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_799_1_374 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_355 p) ec59007_799_1_122) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_706 ec59007_799_1_757) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_900 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_799_1_374 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_355 p) ec59007_799_1_122) ec59007_799_1_706 ec59007_799_1_757 (ec59007_799_1_947 p)

private theorem ec59007_799_1_960 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_495 p) ec59007_799_1_405 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_495 p) (Nat.add ec59007_799_1_398 ec59007_799_1_405) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_799_1_495 p) ec59007_799_1_398 ec59007_799_1_405 Bool.true Bool.false (ec59007_799_1_958 p)

private theorem ec59007_799_1_961 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_799_1_136 (ec59007_799_1_392 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec59007_799_1_96 (ec59007_799_1_526 p) (Nat.add ec59007_799_1_433 ec59007_799_1_408) ec59007_799_1_136 (ec59007_799_1_392 p) (Nat.mul (nat_lit 439875) ec59007_799_1_201) (Nat.mul (nat_lit 64) ec59007_799_1_185) (ec59007_799_1_590 p ec59007_799_1_89 ec59007_799_1_201 (nat_lit 439875) (ec59007_799_1_587 p ec59007_799_1_10 ec59007_799_1_89 (ec59007_799_1_414 p) (ec59007_799_1_782 p))) (ec59007_799_1_592 p (ec59007_799_1_374 p) ec59007_799_1_185 (nat_lit 64) (ec59007_799_1_582 p (nat_lit 1) (ec59007_799_1_374 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec59007_799_1_825 p))) (nat_lit 3) ((by decide +kernel)) (ec59007_799_1_956 p)

private theorem ec59007_799_1_962 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_495 p) (Nat.add ec59007_799_1_398 ec59007_799_1_405) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_960 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_799_1_495 p) ec59007_799_1_389 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_799_1_495 p) (ec59007_799_1_142 p) (ec59007_799_1_82 p) ec59007_799_1_202 ec59007_799_1_271 (ec59007_799_1_500 p ec59007_799_1_13 (ec59007_799_1_142 p) ec59007_799_1_222 (ec59007_799_1_740 p)) (ec59007_799_1_500 p ec59007_799_1_48 (ec59007_799_1_44 p) (ec59007_799_1_372 p) (ec59007_799_1_503 p)) (ec59007_799_1_71 p)))

private theorem ec59007_799_1_963 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (ec59007_799_1_128 p (ec59007_799_1_344 p)) ec59007_799_1_804 → @Eq Real (ec59007_799_1_439 p) (ec59007_799_1_128 p (ec59007_799_1_344 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_691 ec59007_799_1_804) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_902 p (ec59007_799_1_439 p) (ec59007_799_1_128 p (ec59007_799_1_344 p)) ec59007_799_1_691 ec59007_799_1_804 (ec59007_799_1_953 p)

private theorem ec59007_799_1_964 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_799_1_194 p) ec59007_799_1_170 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_189 (ec59007_799_1_450 p) (ec59007_799_1_399 ec59007_799_1_405) (ec59007_799_1_194 p) ec59007_799_1_170 ec59007_799_1_284 ec59007_799_1_231 (ec59007_799_1_505 p (ec59007_799_1_142 p) ec59007_799_1_211 (nat_lit 256) (ec59007_799_1_497 p ec59007_799_1_13 (ec59007_799_1_142 p) ec59007_799_1_222 (ec59007_799_1_740 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec59007_799_1_495 p) ec59007_799_1_135 ec59007_799_1_231 (ec59007_799_1_505 p ec59007_799_1_89 ec59007_799_1_178 (nat_lit 5865) (ec59007_799_1_497 p (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_799_1_794 p)))) (nat_lit 0) ((by decide +kernel)) (ec59007_799_1_962 p)

private theorem ec59007_799_1_965 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_588 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_475) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_475 (ec59007_799_1_588 p) (ec59007_799_1_879 p) (ec59007_799_1_954 p)

private theorem ec59007_799_1_966 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_475 (ec59007_799_1_879 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_475 (ec59007_799_1_588 p) (ec59007_799_1_879 p) (ec59007_799_1_954 p)

private theorem ec59007_799_1_967 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (ec59007_799_1_588 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_475) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_475 (ec59007_799_1_588 p) (ec59007_799_1_879 p) (ec59007_799_1_954 p)

private theorem ec59007_799_1_968 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_672 p) (Nat.add ec59007_799_1_310 ec59007_799_1_280) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_677 p ec59007_799_1_136 (ec59007_799_1_392 p) ec59007_799_1_310 ec59007_799_1_280 (ec59007_799_1_676 p ec59007_799_1_89 ec59007_799_1_263 (nat_lit 439875) (ec59007_799_1_671 p ec59007_799_1_25 ec59007_799_1_89 (ec59007_799_1_421 p) (ec59007_799_1_853 p))) (ec59007_799_1_679 p (ec59007_799_1_374 p) ec59007_799_1_244 (nat_lit 64) (ec59007_799_1_674 p (nat_lit 1) (ec59007_799_1_374 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec59007_799_1_869 p))) (ec59007_799_1_961 p)

private theorem ec59007_799_1_969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_573 p) (Nat.add ec59007_799_1_299 ec59007_799_1_217) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_799_1_573 p) (ec59007_799_1_194 p) ec59007_799_1_170 ec59007_799_1_299 ec59007_799_1_217 (ec59007_799_1_579 p (ec59007_799_1_142 p) ec59007_799_1_271 (nat_lit 256) (ec59007_799_1_574 p ec59007_799_1_48 (ec59007_799_1_142 p) (ec59007_799_1_455 p) (ec59007_799_1_568 p))) (ec59007_799_1_579 p ec59007_799_1_89 ec59007_799_1_172 (nat_lit 5865) (ec59007_799_1_574 p (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_799_1_823 p))) (ec59007_799_1_964 p)

private theorem ec59007_799_1_970 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_672 p) (Nat.mul (Nat.succ (nat_lit 9)) ec59007_799_1_419) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_680 p ec59007_799_1_419 Bool.true (nat_lit 9) (ec59007_799_1_968 p)

private theorem ec59007_799_1_971 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_573 p) ec59007_799_1_402 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_573 p) (Nat.add ec59007_799_1_397 ec59007_799_1_402) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_799_1_573 p) ec59007_799_1_397 ec59007_799_1_402 Bool.true Bool.false (ec59007_799_1_969 p)

private theorem ec59007_799_1_972 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_672 p) ec59007_799_1_323 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_672 p) (Nat.add ec59007_799_1_434 ec59007_799_1_323) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_683 p ec59007_799_1_434 ec59007_799_1_323 Bool.true Bool.true (ec59007_799_1_970 p)

private theorem ec59007_799_1_973 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_573 p) (Nat.add ec59007_799_1_397 ec59007_799_1_402) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_971 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_799_1_573 p) ec59007_799_1_377 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_799_1_573 p) (ec59007_799_1_349 p) (ec59007_799_1_142 p) ec59007_799_1_202 ec59007_799_1_273 (ec59007_799_1_574 p ec59007_799_1_13 (ec59007_799_1_349 p) ec59007_799_1_222 (ec59007_799_1_779 p)) (ec59007_799_1_575 p ec59007_799_1_48 (ec59007_799_1_142 p) (ec59007_799_1_455 p) (ec59007_799_1_568 p)) (ec59007_799_1_616 p)))

private theorem ec59007_799_1_974 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_672 p) (Nat.add ec59007_799_1_434 ec59007_799_1_323) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_972 p (ec59007_799_1_680 p ec59007_799_1_297 Bool.true (nat_lit 4370077) (ec59007_799_1_677 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_799_1_89 (nat_lit 0) ec59007_799_1_287 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_799_1_672 p)) (ec59007_799_1_868 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec59007_799_1_975 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (ec59007_799_1_439 p) ec59007_799_1_692 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_588 p) (ec59007_799_1_439 p)) (Nat.add ec59007_799_1_687 ec59007_799_1_692) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_906 p (ec59007_799_1_588 p) (ec59007_799_1_439 p) ec59007_799_1_687 ec59007_799_1_692 (ec59007_799_1_967 p)

private theorem ec59007_799_1_976 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_518 p) ec59007_799_1_359) ec59007_799_1_785 → @LE.le Real Real.instLE (ec59007_799_1_588 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_518 p) ec59007_799_1_359) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_686 ec59007_799_1_785) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_901 p (ec59007_799_1_588 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_518 p) ec59007_799_1_359) ec59007_799_1_686 ec59007_799_1_785 (ec59007_799_1_965 p)

private theorem ec59007_799_1_977 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_464 (ec59007_799_1_877 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_464 (ec59007_799_1_690 p) (ec59007_799_1_877 p) (ec59007_799_1_966 p)

private theorem ec59007_799_1_978 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (ec59007_799_1_690 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_464) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_464 (ec59007_799_1_690 p) (ec59007_799_1_877 p) (ec59007_799_1_966 p)

private theorem ec59007_799_1_979 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_690 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_464) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_464 (ec59007_799_1_690 p) (ec59007_799_1_877 p) (ec59007_799_1_966 p)

private theorem ec59007_799_1_980 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_799_1_364 p) ec59007_799_1_170 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_189 (ec59007_799_1_522 p) (ec59007_799_1_412 ec59007_799_1_402) (ec59007_799_1_364 p) ec59007_799_1_170 ec59007_799_1_284 ec59007_799_1_231 (ec59007_799_1_580 p (ec59007_799_1_349 p) ec59007_799_1_211 (nat_lit 256) (ec59007_799_1_575 p ec59007_799_1_13 (ec59007_799_1_349 p) ec59007_799_1_222 (ec59007_799_1_779 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec59007_799_1_573 p) ec59007_799_1_135 ec59007_799_1_231 (ec59007_799_1_580 p ec59007_799_1_89 ec59007_799_1_178 (nat_lit 5865) (ec59007_799_1_575 p (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_799_1_823 p)))) (nat_lit 0) ((by decide +kernel)) (ec59007_799_1_973 p)

private theorem ec59007_799_1_981 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_799_1_373 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec59007_799_1_109 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_723 ec59007_799_1_710) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_930 p (ec59007_799_1_928 p)

private theorem ec59007_799_1_982 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_723 ec59007_799_1_710) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_981 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_799_1_53 p) ec59007_799_1_61 ((by decide +kernel))).2.2.1

private theorem ec59007_799_1_983 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_633 p) (Nat.add ec59007_799_1_299 ec59007_799_1_217) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_799_1_633 p) (ec59007_799_1_364 p) ec59007_799_1_170 ec59007_799_1_299 ec59007_799_1_217 (ec59007_799_1_640 p (ec59007_799_1_349 p) ec59007_799_1_271 (nat_lit 256) (ec59007_799_1_634 p ec59007_799_1_48 (ec59007_799_1_349 p) (ec59007_799_1_465 p) (ec59007_799_1_631 p))) (ec59007_799_1_640 p ec59007_799_1_89 ec59007_799_1_172 (nat_lit 5865) (ec59007_799_1_634 p (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_799_1_841 p))) (ec59007_799_1_980 p)

private theorem ec59007_799_1_984 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_633 p) ec59007_799_1_404 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_633 p) (Nat.add ec59007_799_1_397 ec59007_799_1_404) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_799_1_633 p) ec59007_799_1_397 ec59007_799_1_404 Bool.true Bool.false (ec59007_799_1_983 p)

private theorem ec59007_799_1_985 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_588 p) (ec59007_799_1_439 p)) ec59007_799_1_799 → @Eq Real (ec59007_799_1_690 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_588 p) (ec59007_799_1_439 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_682 ec59007_799_1_799) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_902 p (ec59007_799_1_690 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_588 p) (ec59007_799_1_439 p)) ec59007_799_1_682 ec59007_799_1_799 (ec59007_799_1_979 p)

private theorem ec59007_799_1_986 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_110 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_457) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_457 (ec59007_799_1_110 p) (ec59007_799_1_874 p) (ec59007_799_1_977 p)

private theorem ec59007_799_1_987 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (ec59007_799_1_110 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_457) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_457 (ec59007_799_1_110 p) (ec59007_799_1_874 p) (ec59007_799_1_977 p)

private theorem ec59007_799_1_988 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_457 (ec59007_799_1_874 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_457 (ec59007_799_1_110 p) (ec59007_799_1_874 p) (ec59007_799_1_977 p)

private theorem ec59007_799_1_989 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_633 p) (Nat.add ec59007_799_1_397 ec59007_799_1_404) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_984 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_799_1_633 p) ec59007_799_1_383 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_799_1_633 p) (ec59007_799_1_357 p) (ec59007_799_1_358 p) ec59007_799_1_273 ec59007_799_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec59007_799_1_633 p) (ec59007_799_1_349 p) ec59007_799_1_273 (ec59007_799_1_635 p ec59007_799_1_48 (ec59007_799_1_349 p) (ec59007_799_1_465 p) (ec59007_799_1_631 p))) (ec59007_799_1_635 p ec59007_799_1_13 (ec59007_799_1_358 p) ec59007_799_1_222 (ec59007_799_1_809 p)) (ec59007_799_1_342 p)))

private theorem ec59007_799_1_990 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.mul (Nat.succ (nat_lit 5153960755199)) ec59007_799_1_810) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_905 p ec59007_799_1_810 Bool.false (nat_lit 5153960755199) (ec59007_799_1_982 p)

private theorem ec59007_799_1_991 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_672 p) (Nat.add ec59007_799_1_564 ec59007_799_1_517) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_683 p ec59007_799_1_564 ec59007_799_1_517 Bool.true Bool.true (ec59007_799_1_683 p ec59007_799_1_340 ec59007_799_1_459 Bool.false Bool.true (ec59007_799_1_680 p ec59007_799_1_321 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_799_1_672 p) ec59007_799_1_144 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_799_1_305 (nat_lit 0) (ec59007_799_1_671 p ec59007_799_1_49 ec59007_799_1_144 (ec59007_799_1_468 p) (ec59007_799_1_824 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_799_1_672 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec59007_799_1_144 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)))) (ec59007_799_1_680 p ec59007_799_1_443 Bool.true (nat_lit 4095) (ec59007_799_1_677 p ec59007_799_1_367 ec59007_799_1_121 ec59007_799_1_329 ec59007_799_1_307 (ec59007_799_1_676 p ec59007_799_1_347 ec59007_799_1_322 (nat_lit 10) (ec59007_799_1_671 p ec59007_799_1_103 ec59007_799_1_347 (ec59007_799_1_530 p) (ec59007_799_1_675 p))) (ec59007_799_1_679 p ec59007_799_1_89 ec59007_799_1_287 (nat_lit 7) (ec59007_799_1_868 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec59007_799_1_63 ec59007_799_1_456 (Nat.add ec59007_799_1_226 ec59007_799_1_179) ec59007_799_1_367 ec59007_799_1_121 (Nat.mul (nat_lit 10) ec59007_799_1_188) (Nat.mul (nat_lit 7) ec59007_799_1_97) (ec59007_799_1_504 ec59007_799_1_347 ec59007_799_1_188 (nat_lit 10) (ec59007_799_1_483 ec59007_799_1_28 ec59007_799_1_347 ec59007_799_1_242 ec59007_799_1_485)) (ec59007_799_1_501 ec59007_799_1_89 ec59007_799_1_97 (nat_lit 7) (ec59007_799_1_490 (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec59007_799_1_738)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_799_1_489 ec59007_799_1_370 ec59007_799_1_147 ec59007_799_1_226 ec59007_799_1_179 (ec59007_799_1_501 ec59007_799_1_347 ec59007_799_1_166 (nat_lit 100) (ec59007_799_1_490 ec59007_799_1_28 ec59007_799_1_347 ec59007_799_1_242 ec59007_799_1_485)) (ec59007_799_1_504 ec59007_799_1_89 ec59007_799_1_101 (nat_lit 70) (ec59007_799_1_483 (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec59007_799_1_738)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2))))) (ec59007_799_1_974 p)

private theorem ec59007_799_1_992 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_799_1_135 (ec59007_799_1_387 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_189 (ec59007_799_1_600 p) (ec59007_799_1_412 ec59007_799_1_404) ec59007_799_1_135 (ec59007_799_1_387 p) ec59007_799_1_231 ec59007_799_1_286 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_799_1_633 p) ec59007_799_1_89 ec59007_799_1_178 (nat_lit 5865) (ec59007_799_1_635 p (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_799_1_841 p))) (ec59007_799_1_640 p (ec59007_799_1_358 p) ec59007_799_1_202 (nat_lit 256) (ec59007_799_1_634 p ec59007_799_1_13 (ec59007_799_1_358 p) ec59007_799_1_222 (ec59007_799_1_809 p))) (nat_lit 0) ((by decide +kernel)) (ec59007_799_1_989 p)

private theorem ec59007_799_1_993 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_33 p)) ec59007_799_1_665 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_110 p) (ec59007_799_1_33 p))) (Nat.add ec59007_799_1_669 ec59007_799_1_665) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_799_1_896 p) (ec59007_799_1_110 p) (ec59007_799_1_33 p) ec59007_799_1_669 ec59007_799_1_665 (ec59007_799_1_986 p)

private theorem ec59007_799_1_994 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (ec59007_799_1_344 p) ec59007_799_1_721 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_110 p) (ec59007_799_1_344 p)) (Nat.add ec59007_799_1_670 ec59007_799_1_721) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_906 p (ec59007_799_1_110 p) (ec59007_799_1_344 p) ec59007_799_1_670 ec59007_799_1_721 (ec59007_799_1_987 p)

private theorem ec59007_799_1_995 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_312 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_444) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_444 (ec59007_799_1_312 p) (ec59007_799_1_870 p) (ec59007_799_1_988 p)

private theorem ec59007_799_1_996 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (ec59007_799_1_312 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_444) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_444 (ec59007_799_1_312 p) (ec59007_799_1_870 p) (ec59007_799_1_988 p)

private theorem ec59007_799_1_997 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_444 (ec59007_799_1_870 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_444 (ec59007_799_1_312 p) (ec59007_799_1_870 p) (ec59007_799_1_988 p)

private theorem ec59007_799_1_998 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_799_1_435 (ec59007_799_1_374 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec59007_799_1_168 (ec59007_799_1_656 p) (Nat.add ec59007_799_1_564 ec59007_799_1_517) ec59007_799_1_435 (ec59007_799_1_374 p) (Nat.add ec59007_799_1_308 ec59007_799_1_333) (ec59007_799_1_195 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_799_1_672 p) ec59007_799_1_144 ec59007_799_1_369 ec59007_799_1_308 ec59007_799_1_333 (ec59007_799_1_674 p ec59007_799_1_49 ec59007_799_1_144 (ec59007_799_1_468 p) (ec59007_799_1_824 p)) (ec59007_799_1_679 p ec59007_799_1_347 ec59007_799_1_320 (nat_lit 64) (ec59007_799_1_674 p ec59007_799_1_103 ec59007_799_1_347 (ec59007_799_1_530 p) (ec59007_799_1_675 p)))) (ec59007_799_1_671 p (nat_lit 1) (ec59007_799_1_374 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec59007_799_1_869 p)) (nat_lit 639) ((by decide +kernel)) (ec59007_799_1_991 p)

private theorem ec59007_799_1_999 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_717 p) (Nat.add ec59007_799_1_264 ec59007_799_1_298) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_799_1_717 p) ec59007_799_1_135 (ec59007_799_1_387 p) ec59007_799_1_264 ec59007_799_1_298 (ec59007_799_1_727 p ec59007_799_1_89 ec59007_799_1_223 (nat_lit 5865) (ec59007_799_1_716 p (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26532)) (ec59007_799_1_876 p))) (ec59007_799_1_724 p (ec59007_799_1_358 p) ec59007_799_1_255 (nat_lit 256) (ec59007_799_1_719 p ec59007_799_1_0 (ec59007_799_1_358 p) ec59007_799_1_227 (ec59007_799_1_863 p))) (ec59007_799_1_992 p)

private theorem ec59007_799_1_1000 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_717 p) ec59007_799_1_620 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_717 p) (Nat.add ec59007_799_1_416 ec59007_799_1_620) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_725 p ec59007_799_1_416 ec59007_799_1_620 Bool.true Bool.false (ec59007_799_1_999 p)

private theorem ec59007_799_1_1001 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (ec59007_799_1_690 p) ec59007_799_1_678 → @LT.lt Real Real.instLT (ec59007_799_1_312 p) (ec59007_799_1_690 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_668 ec59007_799_1_678) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_900 p (ec59007_799_1_312 p) (ec59007_799_1_690 p) ec59007_799_1_668 ec59007_799_1_678 (ec59007_799_1_995 p)

private theorem ec59007_799_1_1002 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_438 (ec59007_799_1_865 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_438 (ec59007_799_1_33 p) (ec59007_799_1_865 p) (ec59007_799_1_997 p)

private theorem ec59007_799_1_1003 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (ec59007_799_1_33 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_438) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_438 (ec59007_799_1_33 p) (ec59007_799_1_865 p) (ec59007_799_1_997 p)

private theorem ec59007_799_1_1004 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_33 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_438) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_438 (ec59007_799_1_33 p) (ec59007_799_1_865 p) (ec59007_799_1_997 p)

private theorem ec59007_799_1_1005 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_799_1_355 p) ec59007_799_1_130 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_799_1_355 p) ec59007_799_1_130) (ec59007_799_1_374 p) ec59007_799_1_435 (ec59007_799_1_59 (nat_lit 64) (ec59007_799_1_355 p) ec59007_799_1_89 ((ec59007_799_1_311 p).1 (ec59007_799_1_910 p))) (ec59007_799_1_998 p)

private theorem ec59007_799_1_1006 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_799_1_130 (ec59007_799_1_355 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_799_1_355 p) ec59007_799_1_130 (ec59007_799_1_1005 p)

private theorem ec59007_799_1_1007 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (ec59007_799_1_35 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_427) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_427 (ec59007_799_1_35 p) (ec59007_799_1_862 p) (ec59007_799_1_1002 p)

private theorem ec59007_799_1_1008 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_35 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_427) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_427 (ec59007_799_1_35 p) (ec59007_799_1_862 p) (ec59007_799_1_1002 p)

private theorem ec59007_799_1_1009 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_427 (ec59007_799_1_862 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_427 (ec59007_799_1_35 p) (ec59007_799_1_862 p) (ec59007_799_1_1002 p)

private theorem ec59007_799_1_1010 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 995) (ec59007_799_1_35 p)) (Nat.mul (nat_lit 995) ec59007_799_1_659) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_899 p (ec59007_799_1_35 p) ec59007_799_1_659 (nat_lit 995) (ec59007_799_1_1007 p)

private theorem ec59007_799_1_1011 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec59007_799_1_35 p))) (Nat.mul (nat_lit 1000) ec59007_799_1_660) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_907 p (ec59007_799_1_35 p) ec59007_799_1_660 (nat_lit 1000) (ec59007_799_1_1008 p)

private theorem ec59007_799_1_1012 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_717 p) (Nat.add ec59007_799_1_416 ec59007_799_1_620) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1000 p (ec59007_799_1_725 p ec59007_799_1_353 ec59007_799_1_515 Bool.false Bool.false (ec59007_799_1_722 p ec59007_799_1_332 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_799_1_717 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_799_1_132 p) (nat_lit 0) ec59007_799_1_319 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_799_1_717 p)) (ec59007_799_1_719 p ec59007_799_1_92 (ec59007_799_1_132 p) (ec59007_799_1_651 p) (ec59007_799_1_718 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_799_1_144 (ec59007_799_1_132 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec59007_799_1_144 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec59007_799_1_89 (ec59007_799_1_72 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (ec59007_799_1_1 p)).2 (ec59007_799_1_578 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)))) (ec59007_799_1_722 p ec59007_799_1_507 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_799_1_717 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_358 p) (ec59007_799_1_132 p)) (ec59007_799_1_447 p) ec59007_799_1_429 ec59007_799_1_294 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_799_1_717 p) (ec59007_799_1_358 p) (ec59007_799_1_132 p) ec59007_799_1_269 ec59007_799_1_318 (ec59007_799_1_716 p ec59007_799_1_0 (ec59007_799_1_358 p) ec59007_799_1_227 (ec59007_799_1_863 p)) (ec59007_799_1_716 p ec59007_799_1_92 (ec59007_799_1_132 p) (ec59007_799_1_651 p) (ec59007_799_1_718 p))) (ec59007_799_1_719 p ec59007_799_1_45 (ec59007_799_1_447 p) (ec59007_799_1_462 p) (ec59007_799_1_839 p)) ((ec59007_799_1_420 p).2.2.2.2.2.2.2.2.2.2.1 (ec59007_799_1_913 p)))))

private theorem ec59007_799_1_1013 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_351 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_423) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_423 (ec59007_799_1_351 p) (ec59007_799_1_857 p) (ec59007_799_1_1009 p)

private theorem ec59007_799_1_1014 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_423 (ec59007_799_1_857 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_423 (ec59007_799_1_351 p) (ec59007_799_1_857 p) (ec59007_799_1_1009 p)

private theorem ec59007_799_1_1015 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (ec59007_799_1_351 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_423) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_423 (ec59007_799_1_351 p) (ec59007_799_1_857 p) (ec59007_799_1_1009 p)

private theorem ec59007_799_1_1016 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_110 p) (ec59007_799_1_344 p)) (Nat.add ec59007_799_1_670 ec59007_799_1_721) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_994 p (ec59007_799_1_894 p ec59007_799_1_524 (ec59007_799_1_344 p) (ec59007_799_1_889 p) (ec59007_799_1_916 p))

private theorem ec59007_799_1_1017 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_799_1_374 p) (ec59007_799_1_153 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_709 ec59007_799_1_701) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_944 p (ec59007_799_1_942 p)

private theorem ec59007_799_1_1018 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_709 ec59007_799_1_701) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1017 p (ec59007_799_1_314 p)

private theorem ec59007_799_1_1019 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (ec59007_799_1_351 p) ec59007_799_1_657 → @Eq Real (ec59007_799_1_351 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec59007_799_1_35 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_663 ec59007_799_1_657) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_904 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec59007_799_1_35 p)) (ec59007_799_1_351 p) ec59007_799_1_663 ec59007_799_1_657 (ec59007_799_1_1011 p)

private theorem ec59007_799_1_1020 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (ec59007_799_1_33 p) ec59007_799_1_664 → @Eq Real (ec59007_799_1_33 p) (ec59007_799_1_351 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_658 ec59007_799_1_664) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_904 p (ec59007_799_1_351 p) (ec59007_799_1_33 p) ec59007_799_1_658 ec59007_799_1_664 (ec59007_799_1_1013 p)

private theorem ec59007_799_1_1021 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_799_1_135 (ec59007_799_1_458 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 26532) ec59007_799_1_150 (ec59007_799_1_688 p) (Nat.add ec59007_799_1_416 ec59007_799_1_620) ec59007_799_1_135 (ec59007_799_1_458 p) (Nat.mul (nat_lit 5865) ec59007_799_1_215) (Nat.mul (nat_lit 256) ec59007_799_1_296) (ec59007_799_1_724 p ec59007_799_1_89 ec59007_799_1_215 (nat_lit 5865) (ec59007_799_1_719 p (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26532)) (ec59007_799_1_876 p))) (ec59007_799_1_727 p (ec59007_799_1_447 p) ec59007_799_1_296 (nat_lit 256) (ec59007_799_1_716 p ec59007_799_1_45 (ec59007_799_1_447 p) (ec59007_799_1_462 p) (ec59007_799_1_839 p))) (nat_lit 0) ((by decide +kernel)) (ec59007_799_1_1012 p)

private theorem ec59007_799_1_1022 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (ec59007_799_1_352 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_396) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_396 (ec59007_799_1_352 p) (ec59007_799_1_851 p) (ec59007_799_1_1014 p)

private theorem ec59007_799_1_1023 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_396 (ec59007_799_1_851 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_396 (ec59007_799_1_352 p) (ec59007_799_1_851 p) (ec59007_799_1_1014 p)

private theorem ec59007_799_1_1024 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_352 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_396) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_396 (ec59007_799_1_352 p) (ec59007_799_1_851 p) (ec59007_799_1_1014 p)

private theorem ec59007_799_1_1025 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_799_1_807) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_905 p ec59007_799_1_807 Bool.false (nat_lit 65535) (ec59007_799_1_1018 p)

private theorem ec59007_799_1_1026 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_696 p) (Nat.add ec59007_799_1_237 ec59007_799_1_281) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_699 p ec59007_799_1_135 (ec59007_799_1_458 p) ec59007_799_1_237 ec59007_799_1_281 (ec59007_799_1_703 p ec59007_799_1_89 ec59007_799_1_154 (nat_lit 5865) (ec59007_799_1_693 p (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1604584448)) (ec59007_799_1_858 p))) (ec59007_799_1_704 p (ec59007_799_1_447 p) ec59007_799_1_233 (nat_lit 256) (ec59007_799_1_695 p ec59007_799_1_20 (ec59007_799_1_447 p) ec59007_799_1_213 (ec59007_799_1_832 p))) (ec59007_799_1_1021 p)

private theorem ec59007_799_1_1027 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_696 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_799_1_384) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_702 p ec59007_799_1_384 Bool.true (nat_lit 65535) (ec59007_799_1_1026 p)

private theorem ec59007_799_1_1028 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_696 p) ec59007_799_1_478 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_696 p) (Nat.add ec59007_799_1_410 ec59007_799_1_478) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_799_1_696 p) ec59007_799_1_410 ec59007_799_1_478 Bool.true Bool.true (ec59007_799_1_1027 p)

private theorem ec59007_799_1_1029 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) ec59007_799_1_122 ec59007_799_1_576 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_352 p) ec59007_799_1_122) (Nat.add ec59007_799_1_654 ec59007_799_1_576) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_906 p (ec59007_799_1_352 p) ec59007_799_1_122 ec59007_799_1_654 ec59007_799_1_576 (ec59007_799_1_1022 p)

private theorem ec59007_799_1_1030 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (ec59007_799_1_381 p) ec59007_799_1_653 → @Eq Real (ec59007_799_1_381 p) (ec59007_799_1_352 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_655 ec59007_799_1_653) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_904 p (ec59007_799_1_352 p) (ec59007_799_1_381 p) ec59007_799_1_655 ec59007_799_1_653 (ec59007_799_1_1024 p)

private theorem ec59007_799_1_1031 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (ec59007_799_1_381 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_388) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_388 (ec59007_799_1_381 p) (ec59007_799_1_846 p) (ec59007_799_1_1023 p)

private theorem ec59007_799_1_1032 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_388 (ec59007_799_1_846 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_388 (ec59007_799_1_381 p) (ec59007_799_1_846 p) (ec59007_799_1_1023 p)

private theorem ec59007_799_1_1033 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_381 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_388) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_388 (ec59007_799_1_381 p) (ec59007_799_1_846 p) (ec59007_799_1_1023 p)

private theorem ec59007_799_1_1034 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) ec59007_799_1_813 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_808 ec59007_799_1_813) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_903 p ec59007_799_1_808 ec59007_799_1_813 Bool.false Bool.false (ec59007_799_1_1025 p)

private theorem ec59007_799_1_1035 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (ec59007_799_1_35 p) ec59007_799_1_659 → @LE.le Real Real.instLE (ec59007_799_1_381 p) (ec59007_799_1_35 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_652 ec59007_799_1_659) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_901 p (ec59007_799_1_381 p) (ec59007_799_1_35 p) ec59007_799_1_652 ec59007_799_1_659 (ec59007_799_1_1033 p)

private theorem ec59007_799_1_1036 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (ec59007_799_1_355 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_362) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_362 (ec59007_799_1_355 p) (ec59007_799_1_831 p) (ec59007_799_1_1032 p)

private theorem ec59007_799_1_1037 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_362 (ec59007_799_1_831 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_362 (ec59007_799_1_355 p) (ec59007_799_1_831 p) (ec59007_799_1_1032 p)

private theorem ec59007_799_1_1038 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_355 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_362) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_362 (ec59007_799_1_355 p) (ec59007_799_1_831 p) (ec59007_799_1_1032 p)

private theorem ec59007_799_1_1039 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) ec59007_799_1_122 ec59007_799_1_576 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_355 p) ec59007_799_1_122) (Nat.add ec59007_799_1_650 ec59007_799_1_576) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_906 p (ec59007_799_1_355 p) ec59007_799_1_122 ec59007_799_1_650 ec59007_799_1_576 (ec59007_799_1_1036 p)

private theorem ec59007_799_1_1040 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (ec59007_799_1_390 p) ec59007_799_1_647 → @Eq Real (ec59007_799_1_390 p) (ec59007_799_1_355 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_649 ec59007_799_1_647) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_904 p (ec59007_799_1_355 p) (ec59007_799_1_390 p) ec59007_799_1_649 ec59007_799_1_647 (ec59007_799_1_1038 p)

private theorem ec59007_799_1_1041 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_350 (ec59007_799_1_817 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_350 (ec59007_799_1_390 p) (ec59007_799_1_817 p) (ec59007_799_1_1037 p)

private theorem ec59007_799_1_1042 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_390 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_350) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_350 (ec59007_799_1_390 p) (ec59007_799_1_817 p) (ec59007_799_1_1037 p)

private theorem ec59007_799_1_1043 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (ec59007_799_1_390 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_350) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_350 (ec59007_799_1_390 p) (ec59007_799_1_817 p) (ec59007_799_1_1037 p)

private theorem ec59007_799_1_1044 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_696 p) (Nat.add ec59007_799_1_410 ec59007_799_1_478) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1028 p (ec59007_799_1_702 p ec59007_799_1_463 Bool.true (nat_lit 255) (ec59007_799_1_699 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_799_1_447 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_440 p) ec59007_799_1_122) ec59007_799_1_282 ec59007_799_1_379 (ec59007_799_1_703 p (ec59007_799_1_447 p) ec59007_799_1_210 (nat_lit 65536) (ec59007_799_1_693 p ec59007_799_1_20 (ec59007_799_1_447 p) ec59007_799_1_213 (ec59007_799_1_832 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_799_1_696 p) (ec59007_799_1_440 p) ec59007_799_1_122 ec59007_799_1_265 ec59007_799_1_224 (ec59007_799_1_695 p ec59007_799_1_57 (ec59007_799_1_440 p) (ec59007_799_1_523 p) (ec59007_799_1_697 p)) (ec59007_799_1_736 p (nat_lit 1048576) (ec59007_799_1_867 p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_799_1_440 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_799_1_440 p) (ec59007_799_1_913 p)))))

private theorem ec59007_799_1_1045 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_799_1_344 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 995) (ec59007_799_1_35 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_726 ec59007_799_1_662) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_902 p (ec59007_799_1_344 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 995) (ec59007_799_1_35 p)) ec59007_799_1_726 ec59007_799_1_662 (ec59007_799_1_898 p ec59007_799_1_524 (ec59007_799_1_344 p) (ec59007_799_1_889 p) (ec59007_799_1_916 p)) (ec59007_799_1_1010 p)

private theorem ec59007_799_1_1046 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_726 ec59007_799_1_662) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1045 p (ec59007_799_1_251 p).2.2.1

private theorem ec59007_799_1_1047 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_799_1_148 (ec59007_799_1_440 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1604584448) ec59007_799_1_95 (ec59007_799_1_666 p) (Nat.add ec59007_799_1_410 ec59007_799_1_478) ec59007_799_1_148 (ec59007_799_1_440 p) (Nat.mul (nat_lit 452864) ec59007_799_1_181) (ec59007_799_1_133 ec59007_799_1_57) (ec59007_799_1_736 p (nat_lit 452864) (ec59007_799_1_867 p)) (ec59007_799_1_693 p ec59007_799_1_57 (ec59007_799_1_440 p) (ec59007_799_1_523 p) (ec59007_799_1_697 p)) (nat_lit 255) ((by decide +kernel)) (ec59007_799_1_1044 p)

private theorem ec59007_799_1_1048 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (ec59007_799_1_109 p) ec59007_799_1_714 → @LE.le Real Real.instLE (ec59007_799_1_390 p) (ec59007_799_1_109 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_648 ec59007_799_1_714) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_901 p (ec59007_799_1_390 p) (ec59007_799_1_109 p) ec59007_799_1_648 ec59007_799_1_714 (ec59007_799_1_1042 p)

private theorem ec59007_799_1_1049 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_44 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_327) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_327 (ec59007_799_1_44 p) (ec59007_799_1_811 p) (ec59007_799_1_1041 p)

private theorem ec59007_799_1_1050 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (ec59007_799_1_44 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_327) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_327 (ec59007_799_1_44 p) (ec59007_799_1_811 p) (ec59007_799_1_1041 p)

private theorem ec59007_799_1_1051 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_327 (ec59007_799_1_811 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_327 (ec59007_799_1_44 p) (ec59007_799_1_811 p) (ec59007_799_1_1041 p)

private theorem ec59007_799_1_1052 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_588 p) (ec59007_799_1_439 p)) (Nat.add ec59007_799_1_687 ec59007_799_1_692) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_975 p (ec59007_799_1_955 p)

private theorem ec59007_799_1_1053 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_730 p) (Nat.add ec59007_799_1_207 ec59007_799_1_268) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_799_1_730 p) ec59007_799_1_148 (ec59007_799_1_440 p) ec59007_799_1_207 ec59007_799_1_268 (ec59007_799_1_735 p ec59007_799_1_89 ec59007_799_1_182 (nat_lit 452864) (ec59007_799_1_731 p (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115933444)) (ec59007_799_1_864 p))) (ec59007_799_1_734 p ec59007_799_1_69 (ec59007_799_1_440 p) (ec59007_799_1_595 p) (ec59007_799_1_733 p)) (ec59007_799_1_1047 p)

private theorem ec59007_799_1_1054 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_730 p) (Nat.mul (Nat.succ (nat_lit 63)) ec59007_799_1_378) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_799_1_730 p) ec59007_799_1_378 Bool.true (nat_lit 63) (ec59007_799_1_1053 p)

private theorem ec59007_799_1_1055 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_799_1_800) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_905 p ec59007_799_1_800 Bool.false (nat_lit 19660799) (ec59007_799_1_1046 p)

private theorem ec59007_799_1_1056 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_730 p) ec59007_799_1_395 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_730 p) (Nat.add ec59007_799_1_407 ec59007_799_1_395) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_799_1_730 p) ec59007_799_1_407 ec59007_799_1_395 Bool.true Bool.false (ec59007_799_1_1054 p)

private theorem ec59007_799_1_1057 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_44 p))) ec59007_799_1_642 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec59007_799_1_896 p) (ec59007_799_1_44 p) ec59007_799_1_642 (ec59007_799_1_1050 p)

private theorem ec59007_799_1_1058 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (ec59007_799_1_106 p) ec59007_799_1_705 → @Eq Real (ec59007_799_1_44 p) (ec59007_799_1_106 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_643 ec59007_799_1_705) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_902 p (ec59007_799_1_44 p) (ec59007_799_1_106 p) ec59007_799_1_643 ec59007_799_1_705 (ec59007_799_1_1049 p)

private theorem ec59007_799_1_1059 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_799_1_40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_315) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_315 ec59007_799_1_40 (ec59007_799_1_797 p) (ec59007_799_1_1051 p)

private theorem ec59007_799_1_1060 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_315 (ec59007_799_1_797 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_315 ec59007_799_1_40 (ec59007_799_1_797 p) (ec59007_799_1_1051 p)

private theorem ec59007_799_1_1061 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) ec59007_799_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_315) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_315 ec59007_799_1_40 (ec59007_799_1_797 p) (ec59007_799_1_1051 p)

private theorem ec59007_799_1_1062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) ec59007_799_1_747 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_803 ec59007_799_1_747) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_903 p ec59007_799_1_803 ec59007_799_1_747 Bool.false Bool.false (ec59007_799_1_1055 p)

private theorem ec59007_799_1_1063 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (ec59007_799_1_142 p) ec59007_799_1_617 → @Eq Real (ec59007_799_1_142 p) (ec59007_799_1_82 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_642 ec59007_799_1_617) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_904 p (ec59007_799_1_82 p) (ec59007_799_1_142 p) ec59007_799_1_642 ec59007_799_1_617 (ec59007_799_1_1057 p)

private theorem ec59007_799_1_1064 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec59007_799_1_40) (Nat.mul (nat_lit 6) ec59007_799_1_629) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_899 p ec59007_799_1_40 ec59007_799_1_629 (nat_lit 6) (ec59007_799_1_1061 p)

private theorem ec59007_799_1_1065 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) ec59007_799_1_347 ec59007_799_1_596 → @Eq Real ec59007_799_1_40 ec59007_799_1_347 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_628 ec59007_799_1_596) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_902 p ec59007_799_1_40 ec59007_799_1_347 ec59007_799_1_628 ec59007_799_1_596 (ec59007_799_1_1059 p)

private theorem ec59007_799_1_1066 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_293 (ec59007_799_1_777 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_293 (ec59007_799_1_142 p) (ec59007_799_1_777 p) (ec59007_799_1_1060 p)

private theorem ec59007_799_1_1067 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_142 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_293) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_293 (ec59007_799_1_142 p) (ec59007_799_1_777 p) (ec59007_799_1_1060 p)

private theorem ec59007_799_1_1068 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (ec59007_799_1_142 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_293) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_293 (ec59007_799_1_142 p) (ec59007_799_1_777 p) (ec59007_799_1_1060 p)

private theorem ec59007_799_1_1069 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_730 p) (Nat.add ec59007_799_1_407 ec59007_799_1_395) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1056 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_799_1_730 p) (ec59007_799_1_451 p) (ec59007_799_1_513 p) ec59007_799_1_303 ec59007_799_1_239 (ec59007_799_1_735 p (ec59007_799_1_440 p) ec59007_799_1_272 (nat_lit 64) (ec59007_799_1_731 p ec59007_799_1_69 (ec59007_799_1_440 p) (ec59007_799_1_595 p) (ec59007_799_1_733 p))) (ec59007_799_1_734 p ec59007_799_1_26 (ec59007_799_1_513 p) ec59007_799_1_204 (ec59007_799_1_842 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec59007_799_1_343 p) (ec59007_799_1_346 p) (ec59007_799_1_138 p) (ec59007_799_1_513 p) (ec59007_799_1_451 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_q842 (ec59007_799_1_403 p (ec59007_799_1_346 p)) (ec59007_799_1_513 p) (ec59007_799_1_581 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec59007_799_1_343 p) (ec59007_799_1_346 p) (ec59007_799_1_442 p) (ec59007_799_1_441 p) (ec59007_799_1_581 p) (ec59007_799_1_356 p) (ec59007_799_1_354 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec59007_799_1_346 p) (ec59007_799_1_442 p) ec59007_799_1_89 (ec59007_799_1_442 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_q842 (ec59007_799_1_442 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec59007_799_1_346 p) (ec59007_799_1_343 p) (ec59007_799_1_441 p) (ec59007_799_1_442 p) (ec59007_799_1_581 p) (ec59007_799_1_354 p) (ec59007_799_1_356 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec59007_799_1_346 p) ec59007_799_1_89 (ec59007_799_1_442 p) (ec59007_799_1_442 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec59007_799_1_442 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale_q842 (ec59007_799_1_343 p) (nat_lit 64) (ec59007_799_1_72 p) (ec59007_799_1_440 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_799_1_440 p))) (ec59007_799_1_519 p)))

private theorem ec59007_799_1_1070 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_274 (ec59007_799_1_765 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_274 ec59007_799_1_36 (ec59007_799_1_765 p) (ec59007_799_1_1066 p)

private theorem ec59007_799_1_1071 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_799_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_274) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_274 ec59007_799_1_36 (ec59007_799_1_765 p) (ec59007_799_1_1066 p)

private theorem ec59007_799_1_1072 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) ec59007_799_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_274) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_274 ec59007_799_1_36 (ec59007_799_1_765 p) (ec59007_799_1_1066 p)

private theorem ec59007_799_1_1073 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (ec59007_799_1_349 p) ec59007_799_1_603 → @Eq Real (ec59007_799_1_349 p) (ec59007_799_1_142 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_618 ec59007_799_1_603) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_904 p (ec59007_799_1_142 p) (ec59007_799_1_349 p) ec59007_799_1_618 ec59007_799_1_603 (ec59007_799_1_1067 p)

private theorem ec59007_799_1_1074 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_799_1_123 (ec59007_799_1_513 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 115933444) ec59007_799_1_93 (ec59007_799_1_708 p) (Nat.add ec59007_799_1_407 ec59007_799_1_395) ec59007_799_1_123 (ec59007_799_1_513 p) (Nat.mul (nat_lit 28983296) ec59007_799_1_191) (ec59007_799_1_126 ec59007_799_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_799_1_730 p) ec59007_799_1_89 ec59007_799_1_191 (nat_lit 28983296) (ec59007_799_1_734 p (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115933444)) (ec59007_799_1_864 p))) (ec59007_799_1_731 p ec59007_799_1_26 (ec59007_799_1_513 p) ec59007_799_1_204 (ec59007_799_1_842 p)) (nat_lit 0) ((by decide +kernel)) (ec59007_799_1_1069 p)

private theorem ec59007_799_1_1075 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_612 p) (Nat.add ec59007_799_1_155 ec59007_799_1_157) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_621 p ec59007_799_1_123 (ec59007_799_1_513 p) ec59007_799_1_155 ec59007_799_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_799_1_612 p) ec59007_799_1_89 ec59007_799_1_99 (nat_lit 28983296) (ec59007_799_1_615 p (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115933188)) (ec59007_799_1_805 p))) (ec59007_799_1_614 p ec59007_799_1_29 (ec59007_799_1_513 p) ec59007_799_1_221 (ec59007_799_1_613 p)) (ec59007_799_1_1074 p)

private theorem ec59007_799_1_1076 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_612 p) ec59007_799_1_249 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_612 p) (Nat.add ec59007_799_1_330 ec59007_799_1_249) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_799_1_612 p) ec59007_799_1_330 ec59007_799_1_249 Bool.true Bool.true (ec59007_799_1_1075 p)

private theorem ec59007_799_1_1077 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_612 p) (Nat.add ec59007_799_1_330 ec59007_799_1_249) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1076 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_799_1_612 p) ec59007_799_1_184 Bool.true (nat_lit 28983294) (ec59007_799_1_621 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_799_1_89 (nat_lit 0) ec59007_799_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_799_1_612 p)) (ec59007_799_1_830 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec59007_799_1_1078 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_132 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_240) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_240 (ec59007_799_1_132 p) (ec59007_799_1_744 p) (ec59007_799_1_1070 p)

private theorem ec59007_799_1_1079 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_240 (ec59007_799_1_744 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_240 (ec59007_799_1_132 p) (ec59007_799_1_744 p) (ec59007_799_1_1070 p)

private theorem ec59007_799_1_1080 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (ec59007_799_1_132 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_240) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_240 (ec59007_799_1_132 p) (ec59007_799_1_744 p) (ec59007_799_1_1070 p)

private theorem ec59007_799_1_1081 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec59007_799_1_40) ec59007_799_1_641 → @Eq Real ec59007_799_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec59007_799_1_40) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_611 ec59007_799_1_641) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_902 p ec59007_799_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec59007_799_1_40) ec59007_799_1_611 ec59007_799_1_641 (ec59007_799_1_1071 p)

private theorem ec59007_799_1_1082 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec59007_799_1_89 (ec59007_799_1_513 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 115933188) ec59007_799_1_70 (ec59007_799_1_597 p) (Nat.add ec59007_799_1_330 ec59007_799_1_249) ec59007_799_1_89 (ec59007_799_1_513 p) ec59007_799_1_111 (ec59007_799_1_86 ec59007_799_1_29) (ec59007_799_1_830 p) (ec59007_799_1_615 p ec59007_799_1_29 (ec59007_799_1_513 p) ec59007_799_1_221 (ec59007_799_1_613 p)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec59007_799_1_1077 p)

private theorem ec59007_799_1_1083 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_190 (ec59007_799_1_685 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_190 (ec59007_799_1_349 p) (ec59007_799_1_685 p) (ec59007_799_1_1079 p)

private theorem ec59007_799_1_1084 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (ec59007_799_1_349 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_190) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_190 (ec59007_799_1_349 p) (ec59007_799_1_685 p) (ec59007_799_1_1079 p)

private theorem ec59007_799_1_1085 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_349 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_190) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_190 (ec59007_799_1_349 p) (ec59007_799_1_685 p) (ec59007_799_1_1079 p)

private theorem ec59007_799_1_1086 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) ec59007_799_1_36 ec59007_799_1_610 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_132 p) ec59007_799_1_36) (Nat.add ec59007_799_1_607 ec59007_799_1_610) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_906 p (ec59007_799_1_132 p) ec59007_799_1_36 ec59007_799_1_607 ec59007_799_1_610 (ec59007_799_1_1080 p)

private theorem ec59007_799_1_1087 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (ec59007_799_1_35 p) ec59007_799_1_659 → @LE.le Real Real.instLE (ec59007_799_1_132 p) (ec59007_799_1_35 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_606 ec59007_799_1_659) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_901 p (ec59007_799_1_132 p) (ec59007_799_1_35 p) ec59007_799_1_606 ec59007_799_1_659 (ec59007_799_1_1078 p)

private theorem ec59007_799_1_1088 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_751 p) (Nat.add ec59007_799_1_187 ec59007_799_1_206) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_799_1_751 p) ec59007_799_1_89 (ec59007_799_1_513 p) ec59007_799_1_187 ec59007_799_1_206 (ec59007_799_1_754 p (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec59007_799_1_871 p)) (ec59007_799_1_873 p) (ec59007_799_1_1082 p)

private theorem ec59007_799_1_1089 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_91 (ec59007_799_1_608 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_91 ec59007_799_1_347 (ec59007_799_1_608 p) (ec59007_799_1_1083 p)

private theorem ec59007_799_1_1090 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_799_1_347) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_91) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_91 ec59007_799_1_347 (ec59007_799_1_608 p) (ec59007_799_1_1083 p)

private theorem ec59007_799_1_1091 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) ec59007_799_1_347 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_91) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_91 ec59007_799_1_347 (ec59007_799_1_608 p) (ec59007_799_1_1083 p)

private theorem ec59007_799_1_1092 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_799_1_390 p) (ec59007_799_1_109 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_648 ec59007_799_1_714) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1048 p (ec59007_799_1_920 p)

private theorem ec59007_799_1_1093 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_648 ec59007_799_1_714) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1092 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_799_1_366 p) (ec59007_799_1_53 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1 (ec59007_799_1_368 p).1)

private theorem ec59007_799_1_1094 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_751 p) (Nat.add ec59007_799_1_445 ec59007_799_1_345) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_799_1_751 p) ec59007_799_1_445 ec59007_799_1_345 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_799_1_751 p) (ec59007_799_1_571 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_799_1_89 (ec59007_799_1_513 p)) ec59007_799_1_270 ec59007_799_1_348 (ec59007_799_1_754 p ec59007_799_1_62 (ec59007_799_1_571 p) (ec59007_799_1_599 p) (ec59007_799_1_755 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_799_1_751 p) ec59007_799_1_89 (ec59007_799_1_513 p) ec59007_799_1_183 ec59007_799_1_206 (ec59007_799_1_753 p (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec59007_799_1_871 p)) (ec59007_799_1_873 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 ec59007_799_1_89 (ec59007_799_1_510 p))) (ec59007_799_1_1088 p)

private theorem ec59007_799_1_1095 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_54 (ec59007_799_1_461 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_54 (ec59007_799_1_358 p) (ec59007_799_1_461 p) (ec59007_799_1_1089 p)

private theorem ec59007_799_1_1096 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (ec59007_799_1_358 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_54 (ec59007_799_1_358 p) (ec59007_799_1_461 p) (ec59007_799_1_1089 p)

private theorem ec59007_799_1_1097 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_358 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_54 (ec59007_799_1_358 p) (ec59007_799_1_461 p) (ec59007_799_1_1089 p)

private theorem ec59007_799_1_1098 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec59007_799_1_347) (Nat.mul (nat_lit 1) ec59007_799_1_596) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_899 p ec59007_799_1_347 ec59007_799_1_596 (nat_lit 1) (ec59007_799_1_1091 p)

private theorem ec59007_799_1_1099 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_799_1_347)) (Nat.mul (nat_lit 100) ec59007_799_1_598) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_907 p ec59007_799_1_347 ec59007_799_1_598 (nat_lit 100) (ec59007_799_1_1090 p)

private theorem ec59007_799_1_1100 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_799_1_312 p) (ec59007_799_1_690 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_668 ec59007_799_1_678) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1001 p (ec59007_799_1_978 p)

private theorem ec59007_799_1_1101 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.mul (Nat.succ (nat_lit 51539607551999999)) ec59007_799_1_792) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_905 p ec59007_799_1_792 Bool.false (nat_lit 51539607551999999) (ec59007_799_1_1093 p)

private theorem ec59007_799_1_1102 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_799_1_571 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_799_1_513 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 16) ec59007_799_1_113 (ec59007_799_1_746 p) (Nat.add ec59007_799_1_445 ec59007_799_1_345) (ec59007_799_1_571 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_799_1_513 p)) (ec59007_799_1_141 ec59007_799_1_62) (Nat.mul (nat_lit 2) ec59007_799_1_234) (ec59007_799_1_753 p ec59007_799_1_62 (ec59007_799_1_571 p) (ec59007_799_1_599 p) (ec59007_799_1_755 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_799_1_751 p) (ec59007_799_1_513 p) ec59007_799_1_234 (nat_lit 2) (ec59007_799_1_754 p ec59007_799_1_8 (ec59007_799_1_513 p) ec59007_799_1_216 (ec59007_799_1_852 p))) (nat_lit 0) ((by decide +kernel)) Bool.false (ec59007_799_1_1094 p)

private theorem ec59007_799_1_1103 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) ec59007_799_1_23 ec59007_799_1_218 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_897 p ec59007_799_1_23 (ec59007_799_1_363 p) ec59007_799_1_218 (ec59007_799_1_1095 p)

private theorem ec59007_799_1_1104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_799_1_363 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 ec59007_799_1_23) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p ec59007_799_1_23 (ec59007_799_1_363 p) ec59007_799_1_218 (ec59007_799_1_1095 p)

private theorem ec59007_799_1_1105 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (ec59007_799_1_363 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 ec59007_799_1_23) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p ec59007_799_1_23 (ec59007_799_1_363 p) ec59007_799_1_218 (ec59007_799_1_1095 p)

private theorem ec59007_799_1_1106 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (ec59007_799_1_357 p) ec59007_799_1_602 → @Eq Real (ec59007_799_1_358 p) (ec59007_799_1_357 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_584 ec59007_799_1_602) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_902 p (ec59007_799_1_358 p) (ec59007_799_1_357 p) ec59007_799_1_584 ec59007_799_1_602 (ec59007_799_1_1097 p)

private theorem ec59007_799_1_1107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) ec59007_799_1_147 ec59007_799_1_570 → @LT.lt Real Real.instLT ec59007_799_1_370 ec59007_799_1_147 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_601 ec59007_799_1_570) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_900 p ec59007_799_1_370 ec59007_799_1_147 ec59007_799_1_601 ec59007_799_1_570 (ec59007_799_1_1099 p)

private theorem ec59007_799_1_1108 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_799_1_439 p) (ec59007_799_1_128 p (ec59007_799_1_344 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_691 ec59007_799_1_804) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_963 p (ec59007_799_1_1016 p)

private theorem ec59007_799_1_1109 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_799_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_799_1_547 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_898 p (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3802951800684688131321629309388718080)) (ec59007_799_1_1103 p)

private theorem ec59007_799_1_1110 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p)) ec59007_799_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_799_1_547 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_894 p (nat_lit 1) ec59007_799_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3802951800684688131321629309388718080)) (ec59007_799_1_1103 p)

private theorem ec59007_799_1_1111 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (ec59007_799_1_358 p) ec59007_799_1_583 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_363 p) (ec59007_799_1_358 p)) (Nat.add ec59007_799_1_572 ec59007_799_1_583) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_906 p (ec59007_799_1_363 p) (ec59007_799_1_358 p) ec59007_799_1_572 ec59007_799_1_583 (ec59007_799_1_1105 p)

private theorem ec59007_799_1_1112 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_132 p) ec59007_799_1_36) ec59007_799_1_750 → @Eq Real (ec59007_799_1_363 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_132 p) ec59007_799_1_36) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_566 ec59007_799_1_750) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_902 p (ec59007_799_1_363 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_132 p) ec59007_799_1_36) ec59007_799_1_566 ec59007_799_1_750 (ec59007_799_1_1104 p)

private theorem ec59007_799_1_1113 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_110 p) (ec59007_799_1_33 p))) (Nat.add ec59007_799_1_669 ec59007_799_1_665) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_993 p (ec59007_799_1_1004 p)

private theorem ec59007_799_1_1114 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec59007_799_1_89) (Nat.mul (nat_lit 70) ec59007_799_1_559) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_908 p (nat_lit 70) (ec59007_799_1_1110 p)

private theorem ec59007_799_1_1115 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec59007_799_1_89)) (Nat.mul (nat_lit 18446744073709551616) ec59007_799_1_560) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_907 p ec59007_799_1_89 ec59007_799_1_560 (nat_lit 18446744073709551616) (ec59007_799_1_1109 p)

private theorem ec59007_799_1_1116 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec59007_799_1_89) (Nat.mul (nat_lit 1048576) ec59007_799_1_559) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_908 p (nat_lit 1048576) (ec59007_799_1_1110 p)

private theorem ec59007_799_1_1117 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_799_1_44 p) (ec59007_799_1_106 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_643 ec59007_799_1_705) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1058 p (ec59007_799_1_934 p)

private theorem ec59007_799_1_1118 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_643 ec59007_799_1_705) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1117 p (ec59007_799_1_313 p)

private theorem ec59007_799_1_1119 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (ec59007_799_1_312 p) ec59007_799_1_667 → @Eq Real (ec59007_799_1_312 p) (ec59007_799_1_128 p (ec59007_799_1_33 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_791 ec59007_799_1_667) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_904 p (ec59007_799_1_128 p (ec59007_799_1_33 p)) (ec59007_799_1_312 p) ec59007_799_1_791 ec59007_799_1_667 (ec59007_799_1_1113 p)

private theorem ec59007_799_1_1120 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_799_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add (nat_lit 0) ec59007_799_1_559) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_900 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_799_1_89 (nat_lit 0) ec59007_799_1_559 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_799_1_896 p)) (ec59007_799_1_1110 p)

private theorem ec59007_799_1_1121 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add (nat_lit 0) ec59007_799_1_559) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1120 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec59007_799_1_1122 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_518 p) ec59007_799_1_359) (Nat.add ec59007_799_1_729 ec59007_799_1_604) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_906 p (ec59007_799_1_518 p) ec59007_799_1_359 ec59007_799_1_729 ec59007_799_1_604 (ec59007_799_1_894 p ec59007_799_1_534 (ec59007_799_1_518 p) (ec59007_799_1_891 p) (ec59007_799_1_895 p)) (ec59007_799_1_1098 p)

private theorem ec59007_799_1_1123 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (ec59007_799_1_355 p) ec59007_799_1_650 → @LT.lt Real Real.instLT ec59007_799_1_130 (ec59007_799_1_355 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_569 ec59007_799_1_650) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_900 p ec59007_799_1_130 (ec59007_799_1_355 p) ec59007_799_1_569 ec59007_799_1_650 (ec59007_799_1_1115 p)

private theorem ec59007_799_1_1124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_799_1_788) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_905 p ec59007_799_1_788 Bool.false (nat_lit 19660799) (ec59007_799_1_1118 p)

private theorem ec59007_799_1_1125 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.mul (Nat.succ (nat_lit 950737950171172032675700866852978687)) ec59007_799_1_567) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_905 p ec59007_799_1_567 Bool.true (nat_lit 950737950171172032675700866852978687) (ec59007_799_1_1121 p)

private theorem ec59007_799_1_1126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) ec59007_799_1_745 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_591 ec59007_799_1_745) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_903 p ec59007_799_1_591 ec59007_799_1_745 Bool.true Bool.true (ec59007_799_1_1125 p)

private theorem ec59007_799_1_1127 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_808 ec59007_799_1_813) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1034 p (ec59007_799_1_990 p)

private theorem ec59007_799_1_1128 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_799_1_33 p) (ec59007_799_1_351 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_658 ec59007_799_1_664) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1020 p (ec59007_799_1_1003 p)

private theorem ec59007_799_1_1129 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_658 ec59007_799_1_664) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1128 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) (ec59007_799_1_331 p) (ec59007_799_1_37 p))

private theorem ec59007_799_1_1130 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_799_1_784) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_905 p ec59007_799_1_784 Bool.false (nat_lit 19660799) (ec59007_799_1_1129 p)

private theorem ec59007_799_1_1131 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_799_1_690 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_588 p) (ec59007_799_1_439 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_682 ec59007_799_1_799) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_985 p (ec59007_799_1_1052 p)

private theorem ec59007_799_1_1132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) ec59007_799_1_789 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_787 ec59007_799_1_789) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_903 p ec59007_799_1_787 ec59007_799_1_789 Bool.false Bool.false (ec59007_799_1_1130 p)

private theorem ec59007_799_1_1133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_799_1_351 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec59007_799_1_35 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_663 ec59007_799_1_657) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1019 p (ec59007_799_1_1015 p)

private theorem ec59007_799_1_1134 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_663 ec59007_799_1_657) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1133 p (ec59007_799_1_254 p).2.1

private theorem ec59007_799_1_1135 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_799_1_783) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_905 p ec59007_799_1_783 Bool.false (nat_lit 19660799) (ec59007_799_1_1134 p)

private theorem ec59007_799_1_1136 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_799_1_381 p) (ec59007_799_1_35 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_652 ec59007_799_1_659) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1035 p (ec59007_799_1_1007 p)

private theorem ec59007_799_1_1137 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_652 ec59007_799_1_659) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1136 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_799_1_365 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_799_1_30 p) (ec59007_799_1_371 p))

private theorem ec59007_799_1_1138 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) ec59007_799_1_856 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_786 ec59007_799_1_856) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_903 p ec59007_799_1_786 ec59007_799_1_856 Bool.false Bool.false (ec59007_799_1_1135 p)

private theorem ec59007_799_1_1139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.mul (Nat.succ (nat_lit 78643199)) ec59007_799_1_780) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_905 p ec59007_799_1_780 Bool.false (nat_lit 78643199) (ec59007_799_1_1137 p)

private theorem ec59007_799_1_1140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) ec59007_799_1_818 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_781 ec59007_799_1_818) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_903 p ec59007_799_1_781 ec59007_799_1_818 Bool.false Bool.true (ec59007_799_1_1139 p)

private theorem ec59007_799_1_1141 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_799_1_381 p) (ec59007_799_1_352 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_655 ec59007_799_1_653) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1030 p (ec59007_799_1_1031 p)

private theorem ec59007_799_1_1142 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_655 ec59007_799_1_653) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1141 p (ec59007_799_1_361 p).2

private theorem ec59007_799_1_1143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.mul (Nat.succ (nat_lit 78643199)) ec59007_799_1_776) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_905 p ec59007_799_1_776 Bool.false (nat_lit 78643199) (ec59007_799_1_1142 p)

private theorem ec59007_799_1_1144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_799_1_390 p) (ec59007_799_1_355 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_649 ec59007_799_1_647) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1040 p (ec59007_799_1_1043 p)

private theorem ec59007_799_1_1145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_649 ec59007_799_1_647) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1144 p (ec59007_799_1_368 p).2

private theorem ec59007_799_1_1146 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_799_1_132 p) (ec59007_799_1_35 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_606 ec59007_799_1_659) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1087 p (ec59007_799_1_1007 p)

private theorem ec59007_799_1_1147 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_606 ec59007_799_1_659) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1146 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_799_1_72 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (OAI.NumberTheory.ABC.Effective.Price.mstar p) (ec59007_799_1_578 p))

private theorem ec59007_799_1_1148 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_799_1_588 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_518 p) ec59007_799_1_359) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_686 ec59007_799_1_785) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_976 p (ec59007_799_1_1122 p)

private theorem ec59007_799_1_1149 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.mul (Nat.succ (nat_lit 51539607551999999)) ec59007_799_1_771) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_905 p ec59007_799_1_771 Bool.false (nat_lit 51539607551999999) (ec59007_799_1_1145 p)

private theorem ec59007_799_1_1150 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_799_1_768) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_905 p ec59007_799_1_768 Bool.false (nat_lit 19660799) (ec59007_799_1_1147 p)

private theorem ec59007_799_1_1151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) ec59007_799_1_778 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_773 ec59007_799_1_778) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_903 p ec59007_799_1_773 ec59007_799_1_778 Bool.false Bool.false (ec59007_799_1_1149 p)

private theorem ec59007_799_1_1152 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) ec59007_799_1_798 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_772 ec59007_799_1_798) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_903 p ec59007_799_1_772 ec59007_799_1_798 Bool.false Bool.true (ec59007_799_1_1150 p)

private theorem ec59007_799_1_1153 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_799_1_312 p) (ec59007_799_1_128 p (ec59007_799_1_33 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_791 ec59007_799_1_667) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1119 p (ec59007_799_1_996 p)

private theorem ec59007_799_1_1154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_799_1_142 p) (ec59007_799_1_82 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_642 ec59007_799_1_617) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1063 p (ec59007_799_1_1068 p)

private theorem ec59007_799_1_1155 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_642 ec59007_799_1_617) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1154 p (ec59007_799_1_71 p)

private theorem ec59007_799_1_1156 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_799_1_763) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_905 p ec59007_799_1_763 Bool.false (nat_lit 19660799) (ec59007_799_1_1155 p)

private theorem ec59007_799_1_1157 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_799_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec59007_799_1_40) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_611 ec59007_799_1_641) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1081 p (ec59007_799_1_1064 p)

private theorem ec59007_799_1_1158 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_611 ec59007_799_1_641) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1157 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 64) (nat_lit 6) (nat_lit 2) ((by decide +kernel)))

private theorem ec59007_799_1_1159 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) ec59007_799_1_844 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_767 ec59007_799_1_844) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_903 p ec59007_799_1_767 ec59007_799_1_844 Bool.false Bool.false (ec59007_799_1_1156 p)

private theorem ec59007_799_1_1160 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_352 p) ec59007_799_1_122) (Nat.add ec59007_799_1_654 ec59007_799_1_576) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1029 p (ec59007_799_1_1116 p)

private theorem ec59007_799_1_1161 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_799_1_762) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_905 p ec59007_799_1_762 Bool.false (nat_lit 19660799) (ec59007_799_1_1158 p)

private theorem ec59007_799_1_1162 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_799_1_40 ec59007_799_1_347 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_628 ec59007_799_1_596) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1065 p (ec59007_799_1_1091 p)

private theorem ec59007_799_1_1163 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_628 ec59007_799_1_596) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1162 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec59007_799_1_1164 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_799_1_349 p) (ec59007_799_1_142 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_618 ec59007_799_1_603) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1073 p (ec59007_799_1_1084 p)

private theorem ec59007_799_1_1165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_132 p) ec59007_799_1_36) (Nat.add ec59007_799_1_607 ec59007_799_1_610) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1086 p (ec59007_799_1_1072 p)

private theorem ec59007_799_1_1166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_618 ec59007_799_1_603) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1164 p (ec59007_799_1_616 p)

private theorem ec59007_799_1_1167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_355 p) ec59007_799_1_122) (Nat.add ec59007_799_1_650 ec59007_799_1_576) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1039 p (ec59007_799_1_1116 p)

private theorem ec59007_799_1_1168 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_799_1_130 (ec59007_799_1_355 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_569 ec59007_799_1_650) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1123 p (ec59007_799_1_1036 p)

private theorem ec59007_799_1_1169 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.mul (Nat.succ (nat_lit 117964799)) ec59007_799_1_749) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_905 p ec59007_799_1_749 Bool.false (nat_lit 117964799) (ec59007_799_1_1163 p)

private theorem ec59007_799_1_1170 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_799_1_748) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_905 p ec59007_799_1_748 Bool.false (nat_lit 19660799) (ec59007_799_1_1166 p)

private theorem ec59007_799_1_1171 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) ec59007_799_1_795 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_758 ec59007_799_1_795) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_903 p ec59007_799_1_758 ec59007_799_1_795 Bool.false Bool.false (ec59007_799_1_1169 p)

private theorem ec59007_799_1_1172 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) ec59007_799_1_764 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_759 ec59007_799_1_764) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_903 p ec59007_799_1_759 ec59007_799_1_764 Bool.false Bool.false (ec59007_799_1_1170 p)

private theorem ec59007_799_1_1173 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_799_1_358 p) (ec59007_799_1_357 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_584 ec59007_799_1_602) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1106 p (ec59007_799_1_1085 p)

private theorem ec59007_799_1_1174 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_584 ec59007_799_1_602) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1173 p (ec59007_799_1_342 p)

private theorem ec59007_799_1_1175 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_799_1_743) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_905 p ec59007_799_1_743 Bool.false (nat_lit 19660799) (ec59007_799_1_1174 p)

private theorem ec59007_799_1_1176 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_799_1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_363 p) (ec59007_799_1_358 p)) (Nat.add ec59007_799_1_572 ec59007_799_1_583) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1111 p (ec59007_799_1_1096 p)

private theorem ec59007_799_1_1177 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_799_1_373 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_352 p) ec59007_799_1_122) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_713 ec59007_799_1_761) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_938 p (ec59007_799_1_1160 p)

private theorem ec59007_799_1_1178 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_713 ec59007_799_1_761) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1177 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_799_1_352 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec59007_799_1_53 p) ec59007_799_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1)

private theorem ec59007_799_1_1179 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.mul (Nat.succ (nat_lit 78643199)) ec59007_799_1_821) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_905 p ec59007_799_1_821 Bool.true (nat_lit 78643199) (ec59007_799_1_1178 p)

private theorem ec59007_799_1_1180 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_799_1_370 ec59007_799_1_147 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_601 ec59007_799_1_570) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1107 p (ec59007_799_1_1114 p)

private theorem ec59007_799_1_1181 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_601 ec59007_799_1_570) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1180 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

private theorem ec59007_799_1_1182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) ec59007_799_1_802 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_822 ec59007_799_1_802) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_903 p ec59007_799_1_822 ec59007_799_1_802 Bool.true Bool.false (ec59007_799_1_1179 p)

private theorem ec59007_799_1_1183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.mul (Nat.succ (nat_lit 1376255)) ec59007_799_1_742) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_905 p ec59007_799_1_742 Bool.true (nat_lit 1376255) (ec59007_799_1_1181 p)

private theorem ec59007_799_1_1184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_799_1_518 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_363 p) (ec59007_799_1_358 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_728 ec59007_799_1_741) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_902 p (ec59007_799_1_518 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_363 p) (ec59007_799_1_358 p)) ec59007_799_1_728 ec59007_799_1_741 (ec59007_799_1_898 p ec59007_799_1_534 (ec59007_799_1_518 p) (ec59007_799_1_891 p) (ec59007_799_1_895 p)) (ec59007_799_1_1176 p)

private theorem ec59007_799_1_1185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_799_1_374 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_355 p) ec59007_799_1_122) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_706 ec59007_799_1_757) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_959 p (ec59007_799_1_1167 p)

private theorem ec59007_799_1_1186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_706 ec59007_799_1_757) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1185 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_799_1_355 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec59007_799_1_64 p) ec59007_799_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)

private theorem ec59007_799_1_1187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_728 ec59007_799_1_741) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1184 p ((ec59007_799_1_484 p).2.2.2.2.2.2.2.2.2.2.1 ((ec59007_799_1_484 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 260) ec59007_799_1_51 (ec59007_799_1_453 p) (Nat.add ec59007_799_1_250 ec59007_799_1_336) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_799_1_346 p) (nat_lit 0) (ec59007_799_1_87 ec59007_799_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_799_1_480 p)) (ec59007_799_1_493 p ec59007_799_1_2 (ec59007_799_1_346 p) (ec59007_799_1_205 p) (ec59007_799_1_481 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_799_1_480 p) ec59007_799_1_250 ec59007_799_1_336 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_799_1_480 p) ec59007_799_1_192 Bool.true (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_799_1_480 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_799_1_72 p) (nat_lit 0) ec59007_799_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_799_1_480 p)) (ec59007_799_1_491 p (nat_lit 1) (ec59007_799_1_72 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260)) (ec59007_799_1_739 p)) (ec59007_799_1_578 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_799_1_480 p) (ec59007_799_1_138 p) (ec59007_799_1_346 p) ec59007_799_1_165 ec59007_799_1_175 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_799_1_480 p) (ec59007_799_1_72 p) ec59007_799_1_115 (nat_lit 64) (ec59007_799_1_493 p (nat_lit 1) (ec59007_799_1_72 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260)) (ec59007_799_1_739 p))) (ec59007_799_1_491 p ec59007_799_1_2 (ec59007_799_1_346 p) (ec59007_799_1_205 p) (ec59007_799_1_481 p)) (ec59007_799_1_519 p)))) (ec59007_799_1_912 p)))

private theorem ec59007_799_1_1188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_799_1_815) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_905 p ec59007_799_1_815 Bool.false (nat_lit 19660799) (ec59007_799_1_1187 p)

private theorem ec59007_799_1_1189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_569 ec59007_799_1_650) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1168 p (ec59007_799_1_1006 p)

private theorem ec59007_799_1_1190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_787 ec59007_799_1_789) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1132 p (ec59007_799_1_1124 p)

private theorem ec59007_799_1_1191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.mul (Nat.succ (nat_lit 51539607551999998)) ec59007_799_1_756) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_905 p ec59007_799_1_756 Bool.true (nat_lit 51539607551999998) (ec59007_799_1_1189 p)

private theorem ec59007_799_1_1192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) ec59007_799_1_843 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_849 ec59007_799_1_843) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_903 p ec59007_799_1_849 ec59007_799_1_843 Bool.false Bool.false (ec59007_799_1_1190 p)

private theorem ec59007_799_1_1193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) ec59007_799_1_828 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_760 ec59007_799_1_828) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_903 p ec59007_799_1_760 ec59007_799_1_828 Bool.true Bool.false (ec59007_799_1_1191 p)

private theorem ec59007_799_1_1194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_786 ec59007_799_1_856) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1138 p (ec59007_799_1_1127 p)

private theorem ec59007_799_1_1195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) ec59007_799_1_875 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_872 ec59007_799_1_875) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_903 p ec59007_799_1_872 ec59007_799_1_875 Bool.false Bool.false (ec59007_799_1_1194 p)

private theorem ec59007_799_1_1196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_803 ec59007_799_1_747) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1062 p (ec59007_799_1_1175 p)

private theorem ec59007_799_1_1197 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_799_1_363 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_799_1_132 p) ec59007_799_1_36) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_566 ec59007_799_1_750) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1112 p (ec59007_799_1_1165 p)

private theorem ec59007_799_1_1198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) ec59007_799_1_833 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_847 ec59007_799_1_833) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_903 p ec59007_799_1_847 ec59007_799_1_833 Bool.false Bool.false (ec59007_799_1_1196 p)

private theorem ec59007_799_1_1199 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_566 ec59007_799_1_750) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1197 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec59007_799_1_346 p) (ec59007_799_1_72 p) Bool.false (nat_lit 64) (nat_lit 1) (ec59007_799_1_341 p) ((by decide +kernel))).1 (ec59007_799_1_578 p))

private theorem ec59007_799_1_1200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_758 ec59007_799_1_795) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1171 p (ec59007_799_1_1101 p)

private theorem ec59007_799_1_1201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_799_1_801) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_905 p ec59007_799_1_801 Bool.false (nat_lit 19660799) (ec59007_799_1_1199 p)

private theorem ec59007_799_1_1202 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_773 ec59007_799_1_778) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1151 p (ec59007_799_1_1143 p)

private theorem ec59007_799_1_1203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_591 ec59007_799_1_745) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1126 p (ec59007_799_1_1183 p)

private theorem ec59007_799_1_1204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_781 ec59007_799_1_818) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1140 p (ec59007_799_1_1186 p)

private theorem ec59007_799_1_1205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) ec59007_799_1_859 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_854 ec59007_799_1_859) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_903 p ec59007_799_1_854 ec59007_799_1_859 Bool.true Bool.true (ec59007_799_1_1204 p)

private theorem ec59007_799_1_1206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_759 ec59007_799_1_764) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1172 p (ec59007_799_1_1161 p)

private theorem ec59007_799_1_1207 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_767 ec59007_799_1_844) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1159 p (ec59007_799_1_1200 p)

private theorem ec59007_799_1_1208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) ec59007_799_1_881 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_861 ec59007_799_1_881) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_903 p ec59007_799_1_861 ec59007_799_1_881 Bool.false Bool.true (ec59007_799_1_1207 p)

private theorem ec59007_799_1_1209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_772 ec59007_799_1_798) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1152 p (ec59007_799_1_1203 p)

private theorem ec59007_799_1_1210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) ec59007_799_1_878 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_848 ec59007_799_1_878) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_903 p ec59007_799_1_848 ec59007_799_1_878 Bool.true Bool.false (ec59007_799_1_1209 p)

private theorem ec59007_799_1_1211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_822 ec59007_799_1_802) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1182 p (ec59007_799_1_1201 p)

private theorem ec59007_799_1_1212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_849 ec59007_799_1_843) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1192 p (ec59007_799_1_1202 p)

private theorem ec59007_799_1_1213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_847 ec59007_799_1_833) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1198 p (ec59007_799_1_1206 p)

private theorem ec59007_799_1_1214 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_854 ec59007_799_1_859) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1205 p (ec59007_799_1_1211 p)

private theorem ec59007_799_1_1215 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_872 ec59007_799_1_875) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1195 p (ec59007_799_1_1213 p)

private theorem ec59007_799_1_1216 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_848 ec59007_799_1_878) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1210 p (ec59007_799_1_1212 p)

private theorem ec59007_799_1_1217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) ec59007_799_1_890 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_886 ec59007_799_1_890) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_903 p ec59007_799_1_886 ec59007_799_1_890 Bool.true Bool.false (ec59007_799_1_1216 p)

private theorem ec59007_799_1_1218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_861 ec59007_799_1_881) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1208 p (ec59007_799_1_1214 p)

private theorem ec59007_799_1_1219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) ec59007_799_1_911 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_892 ec59007_799_1_911) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_903 p ec59007_799_1_892 ec59007_799_1_911 Bool.true Bool.true (ec59007_799_1_1218 p)

private theorem ec59007_799_1_1220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_886 ec59007_799_1_890) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_1217 p (ec59007_799_1_1215 p)

private theorem ec59007_799_1_1221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) ec59007_799_1_915 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_799_1_896 p) (Nat.add ec59007_799_1_914 ec59007_799_1_915) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_799_1_903 p ec59007_799_1_914 ec59007_799_1_915 Bool.true Bool.true (ec59007_799_1_1220 p)

private theorem ec59007_799_1_1222 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_799_1_689 p) (ec59007_799_1_288 p)) → @LT.lt Real Real.instLT (ec59007_799_1_288 p) (ec59007_799_1_689 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_799_1_689 p) (ec59007_799_1_288 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec59007_799_1_689 p) (ec59007_799_1_288 p) h

private theorem ec59007_799_1_1223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_799_1_689 p) (ec59007_799_1_288 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_799_1_689 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_799_1_689 p) (ec59007_799_1_288 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_799_1_288 p) (ec59007_799_1_689 p) ((ec59007_799_1_229 p).1 (ec59007_799_1_32 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_799_1_331 p) (OAI.NumberTheory.ABC.Effective.Params.H p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_799_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 500))).1 (ec59007_799_1_391 p))) (ec59007_799_1_1222 p h)

private theorem ec59007_799_1_1224 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_799_1_689 p) (ec59007_799_1_288 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_799_1_428 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_799_1_689 p) (ec59007_799_1_288 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_799_1_428 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_799_1_428 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec59007_799_1_689 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec59007_799_1_684 p).1 (ec59007_799_1_698 p)) (ec59007_799_1_1223 p h))

private theorem ec59007_799_1_1225 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_799_1_689 p) (ec59007_799_1_288 p)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_799_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_799_1_689 p) (ec59007_799_1_288 p))) ↦ (ec59007_799_1_186 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_799_1_58 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_799_1_58 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec59007_799_1_428 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_799_1_58 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_799_1_335 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_799_1_428 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec59007_799_1_422 p).1 (ec59007_799_1_609 p)) (ec59007_799_1_1224 p h))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_799_1_331 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec59007_799_1_254 p).1 (ec59007_799_1_527 p)) (ec59007_799_1_391 p))

private theorem ec59007_799_1_1226 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_799_1_689 p) (ec59007_799_1_288 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_799_1_689 p) (ec59007_799_1_288 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 3802951800684688131321629309388718080) ec59007_799_1_547 (ec59007_799_1_893 p) (Nat.add ec59007_799_1_914 ec59007_799_1_915) (ec59007_799_1_1221 p (ec59007_799_1_1219 p (ec59007_799_1_903 p ec59007_799_1_880 ec59007_799_1_882 Bool.false Bool.true (ec59007_799_1_903 p ec59007_799_1_835 ec59007_799_1_866 Bool.false Bool.false (ec59007_799_1_905 p ec59007_799_1_834 Bool.false (nat_lit 19660799) (ec59007_799_1_1131 p ((ec59007_799_1_684 p).2.1 (ec59007_799_1_1223 p h)))) (ec59007_799_1_903 p ec59007_799_1_838 ec59007_799_1_816 Bool.false Bool.false (ec59007_799_1_905 p ec59007_799_1_837 Bool.false (nat_lit 19660799) (ec59007_799_1_1108 p ((ec59007_799_1_422 p).2.2.2.2.1 (ec59007_799_1_1224 p h)))) (ec59007_799_1_1188 p))) (ec59007_799_1_903 p ec59007_799_1_860 ec59007_799_1_855 Bool.true Bool.true (ec59007_799_1_903 p ec59007_799_1_796 ec59007_799_1_829 Bool.true Bool.false (ec59007_799_1_905 p ec59007_799_1_793 Bool.true (nat_lit 19660799) (ec59007_799_1_1100 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec59007_799_1_288 p) (ec59007_799_1_689 p) (ec59007_799_1_1222 p h) (ec59007_799_1_1225 p h)))) (ec59007_799_1_905 p ec59007_799_1_827 Bool.false (nat_lit 19660799) (ec59007_799_1_1153 p ((ec59007_799_1_229 p).2.2.2.2.2.2.1 (ec59007_799_1_1225 p h))))) (ec59007_799_1_1193 p (ec59007_799_1_905 p ec59007_799_1_826 Bool.false (nat_lit 19660799) (ec59007_799_1_1148 p (ec59007_799_1_59 (nat_lit 1) (ec59007_799_1_571 p) (ec59007_799_1_513 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_799_1_571 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_799_1_571 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec59007_799_1_689 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_799_1_571 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_799_1_428 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_799_1_689 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec59007_799_1_681 p).1 (ec59007_799_1_698 p)) (ec59007_799_1_1223 p h))) (ec59007_799_1_1102 p))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Enough separation between cheap labels and target. -/
lemma height_gap_q842_oai (ℓ : p.primes) :
    p.σ.separation * p.height (some ℓ) ≤ p.height none := by
  rw [Params.height, Params.height]
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec59007_799_1_689 p) (ec59007_799_1_288 p)) (ec59007_799_1_1226 p))

open OAI.NumberTheory.Transcendence.Tensor

end OAI.NumberTheory.ABC.Effective.Price
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Price.height_gap_q842_oai := @OAI.NumberTheory.ABC.Effective.Price.height_gap_q842_oai
