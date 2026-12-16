-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3725_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:33:19.283317+00:00
-- url     : https://prove2.me/submissions/8b70f674-55d6-4647-8893-0bf2a523d26b

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_c9.hex_5f.Def_OAIQ842AE003
import Definitions.hex_19.hex_d4.Def_OAIQ842AE009
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_71.hex_8a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist_q842
import Theorems.hex_d2.hex_ed.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join_q842
import Theorems.hex_30.hex_b3.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left_q842
import Theorems.hex_57.hex_3a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge_q842
import Theorems.hex_04.hex_04.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right_q842
import Theorems.hex_0d.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_single_q842
import Theorems.hex_d3.hex_fa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeL_q842
import Theorems.hex_5a.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeR_q842
import Theorems.hex_fa.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_q842
import Theorems.hex_d0.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_1f.hex_24.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_q842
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
import Theorems.hex_29.hex_83.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kinv_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_85.hex_e0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842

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
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_NetworkConstruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

namespace Plan

noncomputable section

variable {p : Params} (r : Plan p) {P : PacketSys (G p.s ℤ)} (b : Pad p P r.pad)

private theorem ec41470_2444_1_21 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_2444_1_15 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_2444_1_15 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2444_1_15 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_2444_1_15 p) → @LE.le Real Real.instLE (ec41470_2444_1_15 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_2444_1_15 p)

private theorem ec41470_2444_1_36 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_2444_1_15 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) ec41470_2444_1_11)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) ec41470_2444_1_11)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_2444_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2444_1_15 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_2444_1_15 p) → @LE.le Real Real.instLE (ec41470_2444_1_15 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) ec41470_2444_1_11) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_2444_1_21 p ec41470_2444_1_11 ((by decide +kernel))).2

private theorem ec41470_2444_1_59 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_2444_1_43 ec41470_2444_1_10) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_2444_1_10) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_2444_1_10) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_2444_1_43 ec41470_2444_1_10 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_2444_1_95 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2444_1_9 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93

private theorem ec41470_2444_1_96 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2444_1_9 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93

private theorem ec41470_2444_1_97 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 ec41470_2444_1_9 ec41470_2444_1_93 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93

private theorem ec41470_2444_1_132 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 ec41470_2444_1_0 ec41470_2444_1_31 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 ec41470_2444_1_0 ec41470_2444_1_70 ec41470_2444_1_31 ec41470_2444_1_97

private theorem ec41470_2444_1_145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)

private theorem ec41470_2444_1_146 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2444_1_51 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)

private theorem ec41470_2444_1_147 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2444_1_51 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)

private theorem ec41470_2444_1_149 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_51 (ec41470_2444_1_144 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)

private theorem ec41470_2444_1_157 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2444_1_148 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2444_1_148 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2444_1_148 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_2444_1_148 p r)

private theorem ec41470_2444_1_160 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_48 (ec41470_2444_1_142 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_48 (ec41470_2444_1_92 p) (ec41470_2444_1_142 p r) (ec41470_2444_1_149 p r)

private theorem ec41470_2444_1_161 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_2444_1_70 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 (Nat.add ec41470_2444_1_32 ec41470_2444_1_42) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_2444_1_70 (nat_lit 0) (ec41470_2444_1_16 ec41470_2444_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_2444_1_98) (ec41470_2444_1_96 ec41470_2444_1_0 ec41470_2444_1_70 ec41470_2444_1_31 ec41470_2444_1_97) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_2444_1_98 ec41470_2444_1_32 ec41470_2444_1_42 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_2444_1_98 ec41470_2444_1_26 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_2444_1_98 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_2444_1_18 (nat_lit 0) ec41470_2444_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_2444_1_98) (ec41470_2444_1_95 (nat_lit 1) ec41470_2444_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_2444_1_132) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_2444_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_2444_1_18) ec41470_2444_1_70 ec41470_2444_1_27 ec41470_2444_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_2444_1_98 ec41470_2444_1_18 ec41470_2444_1_23 (nat_lit 10000000000) (ec41470_2444_1_96 (nat_lit 1) ec41470_2444_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_2444_1_132)) (ec41470_2444_1_95 ec41470_2444_1_0 ec41470_2444_1_70 ec41470_2444_1_31 ec41470_2444_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_2444_1_70 ec41470_2444_1_18 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_2444_1_59)))

private theorem ec41470_2444_1_162 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_2444_1_15 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_2444_1_70 (ec41470_2444_1_15 p) ec41470_2444_1_161 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec41470_2444_1_163 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_44 (ec41470_2444_1_140 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_44 (ec41470_2444_1_13 p r) (ec41470_2444_1_140 p) (ec41470_2444_1_160 p r)

private theorem ec41470_2444_1_164 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_40 (ec41470_2444_1_137 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_40 (ec41470_2444_1_50 p) (ec41470_2444_1_137 p) (ec41470_2444_1_163 p r)

private theorem ec41470_2444_1_165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_38 (ec41470_2444_1_134 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_38 ec41470_2444_1_8 (ec41470_2444_1_134 p) (ec41470_2444_1_164 p r)

private theorem ec41470_2444_1_166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)) ec41470_2444_1_6 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2444_1_51 ec41470_2444_1_35) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_147 p r ec41470_2444_1_35 ec41470_2444_1_6 (ec41470_2444_1_133 p) (ec41470_2444_1_165 p r)

private theorem ec41470_2444_1_167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_35 (ec41470_2444_1_133 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_35 ec41470_2444_1_6 (ec41470_2444_1_133 p) (ec41470_2444_1_165 p r)

private theorem ec41470_2444_1_168 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_34 (ec41470_2444_1_129 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_34 ec41470_2444_1_5 (ec41470_2444_1_129 p) (ec41470_2444_1_167 p r)

private theorem ec41470_2444_1_169 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_30 (ec41470_2444_1_128 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_30 ec41470_2444_1_7 (ec41470_2444_1_128 p) (ec41470_2444_1_168 p r)

private theorem ec41470_2444_1_170 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_28 (ec41470_2444_1_122 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_28 ec41470_2444_1_45 (ec41470_2444_1_122 p) (ec41470_2444_1_169 p r)

private theorem ec41470_2444_1_172 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_20 (ec41470_2444_1_114 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_20 (ec41470_2444_1_24 p) (ec41470_2444_1_114 p) (ec41470_2444_1_170 p r)

private theorem ec41470_2444_1_178 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2444_1_148 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_2444_1_49 p) ec41470_2444_1_6) (Nat.add ec41470_2444_1_62 ec41470_2444_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_2444_1_148 p r) (ec41470_2444_1_49 p) ec41470_2444_1_6 ec41470_2444_1_62 ec41470_2444_1_79 (ec41470_2444_1_147 p r ec41470_2444_1_12 (ec41470_2444_1_49 p) ec41470_2444_1_94 (ec41470_2444_1_172 p r)) (ec41470_2444_1_166 p r)

private theorem ec41470_2444_1_182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_2444_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_2444_1_49 p) ec41470_2444_1_6) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2444_1_148 p r) (Nat.add ec41470_2444_1_90 ec41470_2444_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_157 p r (ec41470_2444_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_2444_1_49 p) ec41470_2444_1_6) ec41470_2444_1_90 ec41470_2444_1_107 (ec41470_2444_1_146 p r ec41470_2444_1_48 (ec41470_2444_1_92 p) (ec41470_2444_1_142 p r) (ec41470_2444_1_149 p r)) (ec41470_2444_1_178 p r)

private theorem ec41470_2444_1_191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2444_1_148 p r) (Nat.add ec41470_2444_1_90 ec41470_2444_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_182 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_2444_1_89 p) (ec41470_2444_1_46 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_2444_1_41 (ec41470_2444_1_46 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))) ((by decide +kernel))).1 ((ec41470_2444_1_36 p).1 (ec41470_2444_1_162 p)))

private theorem ec41470_3400_1_0 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

private theorem ec41470_3400_1_9 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec41470_3400_1_39 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 6)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv_q842 Bool.false (nat_lit 6)

private theorem ec41470_3400_1_53 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))))) (And (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (@OAI.NumberTheory.ABC.Effective.Fold.Plan.bounds p r).2

private theorem ec41470_3400_1_55 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_9 p).1

private theorem ec41470_3400_1_68 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1_53 p r).1

private theorem ec41470_3400_1_69 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec41470_3400_1_176 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec41470_3400_1_140 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3400_1_140 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_3400_1_140

private theorem ec41470_3400_1_189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_111 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LE.le Real Real.instLE (ec41470_3400_1_111 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_3400_1_111 p)

private theorem ec41470_3400_1_198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_87 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_87 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_87 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_87 p) → @LE.le Real Real.instLE (ec41470_3400_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_3400_1_87 p)

private theorem ec41470_3400_1_225 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 8) (nat_lit 3) (nat_lit 2) ((by decide +kernel))

private theorem ec41470_3400_1_352 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 6) (nat_lit 1) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel))

private theorem ec41470_3400_1_357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_84)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_84)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_84) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_69 p ec41470_3400_1_84 ((by decide +kernel))).2

private theorem ec41470_3400_1_359 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec41470_3400_1_400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_77) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec41470_3400_1_111 p) ec41470_3400_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 107))).1

private theorem ec41470_3400_1_433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_94)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_111 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LE.le Real Real.instLE (ec41470_3400_1_111 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_94) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_189 p ec41470_3400_1_94 ((by decide +kernel))).2

private theorem ec41470_3400_1_495 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec41470_3400_1_463 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3400_1_463 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_3400_1_463

private theorem ec41470_3400_1_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1_510 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1_510 p))) (ec41470_3400_1_510 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3400_1_510 p)

private theorem ec41470_3400_1_521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1_508 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1_508 p))) (ec41470_3400_1_508 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3400_1_508 p)

private theorem ec41470_3400_1_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1_514 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec41470_3400_1_514 p)

private theorem ec41470_3400_1_535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1_508 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_521 p).1

private theorem ec41470_3400_1_536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1_510 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_519 p).1

private theorem ec41470_3400_1_549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1_509 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_509 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_509 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_509 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_509 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1_509 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_509 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_509 p))) (@LE.le Real Real.instLE (ec41470_3400_1_509 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1_509 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3400_1_509 p)

private theorem ec41470_3400_1_625 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_3400_1_486 ec41470_3400_1_103) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_3400_1_103) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_3400_1_103) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_3400_1_486 ec41470_3400_1_103 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_3400_1_727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_508 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_508 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_3400_1_508 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec41470_3400_1_87 p) ec41470_3400_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

private theorem ec41470_3400_1_731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1_723 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_723 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec41470_3400_1_723 p)

private theorem ec41470_3400_1_835 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_514 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_553 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_514 p) → @LT.lt Real Real.instLT (ec41470_3400_1_553 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_514 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_553 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_514 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1_553 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_514 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_553 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_514 p) → @LE.le Real Real.instLE (ec41470_3400_1_553 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_514 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_553 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_514 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1_553 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_514 p) → @LE.le Real Real.instLE (ec41470_3400_1_514 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_553 p) → @LE.le Real Real.instLE (ec41470_3400_1_553 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_514 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_553 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_514 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_553 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)

private theorem ec41470_3400_1_856 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_522 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_3400_1_522 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_3400_1_55 p) (ec41470_3400_1_535 p)

private theorem ec41470_3400_1_861 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_522 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_3400_1_535 p) (ec41470_3400_1_55 p)

private theorem ec41470_3400_1_888 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_87 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_518 p) (ec41470_3400_1_87 p) (ec41470_3400_1_536 p) (ec41470_3400_1_0 p)

private theorem ec41470_3400_1_889 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_518 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_87 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_3400_1_518 p) (ec41470_3400_1_87 p) (ec41470_3400_1_0 p) (ec41470_3400_1_536 p)

private theorem ec41470_3400_1_910 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_110 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850

private theorem ec41470_3400_1_913 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_110 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850

private theorem ec41470_3400_1_915 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 ec41470_3400_1_110 ec41470_3400_1_850 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850

private theorem ec41470_3400_1_950 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_84) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_357 p).1 (ec41470_3400_1_861 p)

private theorem ec41470_3400_1_975 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) ec41470_3400_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_198 p ec41470_3400_1_113 ((by decide +kernel))).2.1 (ec41470_3400_1_888 p)

private theorem ec41470_3400_1_1446 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 ec41470_3400_1_5 ec41470_3400_1_319 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 ec41470_3400_1_5 ec41470_3400_1_702 ec41470_3400_1_319 ec41470_3400_1_915

private theorem ec41470_3400_1_1500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_807 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_470 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3400_1_807 p) (ec41470_3400_1_470 p) Bool.false (nat_lit 2) (nat_lit 1) (ec41470_3400_1_495 (ec41470_3400_1_470 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))) ((by decide +kernel))).1 (ec41470_3400_1_950 p)

private theorem ec41470_3400_1_2075 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1_948 p) (ec41470_3400_1_860 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec41470_3400_1_514 p) (ec41470_3400_1_723 p) (ec41470_3400_1_553 p) (ec41470_3400_1_948 p) (ec41470_3400_1_860 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_q842 (ec41470_3400_1_609 p (ec41470_3400_1_723 p)) (ec41470_3400_1_948 p) (ec41470_3400_1_1034 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec41470_3400_1_514 p) (ec41470_3400_1_723 p) (ec41470_3400_1_693 p) (ec41470_3400_1_844 p) (ec41470_3400_1_1034 p) (ec41470_3400_1_525 p) (ec41470_3400_1_731 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec41470_3400_1_514 p) ec41470_3400_1_140 (ec41470_3400_1_844 p) (ec41470_3400_1_844 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec41470_3400_1_844 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec41470_3400_1_723 p) (ec41470_3400_1_514 p) (ec41470_3400_1_844 p) (ec41470_3400_1_693 p) (ec41470_3400_1_1034 p) (ec41470_3400_1_731 p) (ec41470_3400_1_525 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec41470_3400_1_514 p) (ec41470_3400_1_844 p) ec41470_3400_1_140 (ec41470_3400_1_844 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_q842 (ec41470_3400_1_844 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec41470_3400_1_860 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1_723 p) (ec41470_3400_1_553 p) Bool.false (nat_lit 1) (nat_lit 0) (ec41470_3400_1_176 (ec41470_3400_1_553 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842))

private theorem ec41470_3400_1_2079 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_702 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 (Nat.add ec41470_3400_1_348 ec41470_3400_1_485) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_702 (nat_lit 0) (ec41470_3400_1_132 ec41470_3400_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_3400_1_911) (ec41470_3400_1_913 ec41470_3400_1_5 ec41470_3400_1_702 ec41470_3400_1_319 ec41470_3400_1_915) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3400_1_911 ec41470_3400_1_348 ec41470_3400_1_485 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3400_1_911 ec41470_3400_1_255 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3400_1_911 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_140 (nat_lit 0) ec41470_3400_1_162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_3400_1_911) (ec41470_3400_1_910 (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_3400_1_1446) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3400_1_911 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_3400_1_140) ec41470_3400_1_702 ec41470_3400_1_279 ec41470_3400_1_234 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3400_1_911 ec41470_3400_1_140 ec41470_3400_1_183 (nat_lit 10000000000) (ec41470_3400_1_913 (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_3400_1_1446)) (ec41470_3400_1_910 ec41470_3400_1_5 ec41470_3400_1_702 ec41470_3400_1_319 ec41470_3400_1_915) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_3400_1_702 ec41470_3400_1_140 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_3400_1_625)))

private theorem ec41470_3400_1_2085 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_111 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_702 (ec41470_3400_1_111 p) ec41470_3400_1_2079 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec41470_3400_1_2089 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_948 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_860 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1_948 p) (ec41470_3400_1_860 p) (ec41470_3400_1_2075 p)

private theorem ec41470_3400_1_2099 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_835 p).1 (ec41470_3400_1_975 p) ((ec41470_3400_1_549 p).2.1 ((ec41470_3400_1_433 p).1 (ec41470_3400_1_2085 p)))

private theorem ec41470_3400_1_2102 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_514 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_553 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_835 p).2.2.2.2.2.2.2.2.2.2.1 (ec41470_3400_1_2099 p)

private theorem ec41470_3400_1_2183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)

private theorem ec41470_3400_1_2184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)

private theorem ec41470_3400_1_2186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)

private theorem ec41470_3400_1_2187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)

private theorem ec41470_3400_1_2188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2197 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) ec41470_3400_1_140 ec41470_3400_1_1103 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3400_1_140) (Nat.mul n ec41470_3400_1_1103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2189 p r ec41470_3400_1_140 ec41470_3400_1_1103

private theorem ec41470_3400_1_2205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) ec41470_3400_1_58 ec41470_3400_1_1255 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3400_1_58) (Nat.mul n ec41470_3400_1_1255) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2189 p r ec41470_3400_1_58 ec41470_3400_1_1255

private theorem ec41470_3400_1_2274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1075 (ec41470_3400_1_2156 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_1075 (ec41470_3400_1_445 p r) (ec41470_3400_1_2156 p r) (ec41470_3400_1_2184 p r)

private theorem ec41470_3400_1_2310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2225 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2242 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_2225 ec41470_3400_1_2242) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_2225 ec41470_3400_1_2242

private theorem ec41470_3400_1_2311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2225 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2242 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_2225 ec41470_3400_1_2242) (Bool.or Bool.true t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2310 p r Bool.true

private theorem ec41470_3400_1_2312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2225 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2242 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_2225 ec41470_3400_1_2242) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2311 p r Bool.true

private theorem ec41470_3400_1_2369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) ec41470_3400_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_1065) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_1065 ec41470_3400_1_57 (ec41470_3400_1_2152 p r) (ec41470_3400_1_2274 p r)

private theorem ec41470_3400_1_2370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1065 (ec41470_3400_1_2152 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_1065 ec41470_3400_1_57 (ec41470_3400_1_2152 p r) (ec41470_3400_1_2274 p r)

private theorem ec41470_3400_1_2439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1061 (ec41470_3400_1_2146 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_1061 (ec41470_3400_1_602 p r) (ec41470_3400_1_2146 p r) (ec41470_3400_1_2370 p r)

private theorem ec41470_3400_1_2463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1048 (ec41470_3400_1_2144 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_1048 (ec41470_3400_1_498 p) (ec41470_3400_1_2144 p r) (ec41470_3400_1_2439 p r)

private theorem ec41470_3400_1_2464 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_498 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_1048) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_1048 (ec41470_3400_1_498 p) (ec41470_3400_1_2144 p r) (ec41470_3400_1_2439 p r)

private theorem ec41470_3400_1_2482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) ec41470_3400_1_58 ec41470_3400_1_1255 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_498 p) ec41470_3400_1_58) (Nat.add ec41470_3400_1_1475 ec41470_3400_1_1255) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2190 p r (ec41470_3400_1_498 p) ec41470_3400_1_58 ec41470_3400_1_1475 ec41470_3400_1_1255 (ec41470_3400_1_2464 p r)

private theorem ec41470_3400_1_2492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1040 (ec41470_3400_1_2135 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_1040 (ec41470_3400_1_1226 p) (ec41470_3400_1_2135 p r) (ec41470_3400_1_2463 p r)

private theorem ec41470_3400_1_2509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1027 (ec41470_3400_1_2130 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_1027 (ec41470_3400_1_814 p) (ec41470_3400_1_2130 p r) (ec41470_3400_1_2492 p r)

private theorem ec41470_3400_1_2510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_814 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_1027) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_1027 (ec41470_3400_1_814 p) (ec41470_3400_1_2130 p r) (ec41470_3400_1_2492 p r)

private theorem ec41470_3400_1_2516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_575 p) ec41470_3400_1_1690 → @Eq Real (ec41470_3400_1_814 p) (ec41470_3400_1_575 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1453 ec41470_3400_1_1690) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2196 p r (ec41470_3400_1_814 p) (ec41470_3400_1_575 p) ec41470_3400_1_1453 ec41470_3400_1_1690 (ec41470_3400_1_2510 p r)

private theorem ec41470_3400_1_2522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1007 (ec41470_3400_1_2128 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_1007 (ec41470_3400_1_180 p) (ec41470_3400_1_2128 p r) (ec41470_3400_1_2509 p r)

private theorem ec41470_3400_1_2534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_993 (ec41470_3400_1_2121 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_993 (ec41470_3400_1_543 p) (ec41470_3400_1_2121 p r) (ec41470_3400_1_2522 p r)

private theorem ec41470_3400_1_2549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_980 (ec41470_3400_1_2118 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_980 (ec41470_3400_1_115 p r) (ec41470_3400_1_2118 p r) (ec41470_3400_1_2534 p r)

private theorem ec41470_3400_1_2550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_115 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_980) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_980 (ec41470_3400_1_115 p r) (ec41470_3400_1_2118 p r) (ec41470_3400_1_2534 p r)

private theorem ec41470_3400_1_2559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1_115 p r))) (Nat.mul (nat_lit 65536) ec41470_3400_1_1437) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2191 p r (ec41470_3400_1_115 p r) ec41470_3400_1_1437 (nat_lit 65536) (ec41470_3400_1_2550 p r)

private theorem ec41470_3400_1_2565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_973 (ec41470_3400_1_2113 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_973 (ec41470_3400_1_187 p) (ec41470_3400_1_2113 p r) (ec41470_3400_1_2549 p r)

private theorem ec41470_3400_1_2571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_48 p r) ec41470_3400_1_200) ec41470_3400_1_1553 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1_115 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_48 p r) ec41470_3400_1_200) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1440 ec41470_3400_1_1553) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2195 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1_115 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_48 p r) ec41470_3400_1_200) ec41470_3400_1_1440 ec41470_3400_1_1553 (ec41470_3400_1_2559 p r)

private theorem ec41470_3400_1_2581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_959 (ec41470_3400_1_2107 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_959 (ec41470_3400_1_956 p) (ec41470_3400_1_2107 p r) (ec41470_3400_1_2565 p r)

private theorem ec41470_3400_1_2583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_956 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_959) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_959 (ec41470_3400_1_956 p) (ec41470_3400_1_2107 p r) (ec41470_3400_1_2565 p r)

private theorem ec41470_3400_1_2601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_949 (ec41470_3400_1_2098 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_949 (ec41470_3400_1_1035 p) (ec41470_3400_1_2098 p r) (ec41470_3400_1_2581 p r)

private theorem ec41470_3400_1_2612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_945 (ec41470_3400_1_2090 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_945 (ec41470_3400_1_548 p) (ec41470_3400_1_2090 p r) (ec41470_3400_1_2601 p r)

private theorem ec41470_3400_1_2625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_928 (ec41470_3400_1_2083 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_928 (ec41470_3400_1_71 p) (ec41470_3400_1_2083 p r) (ec41470_3400_1_2612 p r)

private theorem ec41470_3400_1_2633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_918 (ec41470_3400_1_2074 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_918 (ec41470_3400_1_883 p) (ec41470_3400_1_2074 p r) (ec41470_3400_1_2625 p r)

private theorem ec41470_3400_1_2634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_883 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_918) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_918 (ec41470_3400_1_883 p) (ec41470_3400_1_2074 p r) (ec41470_3400_1_2625 p r)

private theorem ec41470_3400_1_2635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_883 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_918) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_918 (ec41470_3400_1_883 p) (ec41470_3400_1_2074 p r) (ec41470_3400_1_2625 p r)

private theorem ec41470_3400_1_2641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_956 p) ec41470_3400_1_1422 → @Eq Real (ec41470_3400_1_956 p) (ec41470_3400_1_883 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1381 ec41470_3400_1_1422) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2198 p r (ec41470_3400_1_883 p) (ec41470_3400_1_956 p) ec41470_3400_1_1381 ec41470_3400_1_1422 (ec41470_3400_1_2634 p r)

private theorem ec41470_3400_1_2645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_56 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_912) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_912 (ec41470_3400_1_56 p) (ec41470_3400_1_2070 p r) (ec41470_3400_1_2633 p r)

private theorem ec41470_3400_1_2647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_912 (ec41470_3400_1_2070 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_912 (ec41470_3400_1_56 p) (ec41470_3400_1_2070 p r) (ec41470_3400_1_2633 p r)

private theorem ec41470_3400_1_2656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_894 (ec41470_3400_1_2059 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_894 (ec41470_3400_1_504 p) (ec41470_3400_1_2059 p r) (ec41470_3400_1_2647 p r)

private theorem ec41470_3400_1_2670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_865 (ec41470_3400_1_2052 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_865 (ec41470_3400_1_508 p) (ec41470_3400_1_2052 p r) (ec41470_3400_1_2656 p r)

private theorem ec41470_3400_1_2671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_508 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_865) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_865 (ec41470_3400_1_508 p) (ec41470_3400_1_2052 p r) (ec41470_3400_1_2656 p r)

private theorem ec41470_3400_1_2682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) ec41470_3400_1_200 ec41470_3400_1_1128 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_508 p) ec41470_3400_1_200) (Nat.add ec41470_3400_1_1362 ec41470_3400_1_1128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2190 p r (ec41470_3400_1_508 p) ec41470_3400_1_200 ec41470_3400_1_1362 ec41470_3400_1_1128 (ec41470_3400_1_2671 p r)

private theorem ec41470_3400_1_2686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_556 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_854) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_854 (ec41470_3400_1_556 p) (ec41470_3400_1_2045 p r) (ec41470_3400_1_2670 p r)

private theorem ec41470_3400_1_2687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_854 (ec41470_3400_1_2045 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_854 (ec41470_3400_1_556 p) (ec41470_3400_1_2045 p r) (ec41470_3400_1_2670 p r)

private theorem ec41470_3400_1_2702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_56 p) ec41470_3400_1_1373 → @LE.le Real Real.instLE (ec41470_3400_1_556 p) (ec41470_3400_1_56 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1354 ec41470_3400_1_1373) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2197 p r (ec41470_3400_1_556 p) (ec41470_3400_1_56 p) ec41470_3400_1_1354 ec41470_3400_1_1373 (ec41470_3400_1_2686 p r)

private theorem ec41470_3400_1_2705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_841 (ec41470_3400_1_2037 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_841 (ec41470_3400_1_510 p) (ec41470_3400_1_2037 p r) (ec41470_3400_1_2687 p r)

private theorem ec41470_3400_1_2720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_831 (ec41470_3400_1_2031 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_831 (ec41470_3400_1_557 p) (ec41470_3400_1_2031 p r) (ec41470_3400_1_2705 p r)

private theorem ec41470_3400_1_2722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_557 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_831) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_831 (ec41470_3400_1_557 p) (ec41470_3400_1_2031 p r) (ec41470_3400_1_2705 p r)

private theorem ec41470_3400_1_2734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_188 p) ec41470_3400_1_1186 → @LE.le Real Real.instLE (ec41470_3400_1_557 p) (ec41470_3400_1_188 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1340 ec41470_3400_1_1186) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2197 p r (ec41470_3400_1_557 p) (ec41470_3400_1_188 p) ec41470_3400_1_1340 ec41470_3400_1_1186 (ec41470_3400_1_2722 p r)

private theorem ec41470_3400_1_2737 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_819 (ec41470_3400_1_2026 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_819 (ec41470_3400_1_112 p) (ec41470_3400_1_2026 p r) (ec41470_3400_1_2720 p r)

private theorem ec41470_3400_1_2751 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_799) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_799 ec41470_3400_1_73 (ec41470_3400_1_2022 p r) (ec41470_3400_1_2737 p r)

private theorem ec41470_3400_1_2752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_799 (ec41470_3400_1_2022 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_799 ec41470_3400_1_73 (ec41470_3400_1_2022 p r) (ec41470_3400_1_2737 p r)

private theorem ec41470_3400_1_2764 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) ec41470_3400_1_138 ec41470_3400_1_1266 → @Eq Real ec41470_3400_1_73 ec41470_3400_1_138 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1326 ec41470_3400_1_1266) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2196 p r ec41470_3400_1_73 ec41470_3400_1_138 ec41470_3400_1_1326 ec41470_3400_1_1266 (ec41470_3400_1_2751 p r)

private theorem ec41470_3400_1_2772 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_780 (ec41470_3400_1_2009 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_780 (ec41470_3400_1_212 p) (ec41470_3400_1_2009 p r) (ec41470_3400_1_2752 p r)

private theorem ec41470_3400_1_2796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_773 (ec41470_3400_1_1995 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_773 (ec41470_3400_1_211 p) (ec41470_3400_1_1995 p r) (ec41470_3400_1_2772 p r)

private theorem ec41470_3400_1_2814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_733 (ec41470_3400_1_1986 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_733 (ec41470_3400_1_186 p) (ec41470_3400_1_1986 p r) (ec41470_3400_1_2796 p r)

private theorem ec41470_3400_1_2829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_721 (ec41470_3400_1_1979 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_721 (ec41470_3400_1_546 p) (ec41470_3400_1_1979 p r) (ec41470_3400_1_2814 p r)

private theorem ec41470_3400_1_2841 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_696 (ec41470_3400_1_1970 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_696 (ec41470_3400_1_683 p) (ec41470_3400_1_1970 p r) (ec41470_3400_1_2829 p r)

private theorem ec41470_3400_1_2856 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_48 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_679) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_679 (ec41470_3400_1_48 p r) (ec41470_3400_1_1964 p r) (ec41470_3400_1_2841 p r)

private theorem ec41470_3400_1_2858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_679 (ec41470_3400_1_1964 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_679 (ec41470_3400_1_48 p r) (ec41470_3400_1_1964 p r) (ec41470_3400_1_2841 p r)

private theorem ec41470_3400_1_2867 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) ec41470_3400_1_200 ec41470_3400_1_1128 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_48 p r) ec41470_3400_1_200) (Nat.add ec41470_3400_1_1285 ec41470_3400_1_1128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2190 p r (ec41470_3400_1_48 p r) ec41470_3400_1_200 ec41470_3400_1_1285 ec41470_3400_1_1128 (ec41470_3400_1_2856 p r)

private theorem ec41470_3400_1_2868 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_646 (ec41470_3400_1_1941 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_646 (ec41470_3400_1_437 p) (ec41470_3400_1_1941 p r) (ec41470_3400_1_2858 p r)

private theorem ec41470_3400_1_2883 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_618 (ec41470_3400_1_1932 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_618 (ec41470_3400_1_506 p) (ec41470_3400_1_1932 p r) (ec41470_3400_1_2868 p r)

private theorem ec41470_3400_1_2895 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_956 p) (ec41470_3400_1_883 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1381 ec41470_3400_1_1422) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2641 p r (ec41470_3400_1_2583 p r)

private theorem ec41470_3400_1_2897 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) ec41470_3400_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_578) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_578 ec41470_3400_1_58 (ec41470_3400_1_1919 p r) (ec41470_3400_1_2883 p r)

private theorem ec41470_3400_1_2898 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_578 (ec41470_3400_1_1919 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_578 ec41470_3400_1_58 (ec41470_3400_1_1919 p r) (ec41470_3400_1_2883 p r)

private theorem ec41470_3400_1_2906 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1381 ec41470_3400_1_1422) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2895 p r (ec41470_3400_1_2089 p)

private theorem ec41470_3400_1_2915 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec41470_3400_1_58) (Nat.mul (nat_lit 3) ec41470_3400_1_1255) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2205 p r (nat_lit 3) (ec41470_3400_1_2897 p r)

private theorem ec41470_3400_1_2916 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec41470_3400_1_58) (Nat.mul (nat_lit 1) ec41470_3400_1_1255) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2205 p r (nat_lit 1) (ec41470_3400_1_2897 p r)

private theorem ec41470_3400_1_2919 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_580 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_552) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_552 (ec41470_3400_1_580 p) (ec41470_3400_1_1884 p r) (ec41470_3400_1_2898 p r)

private theorem ec41470_3400_1_2920 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_552 (ec41470_3400_1_1884 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_552 (ec41470_3400_1_580 p) (ec41470_3400_1_1884 p r) (ec41470_3400_1_2898 p r)

private theorem ec41470_3400_1_2924 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1736) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1736 Bool.false (nat_lit 22439526399) (ec41470_3400_1_2906 p r)

private theorem ec41470_3400_1_2933 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) ec41470_3400_1_61 ec41470_3400_1_1152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3400_1_135 ec41470_3400_1_61) (Nat.add ec41470_3400_1_1270 ec41470_3400_1_1152) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2190 p r ec41470_3400_1_135 ec41470_3400_1_61 ec41470_3400_1_1270 ec41470_3400_1_1152 (ec41470_3400_1_2916 p r)

private theorem ec41470_3400_1_2934 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_529 (ec41470_3400_1_1858 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_529 (ec41470_3400_1_104 p r) (ec41470_3400_1_1858 p r) (ec41470_3400_1_2920 p r)

private theorem ec41470_3400_1_2949 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_499 (ec41470_3400_1_1777 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_499 (ec41470_3400_1_720 p) (ec41470_3400_1_1777 p r) (ec41470_3400_1_2934 p r)

private theorem ec41470_3400_1_2963 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_479 (ec41470_3400_1_1658 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_479 (ec41470_3400_1_757 p) (ec41470_3400_1_1658 p r) (ec41470_3400_1_2949 p r)

private theorem ec41470_3400_1_2978 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_454 (ec41470_3400_1_1484 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_454 (ec41470_3400_1_1050 p) (ec41470_3400_1_1484 p r) (ec41470_3400_1_2963 p r)

private theorem ec41470_3400_1_2989 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_544 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_425) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_425 (ec41470_3400_1_544 p) (ec41470_3400_1_1328 p r) (ec41470_3400_1_2978 p r)

private theorem ec41470_3400_1_2990 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_425 (ec41470_3400_1_1328 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_425 (ec41470_3400_1_544 p) (ec41470_3400_1_1328 p r) (ec41470_3400_1_2978 p r)

private theorem ec41470_3400_1_3005 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_390 (ec41470_3400_1_1237 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_390 (ec41470_3400_1_188 p) (ec41470_3400_1_1237 p r) (ec41470_3400_1_2990 p r)

private theorem ec41470_3400_1_3007 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_390) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_390 (ec41470_3400_1_188 p) (ec41470_3400_1_1237 p r) (ec41470_3400_1_2990 p r)

private theorem ec41470_3400_1_3008 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_580 p)) ec41470_3400_1_1246 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_544 p) (ec41470_3400_1_580 p))) (Nat.add ec41470_3400_1_1196 ec41470_3400_1_1246) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2192 p r (ec41470_3400_1_544 p) (ec41470_3400_1_580 p) ec41470_3400_1_1196 ec41470_3400_1_1246 (ec41470_3400_1_2989 p r)

private theorem ec41470_3400_1_3023 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) ec41470_3400_1_503 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_300) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_300 ec41470_3400_1_503 (ec41470_3400_1_1039 p r) (ec41470_3400_1_3005 p r)

private theorem ec41470_3400_1_3024 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_300 (ec41470_3400_1_1039 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_300 ec41470_3400_1_503 (ec41470_3400_1_1039 p r) (ec41470_3400_1_3005 p r)

private theorem ec41470_3400_1_3035 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_268 (ec41470_3400_1_810 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_268 (ec41470_3400_1_547 p) (ec41470_3400_1_810 p r) (ec41470_3400_1_3024 p r)

private theorem ec41470_3400_1_3037 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_547 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_268) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_268 (ec41470_3400_1_547 p) (ec41470_3400_1_810 p r) (ec41470_3400_1_3024 p r)

private theorem ec41470_3400_1_3042 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec41470_3400_1_503) (Nat.mul (nat_lit 406) ec41470_3400_1_1180) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2189 p r ec41470_3400_1_503 ec41470_3400_1_1180 (nat_lit 406) (ec41470_3400_1_3023 p r)

private theorem ec41470_3400_1_3047 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_498 p) ec41470_3400_1_58) (Nat.add ec41470_3400_1_1475 ec41470_3400_1_1255) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2482 p r (ec41470_3400_1_2897 p r)

private theorem ec41470_3400_1_3058 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) ec41470_3400_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_167) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_167 ec41470_3400_1_61 (ec41470_3400_1_675 p r) (ec41470_3400_1_3035 p r)

private theorem ec41470_3400_1_3059 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_167) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_167 ec41470_3400_1_61 (ec41470_3400_1_675 p r) (ec41470_3400_1_3035 p r)

private theorem ec41470_3400_1_3060 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_167 (ec41470_3400_1_675 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_167 ec41470_3400_1_61 (ec41470_3400_1_675 p r) (ec41470_3400_1_3035 p r)

private theorem ec41470_3400_1_3064 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1_547 p))) (Nat.mul (nat_lit 65536) ec41470_3400_1_1162) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2191 p r (ec41470_3400_1_547 p) ec41470_3400_1_1162 (nat_lit 65536) (ec41470_3400_1_3037 p r)

private theorem ec41470_3400_1_3084 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_108 ec41470_3400_1_489 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_108 (ec41470_3400_1_148 p r) ec41470_3400_1_489 (ec41470_3400_1_3060 p r)

private theorem ec41470_3400_1_3086 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3400_1_61)) (Nat.mul (nat_lit 256) ec41470_3400_1_1156) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2191 p r ec41470_3400_1_61 ec41470_3400_1_1156 (nat_lit 256) (ec41470_3400_1_3059 p r)

private theorem ec41470_3400_1_3089 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_639 p) ec41470_3400_1_1588 → @LT.lt Real Real.instLT (ec41470_3400_1_568 p) (ec41470_3400_1_639 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1173 ec41470_3400_1_1588) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2195 p r (ec41470_3400_1_568 p) (ec41470_3400_1_639 p) ec41470_3400_1_1173 ec41470_3400_1_1588 (ec41470_3400_1_3064 p r)

private theorem ec41470_3400_1_3105 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) ec41470_3400_1_140 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_24) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_24 ec41470_3400_1_140 ec41470_3400_1_267 (ec41470_3400_1_3084 p r)

private theorem ec41470_3400_1_3106 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_24 ec41470_3400_1_267 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_24 ec41470_3400_1_140 ec41470_3400_1_267 (ec41470_3400_1_3084 p r)

private theorem ec41470_3400_1_3111 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) ec41470_3400_1_528 ec41470_3400_1_1191 → @LE.le Real Real.instLE ec41470_3400_1_134 ec41470_3400_1_528 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1165 ec41470_3400_1_1191) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2197 p r ec41470_3400_1_134 ec41470_3400_1_528 ec41470_3400_1_1165 ec41470_3400_1_1191 (ec41470_3400_1_3086 p r)

private theorem ec41470_3400_1_3116 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3400_1_556 p) (ec41470_3400_1_56 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1354 ec41470_3400_1_1373) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2702 p r (ec41470_3400_1_2645 p r)

private theorem ec41470_3400_1_3117 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1354 ec41470_3400_1_1373) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3116 p r (ec41470_3400_1_856 p)

private theorem ec41470_3400_1_3125 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1_60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r (nat_lit 1) ec41470_3400_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 976598022415821463316910285784542982988800)) (ec41470_3400_1_3106 p r)

private theorem ec41470_3400_1_3126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) ec41470_3400_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r (nat_lit 1) ec41470_3400_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 976598022415821463316910285784542982988800)) (ec41470_3400_1_3106 p r)

private theorem ec41470_3400_1_3129 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_3400_1_140) (Nat.mul (nat_lit 1048576) ec41470_3400_1_1103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2204 p r (nat_lit 1048576) (ec41470_3400_1_3105 p r)

private theorem ec41470_3400_1_3138 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 20195573759999)) ec41470_3400_1_1695) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1695 Bool.false (nat_lit 20195573759999) (ec41470_3400_1_3117 p r)

private theorem ec41470_3400_1_3142 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1_60)) ec41470_3400_1_1094 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2194 p r ec41470_3400_1_60 ec41470_3400_1_1094 (ec41470_3400_1_3126 p r)

private theorem ec41470_3400_1_3145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) ec41470_3400_1_338 ec41470_3400_1_1543 → @Eq Real ec41470_3400_1_60 ec41470_3400_1_338 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1093 ec41470_3400_1_1543) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2196 p r ec41470_3400_1_60 ec41470_3400_1_338 ec41470_3400_1_1093 ec41470_3400_1_1543 (ec41470_3400_1_3125 p r)

private theorem ec41470_3400_1_3157 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1785 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1699 ec41470_3400_1_1785) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1699 ec41470_3400_1_1785 Bool.false Bool.true (ec41470_3400_1_3138 p r)

private theorem ec41470_3400_1_3166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) ec41470_3400_1_57 ec41470_3400_1_1488 → @Eq Real ec41470_3400_1_57 ec41470_3400_1_99 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1094 ec41470_3400_1_1488) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2198 p r ec41470_3400_1_99 ec41470_3400_1_57 ec41470_3400_1_1094 ec41470_3400_1_1488 (ec41470_3400_1_3142 p r)

private theorem ec41470_3400_1_3236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3400_1_57 ec41470_3400_1_99 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1094 ec41470_3400_1_1488) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3166 p r (ec41470_3400_1_2369 p r)

private theorem ec41470_3400_1_3237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1094 ec41470_3400_1_1488) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3236 p r ec41470_3400_1_39

private theorem ec41470_3400_1_3247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1638) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1638 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3237 p r)

private theorem ec41470_3400_1_3255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1934 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1646 ec41470_3400_1_1934) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1646 ec41470_3400_1_1934 Bool.false Bool.false (ec41470_3400_1_3247 p r)

private theorem ec41470_3400_1_3256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_814 p) (ec41470_3400_1_575 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1453 ec41470_3400_1_1690) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2516 p r (ec41470_3400_1_3047 p r)

private theorem ec41470_3400_1_3257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1453 ec41470_3400_1_1690) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3256 p r (ec41470_3400_1_1500 p)

private theorem ec41470_3400_1_3264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1907) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1907 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3257 p r)

private theorem ec41470_3400_1_3355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3400_1_73 ec41470_3400_1_138 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1326 ec41470_3400_1_1266) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2764 p r (ec41470_3400_1_2915 p r)

private theorem ec41470_3400_1_3356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1326 ec41470_3400_1_1266) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3355 p r ec41470_3400_1_225

private theorem ec41470_3400_1_3359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1615) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1615 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3356 p r)

private theorem ec41470_3400_1_3363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1739 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1623 ec41470_3400_1_1739) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1623 ec41470_3400_1_1739 Bool.false Bool.false (ec41470_3400_1_3359 p r)

private theorem ec41470_3400_1_3368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3400_1_557 p) (ec41470_3400_1_188 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1340 ec41470_3400_1_1186) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2734 p r (ec41470_3400_1_3007 p r)

private theorem ec41470_3400_1_3369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1340 ec41470_3400_1_1186) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3368 p r (ec41470_3400_1_889 p)

private theorem ec41470_3400_1_3375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 13235371219353599999999)) ec41470_3400_1_1593) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1593 Bool.false (nat_lit 13235371219353599999999) (ec41470_3400_1_3369 p r)

private theorem ec41470_3400_1_3379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_508 p) ec41470_3400_1_200) (Nat.add ec41470_3400_1_1362 ec41470_3400_1_1128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2682 p r (ec41470_3400_1_3129 p r)

private theorem ec41470_3400_1_3383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1969 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1597 ec41470_3400_1_1969) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1597 ec41470_3400_1_1969 Bool.false Bool.true (ec41470_3400_1_3375 p r)

private theorem ec41470_3400_1_3430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_544 p) (ec41470_3400_1_580 p))) (Nat.add ec41470_3400_1_1196 ec41470_3400_1_1246) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3008 p r (ec41470_3400_1_2919 p r)

private theorem ec41470_3400_1_3438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_883 p) ec41470_3400_1_1379 → @Eq Real (ec41470_3400_1_883 p) (ec41470_3400_1_849 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1557 ec41470_3400_1_1379) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2198 p r (ec41470_3400_1_849 p) (ec41470_3400_1_883 p) ec41470_3400_1_1557 ec41470_3400_1_1379 (ec41470_3400_1_3430 p r)

private theorem ec41470_3400_1_3446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_48 p r) ec41470_3400_1_200) (Nat.add ec41470_3400_1_1285 ec41470_3400_1_1128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2867 p r (ec41470_3400_1_3129 p r)

private theorem ec41470_3400_1_3451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3400_1_135 ec41470_3400_1_61) (Nat.add ec41470_3400_1_1270 ec41470_3400_1_1152) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2933 p r (ec41470_3400_1_3058 p r)

private theorem ec41470_3400_1_3489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec41470_3400_1_134 ec41470_3400_1_528 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1165 ec41470_3400_1_1191) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3111 p r (ec41470_3400_1_3042 p r)

private theorem ec41470_3400_1_3490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1165 ec41470_3400_1_1191) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3489 p r ec41470_3400_1_359

private theorem ec41470_3400_1_3494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 87654399)) ec41470_3400_1_1518) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1518 Bool.false (nat_lit 87654399) (ec41470_3400_1_3490 p r)

private theorem ec41470_3400_1_3516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1_115 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_48 p r) ec41470_3400_1_200) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1440 ec41470_3400_1_1553) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2571 p r (ec41470_3400_1_3446 p r)

private theorem ec41470_3400_1_3517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1440 ec41470_3400_1_1553) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3516 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_3400_1_48 p r)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_511 p) (ec41470_3400_1_48 p r) (ec41470_3400_1_400 p) (ec41470_3400_1_68 p r)))

private theorem ec41470_3400_1_3525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 6399)) ec41470_3400_1_1852) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1852 Bool.true (nat_lit 6399) (ec41470_3400_1_3517 p r)

private theorem ec41470_3400_1_3533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2000 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1854 ec41470_3400_1_2000) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1854 ec41470_3400_1_2000 Bool.true Bool.false (ec41470_3400_1_3525 p r)

private theorem ec41470_3400_1_3542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_883 p) (ec41470_3400_1_849 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1557 ec41470_3400_1_1379) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3438 p r (ec41470_3400_1_2635 p r)

private theorem ec41470_3400_1_3543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1557 ec41470_3400_1_1379) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3542 p r (ec41470_3400_1_2102 p)

private theorem ec41470_3400_1_3548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1816) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1816 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3543 p r)

private theorem ec41470_3400_1_3550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1909 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1818 ec41470_3400_1_1909) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1818 ec41470_3400_1_1909 Bool.false Bool.false (ec41470_3400_1_3548 p r)

private theorem ec41470_3400_1_3556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1623 ec41470_3400_1_1739) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3363 p r (ec41470_3400_1_2924 p r)

private theorem ec41470_3400_1_3560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1990 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1947 ec41470_3400_1_1990) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1947 ec41470_3400_1_1990 Bool.false Bool.false (ec41470_3400_1_3556 p r)

private theorem ec41470_3400_1_3581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_3400_1_568 p) (ec41470_3400_1_639 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1173 ec41470_3400_1_1588) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3089 p r (ec41470_3400_1_3379 p r)

private theorem ec41470_3400_1_3582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1173 ec41470_3400_1_1588) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3581 p r (ec41470_3400_1_727 p)

private theorem ec41470_3400_1_3584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 20195573759999)) ec41470_3400_1_1782) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1782 Bool.true (nat_lit 20195573759999) (ec41470_3400_1_3582 p r)

private theorem ec41470_3400_1_3604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3400_1_60 ec41470_3400_1_338 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1093 ec41470_3400_1_1543) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3145 p r (ec41470_3400_1_3451 p r)

private theorem ec41470_3400_1_3605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1093 ec41470_3400_1_1543) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3604 p r ec41470_3400_1_352

private theorem ec41470_3400_1_3607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1734) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1734 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3605 p r)

private theorem ec41470_3400_1_3608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1526 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1740 ec41470_3400_1_1526) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1740 ec41470_3400_1_1526 Bool.false Bool.false (ec41470_3400_1_3607 p r)

private theorem ec41470_3400_1_3632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1818 ec41470_3400_1_1909) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3550 p r (ec41470_3400_1_3264 p r)

private theorem ec41470_3400_1_3640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1699 ec41470_3400_1_1785) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3157 p r (ec41470_3400_1_3584 p r)

private theorem ec41470_3400_1_3657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1740 ec41470_3400_1_1526) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3608 p r (ec41470_3400_1_3494 p r)

private theorem ec41470_3400_1_3663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1597 ec41470_3400_1_1969) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3383 p r (ec41470_3400_1_3640 p r)

private theorem ec41470_3400_1_3664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2051 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_2015 ec41470_3400_1_2051) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_2015 ec41470_3400_1_2051 Bool.true Bool.true (ec41470_3400_1_3663 p r)

private theorem ec41470_3400_1_3671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1854 ec41470_3400_1_2000) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3533 p r (ec41470_3400_1_3632 p r)

private theorem ec41470_3400_1_3675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1646 ec41470_3400_1_1934) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3255 p r (ec41470_3400_1_3657 p r)

private theorem ec41470_3400_1_3705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1947 ec41470_3400_1_1990) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3560 p r (ec41470_3400_1_3675 p r)

private theorem ec41470_3400_1_3706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2119 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_2066 ec41470_3400_1_2119) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_2066 ec41470_3400_1_2119 Bool.false Bool.true (ec41470_3400_1_3705 p r)

private theorem ec41470_3400_1_3711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_2015 ec41470_3400_1_2051) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3664 p r (ec41470_3400_1_3671 p r)

private theorem ec41470_3400_1_3724 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_2066 ec41470_3400_1_2119) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3706 p r (ec41470_3400_1_3711 p r)

private theorem ec41470_3400_1_3725_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2242 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_2225 ec41470_3400_1_2242) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2312 p r (ec41470_3400_1_3724 p r)

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3725_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3725_q842_oai
