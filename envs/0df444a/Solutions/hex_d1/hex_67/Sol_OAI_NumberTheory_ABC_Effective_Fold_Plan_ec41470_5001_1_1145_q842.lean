-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_5001_1_1145_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:47:21.872466+00:00
-- url     : https://prove2.me/submissions/4771968d-4c9c-44db-8309-048ee70cd2a2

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
import Definitions.hex_cd.hex_73.Def_OAIQ842AE016
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_ce.hex_bc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt_q842
import Theorems.hex_e8.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_q842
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
import Theorems.hex_fd.hex_50.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_q842
import Theorems.hex_1f.hex_24.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_q842
import Theorems.hex_b9.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_q842
import Theorems.hex_c9.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_q842
import Theorems.hex_7b.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_q842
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
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_72.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_de.hex_35.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_31.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_mul_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_97.hex_6c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_le_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_77.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842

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

private theorem ec41470_2000_1_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)

private theorem ec41470_2000_1_293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2000_1_121 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)

private theorem ec41470_2000_1_294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_121 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)

private theorem ec41470_2000_1_295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_121 (ec41470_2000_1_290 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)

private theorem ec41470_2000_1_296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_2000_1_292 p r)

private theorem ec41470_2000_1_298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_2000_1_292 p r)

private theorem ec41470_2000_1_301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_2000_1_292 p r)

private theorem ec41470_2000_1_302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_2000_1_292 p r)

private theorem ec41470_2000_1_304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_2000_1_292 p r)

private theorem ec41470_2000_1_306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_19) ec41470_2000_1_154 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_2000_1_19)) (Nat.mul n ec41470_2000_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_304 p r ec41470_2000_1_19 ec41470_2000_1_154

private theorem ec41470_2000_1_311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_120 (ec41470_2000_1_289 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_120 (ec41470_2000_1_31 p r) (ec41470_2000_1_289 p) (ec41470_2000_1_295 p r)

private theorem ec41470_2000_1_312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_115 (ec41470_2000_1_287 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_115 (ec41470_2000_1_47 p) (ec41470_2000_1_287 p) (ec41470_2000_1_311 p r)

private theorem ec41470_2000_1_314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_112 (ec41470_2000_1_285 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_112 (ec41470_2000_1_89 p) (ec41470_2000_1_285 p) (ec41470_2000_1_312 p r)

private theorem ec41470_2000_1_315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_111 (ec41470_2000_1_283 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_111 (ec41470_2000_1_88 p) (ec41470_2000_1_283 p) (ec41470_2000_1_314 p r)

private theorem ec41470_2000_1_318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_108 (ec41470_2000_1_282 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_108 (ec41470_2000_1_90 p) (ec41470_2000_1_282 p) (ec41470_2000_1_315 p r)

private theorem ec41470_2000_1_322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_105 (ec41470_2000_1_281 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_105 (ec41470_2000_1_56 p) (ec41470_2000_1_281 p) (ec41470_2000_1_318 p r)

private theorem ec41470_2000_1_327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_103 (ec41470_2000_1_279 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_103 (ec41470_2000_1_99 p) (ec41470_2000_1_279 p) (ec41470_2000_1_322 p r)

private theorem ec41470_2000_1_334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_101 (ec41470_2000_1_275 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_101 (ec41470_2000_1_114 p) (ec41470_2000_1_275 p) (ec41470_2000_1_327 p r)

private theorem ec41470_2000_1_338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_100 (ec41470_2000_1_273 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_100 (ec41470_2000_1_41 p) (ec41470_2000_1_273 p) (ec41470_2000_1_334 p r)

private theorem ec41470_2000_1_344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_97 (ec41470_2000_1_269 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_97 ec41470_2000_1_106 (ec41470_2000_1_269 p) (ec41470_2000_1_338 p r)

private theorem ec41470_2000_1_352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_95 (ec41470_2000_1_266 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_95 (ec41470_2000_1_18 p) (ec41470_2000_1_266 p) (ec41470_2000_1_344 p r)

private theorem ec41470_2000_1_356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_91 (ec41470_2000_1_263 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_91 (ec41470_2000_1_14 p) (ec41470_2000_1_263 p) (ec41470_2000_1_352 p r)

private theorem ec41470_2000_1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_82 (ec41470_2000_1_261 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_82 ec41470_2000_1_13 (ec41470_2000_1_261 p) (ec41470_2000_1_356 p r)

private theorem ec41470_2000_1_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_121 ec41470_2000_1_82) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_294 p r ec41470_2000_1_82 ec41470_2000_1_13 (ec41470_2000_1_261 p) (ec41470_2000_1_356 p r)

private theorem ec41470_2000_1_365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) ec41470_2000_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2000_1_121 ec41470_2000_1_82) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_293 p r ec41470_2000_1_82 ec41470_2000_1_13 (ec41470_2000_1_261 p) (ec41470_2000_1_356 p r)

private theorem ec41470_2000_1_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_2000_1_13)) (Nat.mul (nat_lit 10) ec41470_2000_1_161) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_304 p r ec41470_2000_1_13 ec41470_2000_1_161 (nat_lit 10) (ec41470_2000_1_364 p r)

private theorem ec41470_2000_1_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) (Nat.mul (nat_lit 256) ec41470_2000_1_160) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_298 p r ec41470_2000_1_13 ec41470_2000_1_160 (nat_lit 256) (ec41470_2000_1_365 p r)

private theorem ec41470_2000_1_371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_76 (ec41470_2000_1_258 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_76 (ec41470_2000_1_75 p) (ec41470_2000_1_258 p) (ec41470_2000_1_363 p r)

private theorem ec41470_2000_1_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) ec41470_2000_1_16 ec41470_2000_1_153 → @Eq Real ec41470_2000_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_2000_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_165 ec41470_2000_1_153) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_302 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_2000_1_13) ec41470_2000_1_16 ec41470_2000_1_165 ec41470_2000_1_153 (ec41470_2000_1_367 p r)

private theorem ec41470_2000_1_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_73 (ec41470_2000_1_255 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_73 ec41470_2000_1_19 (ec41470_2000_1_255 p) (ec41470_2000_1_371 p r)

private theorem ec41470_2000_1_375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_121 ec41470_2000_1_73) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_294 p r ec41470_2000_1_73 ec41470_2000_1_19 (ec41470_2000_1_255 p) (ec41470_2000_1_371 p r)

private theorem ec41470_2000_1_377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_2000_1_19)) (Nat.mul (nat_lit 10) ec41470_2000_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_306 p r (nat_lit 10) (ec41470_2000_1_375 p r)

private theorem ec41470_2000_1_379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_69 (ec41470_2000_1_250 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_69 ec41470_2000_1_16 (ec41470_2000_1_250 p) (ec41470_2000_1_374 p r)

private theorem ec41470_2000_1_380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) ec41470_2000_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2000_1_121 ec41470_2000_1_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_293 p r ec41470_2000_1_69 ec41470_2000_1_16 (ec41470_2000_1_250 p) (ec41470_2000_1_374 p r)

private theorem ec41470_2000_1_381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_121 ec41470_2000_1_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_294 p r ec41470_2000_1_69 ec41470_2000_1_16 (ec41470_2000_1_250 p) (ec41470_2000_1_374 p r)

private theorem ec41470_2000_1_383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_16) ec41470_2000_1_152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16)) (Nat.add ec41470_2000_1_156 ec41470_2000_1_152) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_296 p r ec41470_2000_1_33 ec41470_2000_1_16 ec41470_2000_1_156 ec41470_2000_1_152 (ec41470_2000_1_377 p r)

private theorem ec41470_2000_1_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_67 (ec41470_2000_1_229 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_67 (ec41470_2000_1_78 p) (ec41470_2000_1_229 p) (ec41470_2000_1_379 p r)

private theorem ec41470_2000_1_394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_65 (ec41470_2000_1_208 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_65 (ec41470_2000_1_93 p) (ec41470_2000_1_208 p) (ec41470_2000_1_386 p r)

private theorem ec41470_2000_1_400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) ec41470_2000_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2000_1_121 ec41470_2000_1_59) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_293 p r ec41470_2000_1_59 ec41470_2000_1_12 (ec41470_2000_1_198 p) (ec41470_2000_1_394 p r)

private theorem ec41470_2000_1_401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_59 (ec41470_2000_1_198 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_59 ec41470_2000_1_12 (ec41470_2000_1_198 p) (ec41470_2000_1_394 p r)

private theorem ec41470_2000_1_406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_52 (ec41470_2000_1_173 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_52 (ec41470_2000_1_80 p) (ec41470_2000_1_173 p) (ec41470_2000_1_401 p r)

private theorem ec41470_2000_1_409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_121 ec41470_2000_1_42) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_294 p r ec41470_2000_1_42 ec41470_2000_1_77 (ec41470_2000_1_127 p) (ec41470_2000_1_406 p r)

private theorem ec41470_2000_1_417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_2000_1_77)) (Nat.mul (nat_lit 594) ec41470_2000_1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_304 p r ec41470_2000_1_77 ec41470_2000_1_136 (nat_lit 594) (ec41470_2000_1_409 p r)

private theorem ec41470_2000_1_423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) ec41470_2000_1_163 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_2000_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_140 ec41470_2000_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_301 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_2000_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) ec41470_2000_1_140 ec41470_2000_1_163 (ec41470_2000_1_417 p r)

private theorem ec41470_2000_1_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_2000_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_2000_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_165 ec41470_2000_1_153) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_372 p r (ec41470_2000_1_380 p r)

private theorem ec41470_2000_1_459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_165 ec41470_2000_1_153) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_458 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec41470_2000_1_465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16)) (Nat.add ec41470_2000_1_156 ec41470_2000_1_152) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_383 p r (ec41470_2000_1_381 p r)

private theorem ec41470_2000_1_467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) ec41470_2000_1_12 ec41470_2000_1_147 → @Eq Real ec41470_2000_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_212 ec41470_2000_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_302 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16) ec41470_2000_1_12 ec41470_2000_1_212 ec41470_2000_1_147 (ec41470_2000_1_465 p r)

private theorem ec41470_2000_1_471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_2000_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_140 ec41470_2000_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_423 p r (ec41470_2000_1_368 p r)

private theorem ec41470_2000_1_472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_140 ec41470_2000_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_471 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec41470_2000_1_503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_2000_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_212 ec41470_2000_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_467 p r (ec41470_2000_1_400 p r)

private theorem ec41470_2000_1_504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_212 ec41470_2000_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_503 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec41470_5001_1_33 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2.1

private theorem ec41470_5001_1_38 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec41470_5001_1_60 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec41470_5001_1_64 :
    ∀ (d₃ : Nat), @Eq Real (ec41470_5001_1_41 d₃) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_41 d₃) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec41470_5001_1_41 d₃)

private theorem ec41470_5001_1_72 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec41470_5001_1_49 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec41470_5001_1_49) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec41470_5001_1_49) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt_q842 ec41470_5001_1_49

private theorem ec41470_5001_1_107 :
    ∀ (y : Real), @LE.le Real Real.instLE ec41470_5001_1_75 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec41470_5001_1_75 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_5001_1_75) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec41470_5001_1_75

private theorem ec41470_5001_1_133 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_5001_1_93) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_5001_1_93 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_5001_1_93 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_93 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec41470_5001_1_93

private theorem ec41470_5001_1_134 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_5001_1_93) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_5001_1_93 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_5001_1_93 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec41470_5001_1_93

private theorem ec41470_5001_1_153 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_5001_1_93), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_5001_1_93 s ec41470_5001_1_93 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec41470_5001_1_93

private theorem ec41470_5001_1_154 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_5001_1_93) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_5001_1_93 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_5001_1_93 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec41470_5001_1_93 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_5001_1_93 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec41470_5001_1_93

private theorem ec41470_5001_1_158 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) {ι κ : Type} [inst : Mul (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)] [inst_1 : AddCommMonoid (OAI.NumberTheory.ABC.Effective.Params.Label p → Real)] [inst_2 : Preorder (OAI.NumberTheory.ABC.Effective.Params.Label p → Real)] [inst_3 : Fintype ι] [inst_4 : Fintype κ] {R : @OAI.NumberTheory.ABC.Transport.Routing (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing) (OAI.NumberTheory.ABC.Effective.Params.Label p → Real) inst inst_1 inst_2} {x : ι → @OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing} {y : κ → @OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing} {h : OAI.NumberTheory.ABC.Effective.Params.Label p → Real} {ℓ : Real} {D : Nat}, @OAI.NumberTheory.ABC.Transport.Routing.Shuttle (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing) (OAI.NumberTheory.ABC.Effective.Params.Label p → Real) ι κ inst inst_1 inst_2 inst_3 inst_4 R x y h ℓ D → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.ABC.Transport.Routing.Shuttle.pos (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing) (OAI.NumberTheory.ABC.Effective.Params.Label p → Real)

private theorem ec41470_5001_1_159 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_5001_1_93) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_5001_1_93 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_5001_1_93 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_93 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec41470_5001_1_93

private theorem ec41470_5001_1_168 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_5001_1_112 → @LE.le Real Real.instLE ec41470_5001_1_112 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_5001_1_112

private theorem ec41470_5001_1_169 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_5001_1_109 → @LT.lt Real Real.instLT ec41470_5001_1_109 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_5001_1_109

private theorem ec41470_5001_1_173 :
    ∀ (d₁ d₂ : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_5001_1_36 d₁) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_5001_1_40 d₂) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_36 d₁) (ec41470_5001_1_40 d₂))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_5001_1_36 d₁) → @LT.lt Real Real.instLT (ec41470_5001_1_40 d₂) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_36 d₁) (ec41470_5001_1_40 d₂)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_5001_1_36 d₁) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_5001_1_40 d₂) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_36 d₁) (ec41470_5001_1_40 d₂)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_5001_1_36 d₁) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_5001_1_40 d₂) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_36 d₁) (ec41470_5001_1_40 d₂))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_5001_1_36 d₁) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_5001_1_40 d₂) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_36 d₁) (ec41470_5001_1_40 d₂))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_5001_1_36 d₁) → @LE.le Real Real.instLE (ec41470_5001_1_40 d₂) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_36 d₁) (ec41470_5001_1_40 d₂)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_5001_1_36 d₁) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_5001_1_40 d₂) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_36 d₁) (ec41470_5001_1_40 d₂)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_5001_1_36 d₁) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_5001_1_40 d₂) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_36 d₁) (ec41470_5001_1_40 d₂))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_5001_1_36 d₁) → @LE.le Real Real.instLE (ec41470_5001_1_36 d₁) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_36 d₁) (ec41470_5001_1_40 d₂)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_5001_1_40 d₂) → @LE.le Real Real.instLE (ec41470_5001_1_40 d₂) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_36 d₁) (ec41470_5001_1_40 d₂)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_36 d₁) (ec41470_5001_1_40 d₂)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_36 d₁) (ec41470_5001_1_40 d₂))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_36 d₁)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_40 d₂)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_36 d₁) (ec41470_5001_1_40 d₂)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_36 d₁) (ec41470_5001_1_40 d₂))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_36 d₁)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_40 d₂)))))))))))))) :=
  fun (d₁ d₂ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_5001_1_36 d₁) (ec41470_5001_1_40 d₂)

private theorem ec41470_5001_1_214 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_5001_1_112 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec41470_5001_1_112 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)

private theorem ec41470_5001_1_216 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_5001_1_51)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_5001_1_51)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_5001_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_5001_1_51) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_5001_1_38 p ec41470_5001_1_51 ((by decide +kernel))).2

private theorem ec41470_5001_1_231 :
    ∀ (d₁ d₂ : Nat), @Eq Real (ec41470_5001_1_215 d₁ d₂) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_215 d₁ d₂) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (d₁ d₂ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec41470_5001_1_215 d₁ d₂)

private theorem ec41470_5001_1_244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_5001_1_51)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_5001_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_5001_1_216 p).2.1

private theorem ec41470_5001_1_245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_5001_1_52 p) ec41470_5001_1_53) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec41470_5001_1_52 p) ec41470_5001_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

private theorem ec41470_5001_1_246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_5001_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_5001_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_5001_1_38 p ec41470_5001_1_50 ((by decide +kernel))).2.2.1

private theorem ec41470_5001_1_250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) {κ : Type} [inst : Mul (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)] [inst_1 : AddCommMonoid (OAI.NumberTheory.ABC.Effective.Params.Label p → Real)] [inst_2 : Preorder (OAI.NumberTheory.ABC.Effective.Params.Label p → Real)] [inst_3 : Fintype (ec41470_5001_1_23 p (ec41470_5001_1_31 p r))] [inst_4 : Fintype κ] {R : @OAI.NumberTheory.ABC.Transport.Routing (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing) (OAI.NumberTheory.ABC.Effective.Params.Label p → Real) inst inst_1 inst_2} {x : ec41470_5001_1_23 p (ec41470_5001_1_31 p r) → @OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing} {y : κ → @OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing} {h : OAI.NumberTheory.ABC.Effective.Params.Label p → Real} {ℓ : Real} {D : Nat}, @OAI.NumberTheory.ABC.Transport.Routing.Shuttle (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing) (OAI.NumberTheory.ABC.Effective.Params.Label p → Real) (ec41470_5001_1_23 p (ec41470_5001_1_31 p r)) κ inst inst_1 inst_2 inst_3 inst_4 R x y h ℓ D → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @ec41470_5001_1_158 p (ec41470_5001_1_23 p (ec41470_5001_1_31 p r))

private theorem ec41470_5001_1_263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_5001_1_58 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_5001_1_58 p) ec41470_5001_1_46)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_5001_1_58 p) ec41470_5001_1_46)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_5001_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_58 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_5001_1_58 p) → @LE.le Real Real.instLE (ec41470_5001_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_5001_1_58 p) ec41470_5001_1_46) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_5001_1_58 p) ec41470_5001_1_46 ((by decide +kernel))).2

private theorem ec41470_5001_1_265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_5001_1_52 p) ec41470_5001_1_53)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_5001_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_52 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_5001_1_52 p) ec41470_5001_1_53 ((by decide +kernel))).2.2.1

private theorem ec41470_5001_1_295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (b : Real), (@LE.le Real Real.instLE (ec41470_5001_1_289 p) b → False) → @LT.lt Real Real.instLT b (ec41470_5001_1_289 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec41470_5001_1_289 p)

private theorem ec41470_5001_1_300 :
    ∀ (d₁ d₂ d₃ : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_5001_1_41 d₃) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_5001_1_249 d₁ d₂) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_41 d₃) (ec41470_5001_1_249 d₁ d₂))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_5001_1_41 d₃) → @LT.lt Real Real.instLT (ec41470_5001_1_249 d₁ d₂) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_41 d₃) (ec41470_5001_1_249 d₁ d₂)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_5001_1_41 d₃) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_5001_1_249 d₁ d₂) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_41 d₃) (ec41470_5001_1_249 d₁ d₂)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_5001_1_41 d₃) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_5001_1_249 d₁ d₂) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_41 d₃) (ec41470_5001_1_249 d₁ d₂))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_5001_1_41 d₃) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_5001_1_249 d₁ d₂) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_41 d₃) (ec41470_5001_1_249 d₁ d₂))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_5001_1_41 d₃) → @LE.le Real Real.instLE (ec41470_5001_1_249 d₁ d₂) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_41 d₃) (ec41470_5001_1_249 d₁ d₂)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_5001_1_41 d₃) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_5001_1_249 d₁ d₂) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_41 d₃) (ec41470_5001_1_249 d₁ d₂)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_5001_1_41 d₃) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_5001_1_249 d₁ d₂) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_41 d₃) (ec41470_5001_1_249 d₁ d₂))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_5001_1_41 d₃) → @LE.le Real Real.instLE (ec41470_5001_1_41 d₃) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_41 d₃) (ec41470_5001_1_249 d₁ d₂)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_5001_1_249 d₁ d₂) → @LE.le Real Real.instLE (ec41470_5001_1_249 d₁ d₂) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_41 d₃) (ec41470_5001_1_249 d₁ d₂)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_41 d₃) (ec41470_5001_1_249 d₁ d₂)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_41 d₃) (ec41470_5001_1_249 d₁ d₂))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_41 d₃)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_249 d₁ d₂)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_41 d₃) (ec41470_5001_1_249 d₁ d₂)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_41 d₃) (ec41470_5001_1_249 d₁ d₂))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_41 d₃)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_249 d₁ d₂)))))))))))))) :=
  fun (d₁ d₂ d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_5001_1_41 d₃) (ec41470_5001_1_249 d₁ d₂)

private theorem ec41470_5001_1_313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_5001_1_307 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_5001_1_307 p))) (ec41470_5001_1_307 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_5001_1_307 p)

private theorem ec41470_5001_1_314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_5001_1_306 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_5001_1_306 p))) (ec41470_5001_1_306 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_5001_1_306 p)

private theorem ec41470_5001_1_321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_5001_1_307 p))) (ec41470_5001_1_307 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_5001_1_313 p).2

private theorem ec41470_5001_1_322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_5001_1_306 p))) (ec41470_5001_1_306 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_5001_1_314 p).2

private theorem ec41470_5001_1_323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_5001_1_307 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_5001_1_313 p).1

private theorem ec41470_5001_1_334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec41470_5001_1_289 p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec41470_5001_1_289 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec41470_5001_1_289 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_5001_1_60 (nat_lit 2) (ec41470_5001_1_289 p)

private theorem ec41470_5001_1_348 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339

private theorem ec41470_5001_1_349 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834980558111001000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834980558111001000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834980558111001000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_339 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339

private theorem ec41470_5001_1_351 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834980558111001000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834980558111001000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834980558111001000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339

private theorem ec41470_5001_1_352 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 s ec41470_5001_1_339 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339

private theorem ec41470_5001_1_360 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834980558111001000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834980558111001000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834980558111001000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_339 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339

private theorem ec41470_5001_1_370 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_5001_1_288 ec41470_5001_1_43) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_5001_1_43) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_5001_1_43) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_5001_1_288 ec41470_5001_1_43 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_5001_1_399 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_5001_1_109 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec41470_5001_1_109 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear_q842 ec41470_5001_1_109 ec41470_5001_1_75 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 ec41470_5001_1_49))

private theorem ec41470_5001_1_422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_307 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_5001_1_307 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_5001_1_307 p)).2.1 (ec41470_5001_1_245 p)

private theorem ec41470_5001_1_427 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_5001_1_94 ec41470_5001_1_385 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_5001_1_94 ec41470_5001_1_385 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec41470_5001_1_94 ec41470_5001_1_385

private theorem ec41470_5001_1_430 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_5001_1_94 ec41470_5001_1_385 ec41470_5001_1_94 ec41470_5001_1_385 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec41470_5001_1_94 ec41470_5001_1_385

private theorem ec41470_5001_1_432 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_5001_1_94 ec41470_5001_1_385 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_5001_1_94 ec41470_5001_1_385) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_94 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec41470_5001_1_94 ec41470_5001_1_385

private theorem ec41470_5001_1_433 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_5001_1_94 ec41470_5001_1_385 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_5001_1_94 ec41470_5001_1_385) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_94 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec41470_5001_1_94 ec41470_5001_1_385

private theorem ec41470_5001_1_441 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_5001_1_429 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_5001_1_429 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_5001_1_429

private theorem ec41470_5001_1_444 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_429 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_429 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_5001_1_429

private theorem ec41470_5001_1_445 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_429 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_429 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_5001_1_429

private theorem ec41470_5001_1_446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4404) ec41470_5001_1_44 (ec41470_5001_1_403 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4404) ec41470_5001_1_44 (ec41470_5001_1_403 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_44 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 4404) ec41470_5001_1_44 (ec41470_5001_1_403 p)

private theorem ec41470_5001_1_447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4404) ec41470_5001_1_44 (ec41470_5001_1_403 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4404) ec41470_5001_1_44 (ec41470_5001_1_403 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_44 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 4404) ec41470_5001_1_44 (ec41470_5001_1_403 p)

private theorem ec41470_5001_1_448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4404) ec41470_5001_1_44 (ec41470_5001_1_403 p) ec41470_5001_1_44 (ec41470_5001_1_403 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 4404) ec41470_5001_1_44 (ec41470_5001_1_403 p)

private theorem ec41470_5001_1_457 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_5001_1_63 ec41470_5001_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec41470_5001_1_63 ec41470_5001_1_411) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_63 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec41470_5001_1_63 ec41470_5001_1_411

private theorem ec41470_5001_1_459 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_5001_1_63 ec41470_5001_1_411 ec41470_5001_1_63 ec41470_5001_1_411 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec41470_5001_1_63 ec41470_5001_1_411

private theorem ec41470_5001_1_461 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_5001_1_63 ec41470_5001_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec41470_5001_1_63 ec41470_5001_1_411) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_63 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec41470_5001_1_63 ec41470_5001_1_411

private theorem ec41470_5001_1_465 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_456 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_456 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_5001_1_456

private theorem ec41470_5001_1_466 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_456 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_456 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_5001_1_456

private theorem ec41470_5001_1_498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_318 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_5001_1_318 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_5001_1_33 p) (ec41470_5001_1_323 p)

private theorem ec41470_5001_1_499 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_5001_1_156 ec41470_5001_1_460 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_5001_1_156 ec41470_5001_1_460 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec41470_5001_1_156 ec41470_5001_1_460

private theorem ec41470_5001_1_500 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_5001_1_156 ec41470_5001_1_460 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_5001_1_156 ec41470_5001_1_460) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_156 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec41470_5001_1_156 ec41470_5001_1_460

private theorem ec41470_5001_1_501 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_5001_1_156 ec41470_5001_1_460 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_5001_1_156 ec41470_5001_1_460) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_156 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec41470_5001_1_156 ec41470_5001_1_460

private theorem ec41470_5001_1_505 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_5001_1_156 ec41470_5001_1_460 ec41470_5001_1_156 ec41470_5001_1_460 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec41470_5001_1_156 ec41470_5001_1_460

private theorem ec41470_5001_1_509 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_502 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_5001_1_502 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_5001_1_502

private theorem ec41470_5001_1_510 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_5001_1_502 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_5001_1_502 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_5001_1_502 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_5001_1_502

private theorem ec41470_5001_1_511 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_5001_1_502 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_5001_1_502 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_5001_1_502

private theorem ec41470_5001_1_512 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_5001_1_502

private theorem ec41470_5001_1_513 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_502 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_5001_1_502

private theorem ec41470_5001_1_514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_320 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_5001_1_52 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_5001_1_320 p) (ec41470_5001_1_52 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1 (ec41470_5001_1_314 p).1

private theorem ec41470_5001_1_515 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_5001_1_97 ec41470_5001_1_478 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec41470_5001_1_97 ec41470_5001_1_478) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_97 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec41470_5001_1_97 ec41470_5001_1_478

private theorem ec41470_5001_1_516 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_5001_1_104 ec41470_5001_1_480 ec41470_5001_1_104 ec41470_5001_1_480 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec41470_5001_1_104 ec41470_5001_1_480

private theorem ec41470_5001_1_518 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_5001_1_97 ec41470_5001_1_478 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_5001_1_97 ec41470_5001_1_478 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec41470_5001_1_97 ec41470_5001_1_478

private theorem ec41470_5001_1_519 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_5001_1_97 ec41470_5001_1_478 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec41470_5001_1_97 ec41470_5001_1_478) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_97 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec41470_5001_1_97 ec41470_5001_1_478

private theorem ec41470_5001_1_520 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_5001_1_104 ec41470_5001_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_5001_1_104 ec41470_5001_1_480 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec41470_5001_1_104 ec41470_5001_1_480

private theorem ec41470_5001_1_521 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_5001_1_104 ec41470_5001_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec41470_5001_1_104 ec41470_5001_1_480) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_104 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec41470_5001_1_104 ec41470_5001_1_480

private theorem ec41470_5001_1_523 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_5001_1_104 ec41470_5001_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec41470_5001_1_104 ec41470_5001_1_480) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_104 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec41470_5001_1_104 ec41470_5001_1_480

private theorem ec41470_5001_1_526 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_5001_1_97 ec41470_5001_1_478 ec41470_5001_1_97 ec41470_5001_1_478 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec41470_5001_1_97 ec41470_5001_1_478

private theorem ec41470_5001_1_527 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_517 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_517 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_5001_1_517

private theorem ec41470_5001_1_528 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_525 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_525 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_5001_1_525

private theorem ec41470_5001_1_529 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_517 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_517 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_5001_1_517

private theorem ec41470_5001_1_530 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_5001_1_517 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_5001_1_517 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_5001_1_517

private theorem ec41470_5001_1_531 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_525 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_525 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_5001_1_525

private theorem ec41470_5001_1_532 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_5001_1_61 ec41470_5001_1_493 ec41470_5001_1_61 ec41470_5001_1_493 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_5001_1_61 ec41470_5001_1_493

private theorem ec41470_5001_1_533 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_5001_1_61 ec41470_5001_1_493 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_5001_1_61 ec41470_5001_1_493) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_61 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_5001_1_61 ec41470_5001_1_493

private theorem ec41470_5001_1_534 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_5001_1_61 ec41470_5001_1_493 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_5001_1_61 ec41470_5001_1_493) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_61 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_5001_1_61 ec41470_5001_1_493

private theorem ec41470_5001_1_543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_5001_1_103 (ec41470_5001_1_497 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_5001_1_103 (ec41470_5001_1_497 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec41470_5001_1_103 (ec41470_5001_1_497 p)

private theorem ec41470_5001_1_545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_5001_1_103 (ec41470_5001_1_497 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec41470_5001_1_103 (ec41470_5001_1_497 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_103 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec41470_5001_1_103 (ec41470_5001_1_497 p)

private theorem ec41470_5001_1_546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_5001_1_103 (ec41470_5001_1_497 p) ec41470_5001_1_103 (ec41470_5001_1_497 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec41470_5001_1_103 (ec41470_5001_1_497 p)

private theorem ec41470_5001_1_547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_5001_1_103 (ec41470_5001_1_497 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec41470_5001_1_103 (ec41470_5001_1_497 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_103 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec41470_5001_1_103 (ec41470_5001_1_497 p)

private theorem ec41470_5001_1_549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_548 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_548 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_5001_1_548 p)

private theorem ec41470_5001_1_550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_548 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_548 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_5001_1_548 p)

private theorem ec41470_5001_1_551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_548 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_548 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_5001_1_548 p)

private theorem ec41470_5001_1_559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_5001_1_51) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_5001_1_216 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_5001_1_318 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_5001_1_323 p) (ec41470_5001_1_33 p))

private theorem ec41470_5001_1_576 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_5001_1_75) ec41470_5001_1_189 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_5001_1_75)) (Nat.mul n ec41470_5001_1_189) :=
  ec41470_5001_1_512 ec41470_5001_1_75 ec41470_5001_1_189

private theorem ec41470_5001_1_582 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_5001_1_93 ec41470_5001_1_555 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_5001_1_93 ec41470_5001_1_555) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_93 d) :=
  ec41470_5001_1_159 ec41470_5001_1_555

private theorem ec41470_5001_1_583 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_5001_1_93 ec41470_5001_1_555 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_5001_1_93 ec41470_5001_1_555) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_93 d) :=
  ec41470_5001_1_133 ec41470_5001_1_555

private theorem ec41470_5001_1_584 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_5001_1_93 ec41470_5001_1_555 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_5001_1_93 ec41470_5001_1_555 d t :=
  ec41470_5001_1_134 ec41470_5001_1_555

private theorem ec41470_5001_1_585 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_5001_1_93 ec41470_5001_1_555 ec41470_5001_1_93 ec41470_5001_1_555 :=
  ec41470_5001_1_153 ec41470_5001_1_555

private theorem ec41470_5001_1_588 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_586 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_586 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_5001_1_586

private theorem ec41470_5001_1_589 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_586 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_5001_1_586 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_5001_1_586

private theorem ec41470_5001_1_591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_5001_1_93 (ec41470_5001_1_562 p) ec41470_5001_1_93 (ec41470_5001_1_562 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_5001_1_153 (ec41470_5001_1_562 p)

private theorem ec41470_5001_1_592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_5001_1_93 (ec41470_5001_1_562 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_5001_1_93 (ec41470_5001_1_562 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_93 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_5001_1_133 (ec41470_5001_1_562 p)

private theorem ec41470_5001_1_594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_5001_1_93 (ec41470_5001_1_562 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_5001_1_93 (ec41470_5001_1_562 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_93 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_5001_1_159 (ec41470_5001_1_562 p)

private theorem ec41470_5001_1_595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_5001_1_93 (ec41470_5001_1_562 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_5001_1_93 (ec41470_5001_1_562 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_5001_1_134 (ec41470_5001_1_562 p)

private theorem ec41470_5001_1_597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_593 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_593 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_5001_1_593 p)

private theorem ec41470_5001_1_598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_593 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_593 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_5001_1_593 p)

private theorem ec41470_5001_1_626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_5001_1_137 (ec41470_5001_1_610 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec41470_5001_1_137 (ec41470_5001_1_610 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_137 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17763960) ec41470_5001_1_137 (ec41470_5001_1_610 p)

private theorem ec41470_5001_1_627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_5001_1_137 (ec41470_5001_1_610 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_5001_1_137 (ec41470_5001_1_610 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17763960) ec41470_5001_1_137 (ec41470_5001_1_610 p)

private theorem ec41470_5001_1_628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_5001_1_137 (ec41470_5001_1_610 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec41470_5001_1_137 (ec41470_5001_1_610 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_137 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17763960) ec41470_5001_1_137 (ec41470_5001_1_610 p)

private theorem ec41470_5001_1_629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_5001_1_137 (ec41470_5001_1_610 p) ec41470_5001_1_137 (ec41470_5001_1_610 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17763960) ec41470_5001_1_137 (ec41470_5001_1_610 p)

private theorem ec41470_5001_1_630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_5001_1_624 p)

private theorem ec41470_5001_1_631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_624 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_624 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_5001_1_624 p)

private theorem ec41470_5001_1_632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_624 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_624 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_5001_1_624 p)

private theorem ec41470_5001_1_633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_624 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_5001_1_624 p)

private theorem ec41470_5001_1_634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_624 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_624 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_624 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_5001_1_624 p)

private theorem ec41470_5001_1_645 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_5001_1_94 ec41470_5001_1_385 ec41470_5001_1_57 ec41470_5001_1_293 :=
  ec41470_5001_1_427 ec41470_5001_1_57 ec41470_5001_1_35 ec41470_5001_1_293 ec41470_5001_1_430

private theorem ec41470_5001_1_651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4404) ec41470_5001_1_44 (ec41470_5001_1_403 p) ec41470_5001_1_7 (ec41470_5001_1_344 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 4404) ec41470_5001_1_44 (ec41470_5001_1_403 p) ec41470_5001_1_7 (ec41470_5001_1_42 p) (ec41470_5001_1_344 p) (ec41470_5001_1_448 p)

private theorem ec41470_5001_1_663 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_5001_1_63 ec41470_5001_1_411 ec41470_5001_1_32 ec41470_5001_1_187 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec41470_5001_1_63 ec41470_5001_1_411 ec41470_5001_1_32 ec41470_5001_1_301 ec41470_5001_1_187 ec41470_5001_1_459

private theorem ec41470_5001_1_675 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_5001_1_156 ec41470_5001_1_460 ec41470_5001_1_101 ec41470_5001_1_386 :=
  ec41470_5001_1_499 ec41470_5001_1_101 ec41470_5001_1_37 ec41470_5001_1_386 ec41470_5001_1_505

private theorem ec41470_5001_1_678 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_5001_1_104 ec41470_5001_1_480 ec41470_5001_1_59 ec41470_5001_1_412 :=
  ec41470_5001_1_520 ec41470_5001_1_59 ec41470_5001_1_34 ec41470_5001_1_412 ec41470_5001_1_516

private theorem ec41470_5001_1_679 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_5001_1_97 ec41470_5001_1_478 ec41470_5001_1_48 ec41470_5001_1_416 :=
  ec41470_5001_1_518 ec41470_5001_1_48 ec41470_5001_1_35 ec41470_5001_1_416 ec41470_5001_1_526

private theorem ec41470_5001_1_683 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_5001_1_94 ec41470_5001_1_385 ec41470_5001_1_25 ec41470_5001_1_199 :=
  ec41470_5001_1_427 ec41470_5001_1_25 ec41470_5001_1_37 ec41470_5001_1_199 ec41470_5001_1_645

private theorem ec41470_5001_1_684 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_5001_1_61 ec41470_5001_1_493 ec41470_5001_1_4 ec41470_5001_1_207 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_5001_1_61 ec41470_5001_1_493 ec41470_5001_1_4 ec41470_5001_1_407 ec41470_5001_1_207 ec41470_5001_1_532

private theorem ec41470_5001_1_687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_5001_1_41 d₃) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat) (p₃ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃) ↦ ec41470_5001_1_169 (ec41470_5001_1_41 d₃) ec41470_5001_1_399 (ec41470_5001_1_72 d₃ (@ec41470_5001_1_250 p r (ec41470_5001_1_23 p (ec41470_5001_1_14 p r)) (ec41470_5001_1_267 p) (ec41470_5001_1_135 p) (ec41470_5001_1_148 p) (ec41470_5001_1_82 p r) (@ec41470_5001_1_6 p (ec41470_5001_1_14 p r)) (ec41470_5001_1_88 p r P b) (ec41470_5001_1_239 p r) (fun (g : ec41470_5001_1_23 p (ec41470_5001_1_14 p r)) ↦ @ec41470_5001_1_24 p (ec41470_5001_1_14 p r) g) (ec41470_5001_1_47 p r (ec41470_5001_1_14 p r)) (ec41470_5001_1_65 p r) d₃ p₃)).1

private theorem ec41470_5001_1_688 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_5001_1_36 d₁) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) ↦ ec41470_5001_1_169 (ec41470_5001_1_36 d₁) ec41470_5001_1_399 (ec41470_5001_1_72 d₁ (@ec41470_5001_1_158 p (ec41470_5001_1_23 p (ec41470_5001_1_3 p r)) (ec41470_5001_1_23 p (ec41470_5001_1_31 p r)) (ec41470_5001_1_267 p) (ec41470_5001_1_135 p) (ec41470_5001_1_148 p) (@ec41470_5001_1_6 p (ec41470_5001_1_3 p r)) (ec41470_5001_1_82 p r) (ec41470_5001_1_88 p r P b) (fun (g : ec41470_5001_1_23 p (ec41470_5001_1_3 p r)) ↦ @ec41470_5001_1_24 p (ec41470_5001_1_3 p r) g) (ec41470_5001_1_239 p r) (OAI.NumberTheory.ABC.Effective.Fold.Plan.cost p (ec41470_5001_1_3 p r) (ec41470_5001_1_31 p r)) (OAI.NumberTheory.ABC.Effective.Fold.Plan.leak p (ec41470_5001_1_3 p r)) d₁ p₁)).1

private theorem ec41470_5001_1_689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₂ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂ → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_5001_1_40 d₂) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₂ : Nat) (p₂ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂) ↦ ec41470_5001_1_169 (ec41470_5001_1_40 d₂) ec41470_5001_1_399 (ec41470_5001_1_72 d₂ (@ec41470_5001_1_250 p r (ec41470_5001_1_23 p (ec41470_5001_1_2 p r)) (ec41470_5001_1_267 p) (ec41470_5001_1_135 p) (ec41470_5001_1_148 p) (ec41470_5001_1_82 p r) (@ec41470_5001_1_6 p (ec41470_5001_1_2 p r)) (ec41470_5001_1_88 p r P b) (ec41470_5001_1_239 p r) (fun (g : ec41470_5001_1_23 p (ec41470_5001_1_2 p r)) ↦ @ec41470_5001_1_24 p (ec41470_5001_1_2 p r) g) (ec41470_5001_1_47 p r (ec41470_5001_1_2 p r)) (ec41470_5001_1_65 p r) d₂ p₂)).1

private theorem ec41470_5001_1_692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_5001_1_103 (ec41470_5001_1_497 p) ec41470_5001_1_55 (ec41470_5001_1_428 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_5001_1_543 p ec41470_5001_1_55 (ec41470_5001_1_92 p) (ec41470_5001_1_428 p) (ec41470_5001_1_546 p)

private theorem ec41470_5001_1_706 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_5001_1_93 ec41470_5001_1_555 ec41470_5001_1_45 ec41470_5001_1_297 :=
  ec41470_5001_1_584 ec41470_5001_1_45 ec41470_5001_1_420 ec41470_5001_1_297 ec41470_5001_1_585

private theorem ec41470_5001_1_708 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_5001_1_93 (ec41470_5001_1_562 p) ec41470_5001_1_45 (ec41470_5001_1_316 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_5001_1_595 p ec41470_5001_1_45 ec41470_5001_1_420 (ec41470_5001_1_316 p) (ec41470_5001_1_591 p)

private theorem ec41470_5001_1_712 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_5001_1_156 ec41470_5001_1_460 ec41470_5001_1_66 ec41470_5001_1_294 :=
  ec41470_5001_1_499 ec41470_5001_1_66 ec41470_5001_1_34 ec41470_5001_1_294 ec41470_5001_1_675

private theorem ec41470_5001_1_717 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_5001_1_97 ec41470_5001_1_478 ec41470_5001_1_21 ec41470_5001_1_206 :=
  ec41470_5001_1_518 ec41470_5001_1_21 ec41470_5001_1_301 ec41470_5001_1_206 ec41470_5001_1_679

private theorem ec41470_5001_1_718 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_5001_1_104 ec41470_5001_1_480 ec41470_5001_1_1 ec41470_5001_1_181 :=
  ec41470_5001_1_520 ec41470_5001_1_1 ec41470_5001_1_301 ec41470_5001_1_181 ec41470_5001_1_678

private theorem ec41470_5001_1_726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_5001_1_137 (ec41470_5001_1_610 p) ec41470_5001_1_95 (ec41470_5001_1_508 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_5001_1_627 p ec41470_5001_1_95 ec41470_5001_1_301 (ec41470_5001_1_508 p) (ec41470_5001_1_629 p)

private theorem ec41470_5001_1_728 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_5001_1_103 (ec41470_5001_1_497 p) ec41470_5001_1_12 ec41470_5001_1_177 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_5001_1_543 p ec41470_5001_1_12 (ec41470_5001_1_324 p) ec41470_5001_1_177 (ec41470_5001_1_692 p)

private theorem ec41470_5001_1_733 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_5001_1_93 ec41470_5001_1_555 ec41470_5001_1_16 ec41470_5001_1_183 :=
  ec41470_5001_1_584 ec41470_5001_1_16 ec41470_5001_1_39 ec41470_5001_1_183 ec41470_5001_1_706

private theorem ec41470_5001_1_734 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_5001_1_156 ec41470_5001_1_460 ec41470_5001_1_11 ec41470_5001_1_178 :=
  ec41470_5001_1_499 ec41470_5001_1_11 ec41470_5001_1_39 ec41470_5001_1_178 ec41470_5001_1_712

private theorem ec41470_5001_1_739 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_5001_1_93 (ec41470_5001_1_562 p) ec41470_5001_1_16 ec41470_5001_1_183 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_5001_1_595 p ec41470_5001_1_16 (ec41470_5001_1_92 p) ec41470_5001_1_183 (ec41470_5001_1_708 p)

private theorem ec41470_5001_1_743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → ∀ (d₂ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂ → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_5001_1_36 d₁) (ec41470_5001_1_40 d₂)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) (d₂ : Nat) (p₂ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂) ↦ (ec41470_5001_1_173 d₁ d₂).1 (ec41470_5001_1_688 p r P b d₁ p₁) (ec41470_5001_1_689 p r P b d₂ p₂)

private theorem ec41470_5001_1_748 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_5001_1_156 ec41470_5001_1_460) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_5001_1_75) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_156 (nat_lit 1)) :=
  ec41470_5001_1_501 (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec41470_5001_1_734

private theorem ec41470_5001_1_754 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834980558111001000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_750 p d₂) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834980558111001000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834980558111001000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_750 p d₂) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_351 (ec41470_5001_1_750 p d₂)

private theorem ec41470_5001_1_755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834980558111001000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_750 p d₂) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834980558111001000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834980558111001000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_750 p d₂)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_339 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_349 (ec41470_5001_1_750 p d₂)

private theorem ec41470_5001_1_758 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834980558111001000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834980558111001000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834980558111001000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_351 (ec41470_5001_1_751 p d₃)

private theorem ec41470_5001_1_759 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834980558111001000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834980558111001000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834980558111001000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_339 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_349 (ec41470_5001_1_751 p d₃)

private theorem ec41470_5001_1_761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_750 p d₂) ec41470_5001_1_339 (ec41470_5001_1_750 p d₂) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_352 (ec41470_5001_1_750 p d₂)

private theorem ec41470_5001_1_762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834980558111001000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834980558111001000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834980558111001000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_339 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_360 (ec41470_5001_1_749 p d₁)

private theorem ec41470_5001_1_763 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834980558111001000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834980558111001000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834980558111001000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_339 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_360 (ec41470_5001_1_751 p d₃)

private theorem ec41470_5001_1_764 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834980558111001000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834980558111001000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834980558111001000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_339 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_349 (ec41470_5001_1_749 p d₁)

private theorem ec41470_5001_1_765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834980558111001000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834980558111001000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834980558111001000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_351 (ec41470_5001_1_749 p d₁)

private theorem ec41470_5001_1_767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_352 (ec41470_5001_1_749 p d₁)

private theorem ec41470_5001_1_768 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834980558111001000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_750 p d₂) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834980558111001000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834980558111001000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_750 p d₂)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_339 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_360 (ec41470_5001_1_750 p d₂)

private theorem ec41470_5001_1_769 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_352 (ec41470_5001_1_751 p d₃)

private theorem ec41470_5001_1_770 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_766 p d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_766 p d₃) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_5001_1_766 p d₃)

private theorem ec41470_5001_1_771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_766 p d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_766 p d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_5001_1_766 p d₃)

private theorem ec41470_5001_1_772 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_757 p d₂) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_757 p d₂) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_5001_1_757 p d₂)

private theorem ec41470_5001_1_773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_760 p d₁) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_760 p d₁) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_5001_1_760 p d₁)

private theorem ec41470_5001_1_774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_757 p d₂) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_757 p d₂) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_757 p d₂) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_5001_1_757 p d₂)

private theorem ec41470_5001_1_775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_757 p d₂) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_757 p d₂) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_5001_1_757 p d₂)

private theorem ec41470_5001_1_776 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_760 p d₁) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_760 p d₁) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_5001_1_760 p d₁)

private theorem ec41470_5001_1_777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_5001_1_760 p d₁)

private theorem ec41470_5001_1_778 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_766 p d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_766 p d₃) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_5001_1_766 p d₃)

private theorem ec41470_5001_1_779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_760 p d₁) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_760 p d₁) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_5001_1_760 p d₁)

private theorem ec41470_5001_1_780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_5001_1_760 p d₁)

private theorem ec41470_5001_1_781 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_760 p d₁) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_760 p d₁) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_760 p d₁) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_5001_1_760 p d₁)

private theorem ec41470_5001_1_782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_757 p d₂) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_757 p d₂) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_5001_1_757 p d₂)

private theorem ec41470_5001_1_783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_766 p d₃) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_766 p d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_5001_1_766 p d₃)

private theorem ec41470_5001_1_784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_5001_1_766 p d₃)

private theorem ec41470_5001_1_785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_5001_1_757 p d₂)

private theorem ec41470_5001_1_786 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_5001_1_757 p d₂)

private theorem ec41470_5001_1_787 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_760 p d₁) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_760 p d₁) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_5001_1_760 p d₁)

private theorem ec41470_5001_1_788 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_760 p d₁) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_760 p d₁) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_5001_1_760 p d₁)

private theorem ec41470_5001_1_789 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_757 p d₂) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_757 p d₂) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_5001_1_757 p d₂)

private theorem ec41470_5001_1_790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_766 p d₃) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_766 p d₃) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_766 p d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_5001_1_766 p d₃)

private theorem ec41470_5001_1_791 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_766 p d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_766 p d₃) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_5001_1_766 p d₃)

private theorem ec41470_5001_1_792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_757 p d₂) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_757 p d₂) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_5001_1_757 p d₂)

private theorem ec41470_5001_1_793 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_5001_1_766 p d₃)

private theorem ec41470_5001_1_797 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_5001_1_137 (ec41470_5001_1_610 p) ec41470_5001_1_56 ec41470_5001_1_327 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_5001_1_627 p ec41470_5001_1_56 (ec41470_5001_1_324 p) ec41470_5001_1_327 (ec41470_5001_1_726 p)

private theorem ec41470_5001_1_799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_766 p d₃) ec41470_5001_1_75 ec41470_5001_1_359 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_766 p d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_5001_1_75) (Nat.mul n ec41470_5001_1_359) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_783 p d₃ ec41470_5001_1_75 ec41470_5001_1_359

private theorem ec41470_5001_1_800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_760 p d₁) ec41470_5001_1_75 ec41470_5001_1_359 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_760 p d₁) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_5001_1_75) (Nat.mul n ec41470_5001_1_359) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_787 p d₁ ec41470_5001_1_75 ec41470_5001_1_359

private theorem ec41470_5001_1_801 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_757 p d₂) ec41470_5001_1_75 ec41470_5001_1_359 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_757 p d₂) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_5001_1_75) (Nat.mul n ec41470_5001_1_359) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_775 p d₂ ec41470_5001_1_75 ec41470_5001_1_359

private theorem ec41470_5001_1_804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_5001_1_137 (ec41470_5001_1_610 p) ec41470_5001_1_30 ec41470_5001_1_204 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_5001_1_627 p ec41470_5001_1_30 ec41470_5001_1_112 ec41470_5001_1_204 (ec41470_5001_1_797 p)

private theorem ec41470_5001_1_811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec41470_5001_1_137 (ec41470_5001_1_610 p)) ec41470_5001_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_137 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_5001_1_626 p (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec41470_5001_1_804 p)

private theorem ec41470_5001_1_814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688205108605523539263612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688205108605523539263612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688205108605523539263612) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)

private theorem ec41470_5001_1_815 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688205108605523539263612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688205108605523539263612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688205108605523539263612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_413 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)

private theorem ec41470_5001_1_816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)

private theorem ec41470_5001_1_817 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802951800684688205108605523539263612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802951800684688205108605523539263612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802951800684688205108605523539263612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_413 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)

private theorem ec41470_5001_1_819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_5001_1_818 p d₁ d₂ d₃)

private theorem ec41470_5001_1_820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_5001_1_818 p d₁ d₂ d₃)

private theorem ec41470_5001_1_821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_5001_1_818 p d₁ d₂ d₃)

private theorem ec41470_5001_1_822 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_5001_1_818 p d₁ d₂ d₃)

private theorem ec41470_5001_1_823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_5001_1_818 p d₁ d₂ d₃)

private theorem ec41470_5001_1_824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_5001_1_818 p d₁ d₂ d₃)

private theorem ec41470_5001_1_825 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_5001_1_818 p d₁ d₂ d₃)

private theorem ec41470_5001_1_826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_5001_1_818 p d₁ d₂ d₃)

private theorem ec41470_5001_1_829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃)) (ec41470_5001_1_42 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_339 ec41470_5001_1_317) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_759 p d₃ ec41470_5001_1_317 (ec41470_5001_1_42 p) (ec41470_5001_1_742 p d₃) (ec41470_5001_1_769 p d₃)

private theorem ec41470_5001_1_830 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_750 p d₂)) (ec41470_5001_1_42 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_339 ec41470_5001_1_317) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_755 p d₂ ec41470_5001_1_317 (ec41470_5001_1_42 p) (ec41470_5001_1_740 p d₂) (ec41470_5001_1_761 p d₂)

private theorem ec41470_5001_1_831 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃) ec41470_5001_1_317 (ec41470_5001_1_742 p d₃) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_758 p d₃ ec41470_5001_1_317 (ec41470_5001_1_42 p) (ec41470_5001_1_742 p d₃) (ec41470_5001_1_769 p d₃)

private theorem ec41470_5001_1_832 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁) ec41470_5001_1_317 (ec41470_5001_1_741 p d₁) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_765 p d₁ ec41470_5001_1_317 (ec41470_5001_1_42 p) (ec41470_5001_1_741 p d₁) (ec41470_5001_1_767 p d₁)

private theorem ec41470_5001_1_833 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁)) (ec41470_5001_1_42 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_339 ec41470_5001_1_317) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_764 p d₁ ec41470_5001_1_317 (ec41470_5001_1_42 p) (ec41470_5001_1_741 p d₁) (ec41470_5001_1_767 p d₁)

private theorem ec41470_5001_1_834 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_750 p d₂) ec41470_5001_1_317 (ec41470_5001_1_740 p d₂) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_754 p d₂ ec41470_5001_1_317 (ec41470_5001_1_42 p) (ec41470_5001_1_740 p d₂) (ec41470_5001_1_761 p d₂)

private theorem ec41470_5001_1_836 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_5001_1_299 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 4404) ec41470_5001_1_44 (ec41470_5001_1_403 p) (Nat.add ec41470_5001_1_247 ec41470_5001_1_283) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_5001_1_299 p) (nat_lit 0) (ec41470_5001_1_77 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_5001_1_451 p)) (ec41470_5001_1_447 p (nat_lit 1) (ec41470_5001_1_299 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4404)) (ec41470_5001_1_651 p)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_5001_1_451 p) ec41470_5001_1_247 ec41470_5001_1_283 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_5001_1_451 p) ec41470_5001_1_202 Bool.false (nat_lit 1099) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_5001_1_451 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_5001_1_42 p) (nat_lit 0) ec41470_5001_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_5001_1_451 p)) (ec41470_5001_1_446 p ec41470_5001_1_7 (ec41470_5001_1_42 p) (ec41470_5001_1_344 p) (ec41470_5001_1_448 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_5001_1_329 p) (ec41470_5001_1_42 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_5001_1_307 p) (ec41470_5001_1_329 p) (ec41470_5001_1_245 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_5001_1_329 p) (ec41470_5001_1_307 p) (ec41470_5001_1_321 p))) (ec41470_5001_1_498 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_5001_1_451 p) (ec41470_5001_1_78 p) (ec41470_5001_1_299 p) ec41470_5001_1_197 ec41470_5001_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_5001_1_451 p) (ec41470_5001_1_42 p) ec41470_5001_1_139 (nat_lit 1100) (ec41470_5001_1_447 p ec41470_5001_1_7 (ec41470_5001_1_42 p) (ec41470_5001_1_344 p) (ec41470_5001_1_448 p))) (ec41470_5001_1_446 p (nat_lit 1) (ec41470_5001_1_299 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4404)) (ec41470_5001_1_651 p)) (ec41470_5001_1_246 p)))

private theorem ec41470_5001_1_837 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_5001_1_407 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_5001_1_61 ec41470_5001_1_493 (Nat.add ec41470_5001_1_213 ec41470_5001_1_285) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_5001_1_407 (nat_lit 0) (ec41470_5001_1_87 ec41470_5001_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_5001_1_536) (ec41470_5001_1_534 ec41470_5001_1_4 ec41470_5001_1_407 ec41470_5001_1_207 ec41470_5001_1_532) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_5001_1_536 ec41470_5001_1_213 ec41470_5001_1_285 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_5001_1_536 ec41470_5001_1_145 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_5001_1_536 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_5001_1_75 (nat_lit 0) ec41470_5001_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_5001_1_536) (ec41470_5001_1_533 (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_5001_1_684) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_5001_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_5001_1_75) ec41470_5001_1_407 ec41470_5001_1_140 ec41470_5001_1_161 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_5001_1_536 ec41470_5001_1_75 ec41470_5001_1_99 (nat_lit 10000000000) (ec41470_5001_1_534 (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_5001_1_684)) (ec41470_5001_1_533 ec41470_5001_1_4 ec41470_5001_1_407 ec41470_5001_1_207 ec41470_5001_1_532) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_5001_1_407 ec41470_5001_1_75 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_5001_1_370)))

private theorem ec41470_5001_1_838 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁) ec41470_5001_1_305 (ec41470_5001_1_738 p d₁) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_765 p d₁ ec41470_5001_1_305 (ec41470_5001_1_96 p) (ec41470_5001_1_738 p d₁) (ec41470_5001_1_832 p d₁)

private theorem ec41470_5001_1_839 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃) ec41470_5001_1_305 (ec41470_5001_1_736 p d₃) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_758 p d₃ ec41470_5001_1_305 (ec41470_5001_1_96 p) (ec41470_5001_1_736 p d₃) (ec41470_5001_1_831 p d₃)

private theorem ec41470_5001_1_840 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_750 p d₂) ec41470_5001_1_305 (ec41470_5001_1_737 p d₂) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_754 p d₂ ec41470_5001_1_305 (ec41470_5001_1_96 p) (ec41470_5001_1_737 p d₂) (ec41470_5001_1_834 p d₂)

private theorem ec41470_5001_1_841 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (ec41470_5001_1_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_413 ec41470_5001_1_405) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_815 p d₁ d₂ d₃ ec41470_5001_1_405 (ec41470_5001_1_289 p) (ec41470_5001_1_810 p d₁ d₂ d₃) (ec41470_5001_1_816 p d₁ d₂ d₃)

private theorem ec41470_5001_1_842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) ec41470_5001_1_405 (ec41470_5001_1_810 p d₁ d₂ d₃) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_814 p d₁ d₂ d₃ ec41470_5001_1_405 (ec41470_5001_1_289 p) (ec41470_5001_1_810 p d₁ d₂ d₃) (ec41470_5001_1_816 p d₁ d₂ d₃)

private theorem ec41470_5001_1_843 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁) ec41470_5001_1_287 (ec41470_5001_1_723 p d₁) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_765 p d₁ ec41470_5001_1_287 (ec41470_5001_1_325 p) (ec41470_5001_1_723 p d₁) (ec41470_5001_1_838 p d₁)

private theorem ec41470_5001_1_844 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃) ec41470_5001_1_287 (ec41470_5001_1_732 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_758 p d₃ ec41470_5001_1_287 (ec41470_5001_1_114 d₃) (ec41470_5001_1_732 p) (ec41470_5001_1_839 p d₃)

private theorem ec41470_5001_1_845 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_750 p d₂) ec41470_5001_1_287 (ec41470_5001_1_725 p d₂) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_754 p d₂ ec41470_5001_1_287 (ec41470_5001_1_325 p) (ec41470_5001_1_725 p d₂) (ec41470_5001_1_840 p d₂)

private theorem ec41470_5001_1_846 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_750 p d₂) ec41470_5001_1_273 (ec41470_5001_1_716 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_754 p d₂ ec41470_5001_1_273 (ec41470_5001_1_127 d₂) (ec41470_5001_1_716 p) (ec41470_5001_1_845 p d₂)

private theorem ec41470_5001_1_847 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁) ec41470_5001_1_273 (ec41470_5001_1_710 p d₁) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_765 p d₁ ec41470_5001_1_273 (ec41470_5001_1_307 p) (ec41470_5001_1_710 p d₁) (ec41470_5001_1_843 p d₁)

private theorem ec41470_5001_1_848 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃) ec41470_5001_1_273 (ec41470_5001_1_716 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_758 p d₃ ec41470_5001_1_273 (ec41470_5001_1_325 p) (ec41470_5001_1_716 p) (ec41470_5001_1_844 p d₃)

private theorem ec41470_5001_1_849 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) ec41470_5001_1_397 (ec41470_5001_1_807 p d₁ d₂ d₃) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_814 p d₁ d₂ d₃ ec41470_5001_1_397 (ec41470_5001_1_328 d₁ d₂ d₃) (ec41470_5001_1_807 p d₁ d₂ d₃) (ec41470_5001_1_842 p d₁ d₂ d₃)

private theorem ec41470_5001_1_850 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁) ec41470_5001_1_258 (ec41470_5001_1_705 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_765 p d₁ ec41470_5001_1_258 (ec41470_5001_1_131 d₁) (ec41470_5001_1_705 p) (ec41470_5001_1_847 p d₁)

private theorem ec41470_5001_1_851 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_750 p d₂) ec41470_5001_1_258 (ec41470_5001_1_705 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_754 p d₂ ec41470_5001_1_258 (ec41470_5001_1_307 p) (ec41470_5001_1_705 p) (ec41470_5001_1_846 p d₂)

private theorem ec41470_5001_1_852 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃) ec41470_5001_1_258 (ec41470_5001_1_705 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_758 p d₃ ec41470_5001_1_258 (ec41470_5001_1_307 p) (ec41470_5001_1_705 p) (ec41470_5001_1_848 p d₃)

private theorem ec41470_5001_1_853 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁) ec41470_5001_1_240 (ec41470_5001_1_686 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_765 p d₁ ec41470_5001_1_240 ec41470_5001_1_301 (ec41470_5001_1_686 p) (ec41470_5001_1_850 p d₁)

private theorem ec41470_5001_1_854 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_750 p d₂) ec41470_5001_1_240 (ec41470_5001_1_686 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_754 p d₂ ec41470_5001_1_240 ec41470_5001_1_301 (ec41470_5001_1_686 p) (ec41470_5001_1_851 p d₂)

private theorem ec41470_5001_1_855 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃) ec41470_5001_1_240 (ec41470_5001_1_686 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_758 p d₃ ec41470_5001_1_240 ec41470_5001_1_301 (ec41470_5001_1_686 p) (ec41470_5001_1_852 p d₃)

private theorem ec41470_5001_1_856 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) ec41470_5001_1_383 (ec41470_5001_1_803 p d₁ d₂ d₃) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_814 p d₁ d₂ d₃ ec41470_5001_1_383 (ec41470_5001_1_81 d₃) (ec41470_5001_1_803 p d₁ d₂ d₃) (ec41470_5001_1_849 p d₁ d₂ d₃)

private theorem ec41470_5001_1_857 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁) ec41470_5001_1_201 (ec41470_5001_1_671 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_765 p d₁ ec41470_5001_1_201 (ec41470_5001_1_329 p) (ec41470_5001_1_671 p) (ec41470_5001_1_853 p d₁)

private theorem ec41470_5001_1_858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_750 p d₂) ec41470_5001_1_201 (ec41470_5001_1_671 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_754 p d₂ ec41470_5001_1_201 (ec41470_5001_1_329 p) (ec41470_5001_1_671 p) (ec41470_5001_1_854 p d₂)

private theorem ec41470_5001_1_859 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃) ec41470_5001_1_201 (ec41470_5001_1_671 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_758 p d₃ ec41470_5001_1_201 (ec41470_5001_1_329 p) (ec41470_5001_1_671 p) (ec41470_5001_1_855 p d₃)

private theorem ec41470_5001_1_860 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁) ec41470_5001_1_152 (ec41470_5001_1_636 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_765 p d₁ ec41470_5001_1_152 (ec41470_5001_1_306 p) (ec41470_5001_1_636 p) (ec41470_5001_1_857 p d₁)

private theorem ec41470_5001_1_861 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_750 p d₂) ec41470_5001_1_152 (ec41470_5001_1_636 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_754 p d₂ ec41470_5001_1_152 (ec41470_5001_1_306 p) (ec41470_5001_1_636 p) (ec41470_5001_1_858 p d₂)

private theorem ec41470_5001_1_862 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃) ec41470_5001_1_152 (ec41470_5001_1_636 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_758 p d₃ ec41470_5001_1_152 (ec41470_5001_1_306 p) (ec41470_5001_1_636 p) (ec41470_5001_1_859 p d₃)

private theorem ec41470_5001_1_863 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) ec41470_5001_1_367 (ec41470_5001_1_802 p d₁ d₂ d₃) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_814 p d₁ d₂ d₃ ec41470_5001_1_367 (ec41470_5001_1_83 d₂) (ec41470_5001_1_802 p d₁ d₂ d₃) (ec41470_5001_1_856 p d₁ d₂ d₃)

private theorem ec41470_5001_1_864 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁) ec41470_5001_1_89 (ec41470_5001_1_556 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_765 p d₁ ec41470_5001_1_89 (ec41470_5001_1_333 p) (ec41470_5001_1_556 p) (ec41470_5001_1_860 p d₁)

private theorem ec41470_5001_1_865 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_750 p d₂) ec41470_5001_1_89 (ec41470_5001_1_556 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_754 p d₂ ec41470_5001_1_89 (ec41470_5001_1_333 p) (ec41470_5001_1_556 p) (ec41470_5001_1_861 p d₂)

private theorem ec41470_5001_1_866 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃) ec41470_5001_1_89 (ec41470_5001_1_556 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_758 p d₃ ec41470_5001_1_89 (ec41470_5001_1_333 p) (ec41470_5001_1_556 p) (ec41470_5001_1_862 p d₃)

private theorem ec41470_5001_1_867 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁) ec41470_5001_1_54 (ec41470_5001_1_415 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_765 p d₁ ec41470_5001_1_54 (ec41470_5001_1_304 p) (ec41470_5001_1_415 p) (ec41470_5001_1_864 p d₁)

private theorem ec41470_5001_1_868 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_750 p d₂) ec41470_5001_1_54 (ec41470_5001_1_415 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_754 p d₂ ec41470_5001_1_54 (ec41470_5001_1_304 p) (ec41470_5001_1_415 p) (ec41470_5001_1_865 p d₂)

private theorem ec41470_5001_1_869 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃) ec41470_5001_1_54 (ec41470_5001_1_415 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_758 p d₃ ec41470_5001_1_54 (ec41470_5001_1_304 p) (ec41470_5001_1_415 p) (ec41470_5001_1_866 p d₃)

private theorem ec41470_5001_1_870 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁) ec41470_5001_1_20 ec41470_5001_1_188 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_765 p d₁ ec41470_5001_1_20 (ec41470_5001_1_299 p) ec41470_5001_1_188 (ec41470_5001_1_867 p d₁)

private theorem ec41470_5001_1_871 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_750 p d₂) ec41470_5001_1_20 ec41470_5001_1_188 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_754 p d₂ ec41470_5001_1_20 (ec41470_5001_1_299 p) ec41470_5001_1_188 (ec41470_5001_1_868 p d₂)

private theorem ec41470_5001_1_872 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) ec41470_5001_1_354 (ec41470_5001_1_798 p d₁ d₂ d₃) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_814 p d₁ d₂ d₃ ec41470_5001_1_354 (ec41470_5001_1_326 d₁ d₂ d₃) (ec41470_5001_1_798 p d₁ d₂ d₃) (ec41470_5001_1_863 p d₁ d₂ d₃)

private theorem ec41470_5001_1_873 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃) ec41470_5001_1_20 ec41470_5001_1_188 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_758 p d₃ ec41470_5001_1_20 (ec41470_5001_1_299 p) ec41470_5001_1_188 (ec41470_5001_1_869 p d₃)

private theorem ec41470_5001_1_874 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁)) ec41470_5001_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_339 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_764 p d₁ (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 241785163922925834980558111001000)) (ec41470_5001_1_870 p d₁)

private theorem ec41470_5001_1_875 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_750 p d₂)) ec41470_5001_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_339 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_755 p d₂ (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 241785163922925834980558111001000)) (ec41470_5001_1_871 p d₂)

private theorem ec41470_5001_1_876 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃)) ec41470_5001_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_339 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_759 p d₃ (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 241785163922925834980558111001000)) (ec41470_5001_1_873 p d₃)

private theorem ec41470_5001_1_877 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) ec41470_5001_1_330 (ec41470_5001_1_753 p d₁ d₂ d₃) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_814 p d₁ d₂ d₃ ec41470_5001_1_330 (ec41470_5001_1_84 d₁) (ec41470_5001_1_753 p d₁ d₂ d₃) (ec41470_5001_1_872 p d₁ d₂ d₃)

private theorem ec41470_5001_1_878 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) ec41470_5001_1_311 (ec41470_5001_1_745 p d₁ d₂ d₃) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_814 p d₁ d₂ d₃ ec41470_5001_1_311 (ec41470_5001_1_96 p) (ec41470_5001_1_745 p d₁ d₂ d₃) (ec41470_5001_1_877 p d₁ d₂ d₃)

private theorem ec41470_5001_1_879 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) ec41470_5001_1_606 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_608 ec41470_5001_1_606) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_777 p d₁ ec41470_5001_1_608 ec41470_5001_1_606 Bool.false Bool.false (ec41470_5001_1_780 p d₁ ec41470_5001_1_602 Bool.false (nat_lit 4999) (ec41470_5001_1_773 p d₁ (ec41470_5001_1_307 p) (ec41470_5001_1_329 p) ec41470_5001_1_455 ec41470_5001_1_414 (ec41470_5001_1_762 p d₁ ec41470_5001_1_273 (ec41470_5001_1_307 p) (ec41470_5001_1_710 p d₁) (ec41470_5001_1_843 p d₁)) (ec41470_5001_1_764 p d₁ ec41470_5001_1_201 (ec41470_5001_1_329 p) (ec41470_5001_1_671 p) (ec41470_5001_1_853 p d₁)) (ec41470_5001_1_321 p)))

private theorem ec41470_5001_1_880 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_5001_1_502 (Nat.add ec41470_5001_1_401 ec41470_5001_1_615) (Bool.or Bool.true Bool.true) :=
  ec41470_5001_1_510 ec41470_5001_1_401 ec41470_5001_1_615 Bool.true Bool.true (ec41470_5001_1_511 ec41470_5001_1_382 Bool.true (nat_lit 12799) (ec41470_5001_1_509 ec41470_5001_1_120 ec41470_5001_1_69 ec41470_5001_1_228 ec41470_5001_1_272 (ec41470_5001_1_576 (nat_lit 69) ec41470_5001_1_748) (ec41470_5001_1_513 ec41470_5001_1_34 ec41470_5001_1_253 (nat_lit 100) (ec41470_5001_1_500 ec41470_5001_1_66 ec41470_5001_1_34 ec41470_5001_1_294 ec41470_5001_1_675)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec41470_5001_1_104 ec41470_5001_1_480 (Nat.add ec41470_5001_1_331 ec41470_5001_1_362) ec41470_5001_1_120 ec41470_5001_1_69 (Nat.mul (nat_lit 69) ec41470_5001_1_157) (Nat.mul (nat_lit 100) ec41470_5001_1_226) (ec41470_5001_1_531 ec41470_5001_1_75 ec41470_5001_1_157 (nat_lit 69) (ec41470_5001_1_521 (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec41470_5001_1_718)) (ec41470_5001_1_528 ec41470_5001_1_34 ec41470_5001_1_226 (nat_lit 100) (ec41470_5001_1_523 ec41470_5001_1_59 ec41470_5001_1_34 ec41470_5001_1_412 ec41470_5001_1_516)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_5001_1_525 ec41470_5001_1_331 ec41470_5001_1_362 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_5001_1_525 ec41470_5001_1_120 ec41470_5001_1_319 ec41470_5001_1_192 ec41470_5001_1_234 (ec41470_5001_1_528 ec41470_5001_1_75 ec41470_5001_1_136 (nat_lit 69) (ec41470_5001_1_523 (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec41470_5001_1_718)) (ec41470_5001_1_531 ec41470_5001_1_301 ec41470_5001_1_176 (nat_lit 100) (ec41470_5001_1_521 ec41470_5001_1_1 ec41470_5001_1_301 ec41470_5001_1_181 ec41470_5001_1_678)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_5001_1_525 ec41470_5001_1_337 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_5001_1_525 ec41470_5001_1_301 ec41470_5001_1_34 ec41470_5001_1_203 ec41470_5001_1_222 (ec41470_5001_1_523 ec41470_5001_1_1 ec41470_5001_1_301 ec41470_5001_1_181 ec41470_5001_1_678) (ec41470_5001_1_521 ec41470_5001_1_59 ec41470_5001_1_34 ec41470_5001_1_412 ec41470_5001_1_516) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec41470_5001_1_510 ec41470_5001_1_408 ec41470_5001_1_494 Bool.true Bool.false (ec41470_5001_1_511 ec41470_5001_1_395 Bool.true (nat_lit 99) (ec41470_5001_1_509 ec41470_5001_1_126 ec41470_5001_1_86 ec41470_5001_1_230 ec41470_5001_1_282 (ec41470_5001_1_576 (nat_lit 20493) ec41470_5001_1_748) (ec41470_5001_1_513 ec41470_5001_1_37 ec41470_5001_1_277 (nat_lit 1280) (ec41470_5001_1_500 ec41470_5001_1_101 ec41470_5001_1_37 ec41470_5001_1_386 ec41470_5001_1_505)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec41470_5001_1_94 ec41470_5001_1_385 (Nat.add ec41470_5001_1_379 ec41470_5001_1_377) ec41470_5001_1_126 ec41470_5001_1_86 (Nat.mul (nat_lit 20493) ec41470_5001_1_160) (Nat.mul (nat_lit 1280) ec41470_5001_1_209) (ec41470_5001_1_445 ec41470_5001_1_75 ec41470_5001_1_160 (nat_lit 20493) (ec41470_5001_1_433 (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec41470_5001_1_683)) (ec41470_5001_1_444 ec41470_5001_1_37 ec41470_5001_1_209 (nat_lit 1280) (ec41470_5001_1_432 ec41470_5001_1_25 ec41470_5001_1_37 ec41470_5001_1_199 ec41470_5001_1_645)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_5001_1_429 ec41470_5001_1_379 ec41470_5001_1_377 Bool.true Bool.false (ec41470_5001_1_441 ec41470_5001_1_357 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_5001_1_429 ec41470_5001_1_126 ec41470_5001_1_85 ec41470_5001_1_190 ec41470_5001_1_256 (ec41470_5001_1_444 ec41470_5001_1_75 ec41470_5001_1_149 (nat_lit 20493) (ec41470_5001_1_432 (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec41470_5001_1_683)) (ec41470_5001_1_445 ec41470_5001_1_35 ec41470_5001_1_225 (nat_lit 12800) (ec41470_5001_1_433 ec41470_5001_1_57 ec41470_5001_1_35 ec41470_5001_1_293 ec41470_5001_1_430)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec41470_5001_1_97 ec41470_5001_1_478 (Nat.add ec41470_5001_1_361 ec41470_5001_1_392) ec41470_5001_1_126 ec41470_5001_1_85 (Nat.mul (nat_lit 20493) ec41470_5001_1_143) (Nat.mul (nat_lit 12800) ec41470_5001_1_238) (ec41470_5001_1_527 ec41470_5001_1_75 ec41470_5001_1_143 (nat_lit 20493) (ec41470_5001_1_515 (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec41470_5001_1_717)) (ec41470_5001_1_529 ec41470_5001_1_35 ec41470_5001_1_238 (nat_lit 12800) (ec41470_5001_1_519 ec41470_5001_1_48 ec41470_5001_1_35 ec41470_5001_1_416 ec41470_5001_1_526)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_5001_1_517 ec41470_5001_1_361 ec41470_5001_1_392 Bool.true Bool.false (ec41470_5001_1_530 ec41470_5001_1_340 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_5001_1_517 ec41470_5001_1_120 ec41470_5001_1_319 ec41470_5001_1_205 ec41470_5001_1_233 (ec41470_5001_1_529 ec41470_5001_1_75 ec41470_5001_1_144 (nat_lit 69) (ec41470_5001_1_519 (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec41470_5001_1_717)) (ec41470_5001_1_527 ec41470_5001_1_301 ec41470_5001_1_185 (nat_lit 100) (ec41470_5001_1_515 ec41470_5001_1_21 ec41470_5001_1_301 ec41470_5001_1_206 ec41470_5001_1_679)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec41470_5001_1_530 ec41470_5001_1_368 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec41470_5001_1_517 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_5001_1_301) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_5001_1_35) ec41470_5001_1_242 ec41470_5001_1_260 (ec41470_5001_1_529 ec41470_5001_1_301 ec41470_5001_1_174 (nat_lit 594) (ec41470_5001_1_519 ec41470_5001_1_21 ec41470_5001_1_301 ec41470_5001_1_206 ec41470_5001_1_679)) (ec41470_5001_1_527 ec41470_5001_1_35 ec41470_5001_1_227 (nat_lit 256) (ec41470_5001_1_515 ec41470_5001_1_48 ec41470_5001_1_35 ec41470_5001_1_416 ec41470_5001_1_526)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)))))) (ec41470_5001_1_441 ec41470_5001_1_355 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_5001_1_429 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_5001_1_35) ec41470_5001_1_37 ec41470_5001_1_254 ec41470_5001_1_196 (ec41470_5001_1_444 ec41470_5001_1_35 ec41470_5001_1_224 (nat_lit 10) (ec41470_5001_1_432 ec41470_5001_1_57 ec41470_5001_1_35 ec41470_5001_1_293 ec41470_5001_1_430)) (ec41470_5001_1_433 ec41470_5001_1_25 ec41470_5001_1_37 ec41470_5001_1_199 ec41470_5001_1_645) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))))))))) (ec41470_5001_1_511 ec41470_5001_1_484 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_5001_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_5001_1_76 ec41470_5001_1_37) ec41470_5001_1_39 ec41470_5001_1_404 ec41470_5001_1_243 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec41470_5001_1_502 ec41470_5001_1_76 ec41470_5001_1_37 ec41470_5001_1_271 ec41470_5001_1_268 (ec41470_5001_1_512 ec41470_5001_1_34 ec41470_5001_1_255 (nat_lit 10) (ec41470_5001_1_501 ec41470_5001_1_66 ec41470_5001_1_34 ec41470_5001_1_294 ec41470_5001_1_675)) (ec41470_5001_1_501 ec41470_5001_1_101 ec41470_5001_1_37 ec41470_5001_1_386 ec41470_5001_1_505)) (ec41470_5001_1_500 ec41470_5001_1_11 ec41470_5001_1_39 ec41470_5001_1_178 ec41470_5001_1_712) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))))))

private theorem ec41470_5001_1_881 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec41470_5001_1_96 p))) (Nat.mul (nat_lit 10000) ec41470_5001_1_539) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_820 p d₁ d₂ d₃ (ec41470_5001_1_96 p) ec41470_5001_1_539 (nat_lit 10000) (ec41470_5001_1_817 p d₁ d₂ d₃ ec41470_5001_1_311 (ec41470_5001_1_96 p) (ec41470_5001_1_745 p d₁ d₂ d₃) (ec41470_5001_1_877 p d₁ d₂ d₃))

private theorem ec41470_5001_1_882 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.mul (Nat.succ (nat_lit 4999)) ec41470_5001_1_599) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_785 p d₂ ec41470_5001_1_599 Bool.false (nat_lit 4999) (ec41470_5001_1_792 p d₂ (ec41470_5001_1_307 p) (ec41470_5001_1_329 p) ec41470_5001_1_435 ec41470_5001_1_414 (ec41470_5001_1_768 p d₂ ec41470_5001_1_258 (ec41470_5001_1_307 p) (ec41470_5001_1_705 p) (ec41470_5001_1_846 p d₂)) (ec41470_5001_1_755 p d₂ ec41470_5001_1_201 (ec41470_5001_1_329 p) (ec41470_5001_1_671 p) (ec41470_5001_1_854 p d₂)) (ec41470_5001_1_321 p))

private theorem ec41470_5001_1_883 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.mul (Nat.succ (nat_lit 4999)) ec41470_5001_1_599) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_793 p d₃ ec41470_5001_1_599 Bool.false (nat_lit 4999) (ec41470_5001_1_791 p d₃ (ec41470_5001_1_307 p) (ec41470_5001_1_329 p) ec41470_5001_1_435 ec41470_5001_1_414 (ec41470_5001_1_763 p d₃ ec41470_5001_1_258 (ec41470_5001_1_307 p) (ec41470_5001_1_705 p) (ec41470_5001_1_848 p d₃)) (ec41470_5001_1_759 p d₃ ec41470_5001_1_201 (ec41470_5001_1_329 p) (ec41470_5001_1_671 p) (ec41470_5001_1_855 p d₃)) (ec41470_5001_1_321 p))

private theorem ec41470_5001_1_884 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), @LE.le Real Real.instLE (ec41470_5001_1_114 d₃) (ec41470_5001_1_299 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_472 ec41470_5001_1_369) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_770 p d₃ (ec41470_5001_1_114 d₃) (ec41470_5001_1_299 p) ec41470_5001_1_472 ec41470_5001_1_369 (ec41470_5001_1_763 p d₃ ec41470_5001_1_287 (ec41470_5001_1_114 d₃) (ec41470_5001_1_732 p) (ec41470_5001_1_839 p d₃)) (ec41470_5001_1_759 p d₃ ec41470_5001_1_20 (ec41470_5001_1_299 p) ec41470_5001_1_188 (ec41470_5001_1_869 p d₃))

private theorem ec41470_5001_1_885 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_5001_1_325 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_413 ec41470_5001_1_302) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_817 p d₁ d₂ d₃ ec41470_5001_1_302 (ec41470_5001_1_325 p) (ec41470_5001_1_735 p d₁ d₂ d₃) (ec41470_5001_1_878 p d₁ d₂ d₃)

private theorem ec41470_5001_1_886 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) ec41470_5001_1_302 (ec41470_5001_1_735 p d₁ d₂ d₃) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_814 p d₁ d₂ d₃ ec41470_5001_1_302 (ec41470_5001_1_325 p) (ec41470_5001_1_735 p d₁ d₂ d₃) (ec41470_5001_1_878 p d₁ d₂ d₃)

private theorem ec41470_5001_1_887 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (ec41470_5001_1_325 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_413 ec41470_5001_1_302) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_815 p d₁ d₂ d₃ ec41470_5001_1_302 (ec41470_5001_1_325 p) (ec41470_5001_1_735 p d₁ d₂ d₃) (ec41470_5001_1_878 p d₁ d₂ d₃)

private theorem ec41470_5001_1_888 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) ec41470_5001_1_606 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_603 ec41470_5001_1_606) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_786 p d₂ ec41470_5001_1_603 ec41470_5001_1_606 Bool.false Bool.false (ec41470_5001_1_882 p d₂)

private theorem ec41470_5001_1_889 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) ec41470_5001_1_606 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_603 ec41470_5001_1_606) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_784 p d₃ ec41470_5001_1_603 ec41470_5001_1_606 Bool.false Bool.false (ec41470_5001_1_883 p d₃)

private theorem ec41470_5001_1_890 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), @LE.le Real Real.instLE (ec41470_5001_1_127 d₂) (ec41470_5001_1_299 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_455 ec41470_5001_1_369) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_782 p d₂ (ec41470_5001_1_127 d₂) (ec41470_5001_1_299 p) ec41470_5001_1_455 ec41470_5001_1_369 (ec41470_5001_1_768 p d₂ ec41470_5001_1_273 (ec41470_5001_1_127 d₂) (ec41470_5001_1_716 p) (ec41470_5001_1_845 p d₂)) (ec41470_5001_1_755 p d₂ ec41470_5001_1_20 (ec41470_5001_1_299 p) ec41470_5001_1_188 (ec41470_5001_1_868 p d₂))

private theorem ec41470_5001_1_891 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (ec41470_5001_1_325 p) ec41470_5001_1_537 → @Eq Real (ec41470_5001_1_325 p) (ec41470_5001_1_164 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_544 ec41470_5001_1_537) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_822 p d₁ d₂ d₃ (ec41470_5001_1_164 p) (ec41470_5001_1_325 p) ec41470_5001_1_544 ec41470_5001_1_537 (ec41470_5001_1_881 p d₁ d₂ d₃)

private theorem ec41470_5001_1_892 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_5001_1_304 p)) ec41470_5001_1_388 → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (Nat.add (Nat.add ec41470_5001_1_795 ec41470_5001_1_808) (Nat.mul (Nat.succ n) (Nat.add ec41470_5001_1_388 (ec41470_5001_1_450 ec41470_5001_1_438))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁)) (Nat.add ec41470_5001_1_795 ec41470_5001_1_808) Bool.true → @LT.lt Real Real.instLT (ec41470_5001_1_391 d₁) (ec41470_5001_1_304 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_348 (ec41470_5001_1_749 p d₁) (Nat.add ec41470_5001_1_795 ec41470_5001_1_808) (ec41470_5001_1_391 d₁) (ec41470_5001_1_304 p) (ec41470_5001_1_450 ec41470_5001_1_438) ec41470_5001_1_388 (ec41470_5001_1_781 p d₁ (ec41470_5001_1_131 d₁) ec41470_5001_1_315 ec41470_5001_1_440 ec41470_5001_1_438 (ec41470_5001_1_764 p d₁ ec41470_5001_1_258 (ec41470_5001_1_131 d₁) (ec41470_5001_1_705 p) (ec41470_5001_1_847 p d₁)) (ec41470_5001_1_787 p d₁ ec41470_5001_1_301 ec41470_5001_1_424 (nat_lit 2) (ec41470_5001_1_764 p d₁ ec41470_5001_1_240 ec41470_5001_1_301 (ec41470_5001_1_686 p) (ec41470_5001_1_850 p d₁))))

private theorem ec41470_5001_1_893 :
    @LT.lt Real Real.instLT ec41470_5001_1_122 ec41470_5001_1_80 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec41470_5001_1_156 ec41470_5001_1_460 (Nat.add ec41470_5001_1_401 ec41470_5001_1_615) ec41470_5001_1_122 ec41470_5001_1_80 (Nat.mul (nat_lit 5865) ec41470_5001_1_200) (Nat.mul (nat_lit 256) ec41470_5001_1_236) (ec41470_5001_1_513 ec41470_5001_1_75 ec41470_5001_1_200 (nat_lit 5865) (ec41470_5001_1_500 (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec41470_5001_1_734)) (ec41470_5001_1_512 ec41470_5001_1_39 ec41470_5001_1_236 (nat_lit 256) (ec41470_5001_1_501 ec41470_5001_1_11 ec41470_5001_1_39 ec41470_5001_1_178 ec41470_5001_1_712)) (nat_lit 499) ((by decide +kernel)) ec41470_5001_1_880

private theorem ec41470_5001_1_894 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_5001_1_325 p))) (Nat.mul (nat_lit 65536) ec41470_5001_1_535) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_820 p d₁ d₂ d₃ (ec41470_5001_1_325 p) ec41470_5001_1_535 (nat_lit 65536) (ec41470_5001_1_885 p d₁ d₂ d₃)

private theorem ec41470_5001_1_895 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (ec41470_5001_1_304 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_413 ec41470_5001_1_290) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_815 p d₁ d₂ d₃ ec41470_5001_1_290 (ec41470_5001_1_304 p) (ec41470_5001_1_724 p d₁ d₂ d₃) (ec41470_5001_1_886 p d₁ d₂ d₃)

private theorem ec41470_5001_1_896 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) ec41470_5001_1_290 (ec41470_5001_1_724 p d₁ d₂ d₃) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_814 p d₁ d₂ d₃ ec41470_5001_1_290 (ec41470_5001_1_304 p) (ec41470_5001_1_724 p d₁ d₂ d₃) (ec41470_5001_1_886 p d₁ d₂ d₃)

private theorem ec41470_5001_1_897 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_5001_1_304 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_413 ec41470_5001_1_290) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_817 p d₁ d₂ d₃ ec41470_5001_1_290 (ec41470_5001_1_304 p) (ec41470_5001_1_724 p d₁ d₂ d₃) (ec41470_5001_1_886 p d₁ d₂ d₃)

private theorem ec41470_5001_1_898 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), @LE.le Real Real.instLE (ec41470_5001_1_131 d₁) (ec41470_5001_1_299 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_435 ec41470_5001_1_369) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_788 p d₁ (ec41470_5001_1_131 d₁) (ec41470_5001_1_299 p) ec41470_5001_1_435 ec41470_5001_1_369 (ec41470_5001_1_762 p d₁ ec41470_5001_1_258 (ec41470_5001_1_131 d₁) (ec41470_5001_1_705 p) (ec41470_5001_1_847 p d₁)) (ec41470_5001_1_764 p d₁ ec41470_5001_1_20 (ec41470_5001_1_299 p) ec41470_5001_1_188 (ec41470_5001_1_867 p d₁))

private theorem ec41470_5001_1_899 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_760 p d₁) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_5001_1_307 p) ec41470_5001_1_110) (Nat.add ec41470_5001_1_453 ec41470_5001_1_372) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_781 p d₁ (ec41470_5001_1_307 p) ec41470_5001_1_110 ec41470_5001_1_453 ec41470_5001_1_372 (ec41470_5001_1_764 p d₁ ec41470_5001_1_273 (ec41470_5001_1_307 p) (ec41470_5001_1_710 p d₁) (ec41470_5001_1_843 p d₁)) (ec41470_5001_1_800 p d₁ (nat_lit 1048576) (ec41470_5001_1_874 p d₁))

private theorem ec41470_5001_1_900 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_472 ec41470_5001_1_369) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat) (k₃ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₃ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃) ↦ ec41470_5001_1_884 p d₃ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le_q842 Bool.false (ec41470_5001_1_81 d₃) (ec41470_5001_1_280 p) k₃ (ec41470_5001_1_168 (ec41470_5001_1_81 d₃) ec41470_5001_1_214 (ec41470_5001_1_107 (ec41470_5001_1_41 d₃) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 d₃).2 (ec41470_5001_1_687 p r P b d₃ p₃)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec41470_5001_1_836 p))

private theorem ec41470_5001_1_901 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (Nat.add (Nat.add ec41470_5001_1_828 ec41470_5001_1_835) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec41470_5001_1_561) ec41470_5001_1_575)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (Nat.add ec41470_5001_1_828 ec41470_5001_1_835) s → @LE.le Real Real.instLE (ec41470_5001_1_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec41470_5001_1_83 d₂)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_828 ec41470_5001_1_835) (ec41470_5001_1_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec41470_5001_1_83 d₂)) ec41470_5001_1_575 (Nat.mul (nat_lit 4) ec41470_5001_1_561) (ec41470_5001_1_841 p d₁ d₂ d₃) (ec41470_5001_1_820 p d₁ d₂ d₃ (ec41470_5001_1_83 d₂) ec41470_5001_1_561 (nat_lit 4) (ec41470_5001_1_817 p d₁ d₂ d₃ ec41470_5001_1_367 (ec41470_5001_1_83 d₂) (ec41470_5001_1_802 p d₁ d₂ d₃) (ec41470_5001_1_856 p d₁ d₂ d₃)))

private theorem ec41470_5001_1_902 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (Nat.add (Nat.add ec41470_5001_1_828 ec41470_5001_1_835) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 4) ec41470_5001_1_561) ec41470_5001_1_575)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (Nat.add ec41470_5001_1_828 ec41470_5001_1_835) s → @LE.le Real Real.instLE (ec41470_5001_1_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec41470_5001_1_83 d₂)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_901 p d₁ d₂ d₃ (nat_lit 0)

private theorem ec41470_5001_1_903 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (Nat.add ec41470_5001_1_828 ec41470_5001_1_835) s → @LE.le Real Real.instLE (ec41470_5001_1_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec41470_5001_1_83 d₂)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_902 p d₁ d₂ d₃ ((by decide +kernel))

private theorem ec41470_5001_1_904 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (Nat.add ec41470_5001_1_828 ec41470_5001_1_835) Bool.true → @LE.le Real Real.instLE (ec41470_5001_1_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec41470_5001_1_83 d₂)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_903 p d₁ d₂ d₃ Bool.true

private theorem ec41470_5001_1_905 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @LT.lt Real Real.instLT (ec41470_5001_1_129 d₁) (ec41470_5001_1_289 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_554 ec41470_5001_1_575) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_824 p d₁ d₂ d₃ (ec41470_5001_1_129 d₁) (ec41470_5001_1_289 p) ec41470_5001_1_554 ec41470_5001_1_575 (ec41470_5001_1_820 p d₁ d₂ d₃ (ec41470_5001_1_84 d₁) ec41470_5001_1_542 (nat_lit 4) (ec41470_5001_1_817 p d₁ d₂ d₃ ec41470_5001_1_330 (ec41470_5001_1_84 d₁) (ec41470_5001_1_753 p d₁ d₂ d₃) (ec41470_5001_1_872 p d₁ d₂ d₃))) (ec41470_5001_1_841 p d₁ d₂ d₃)

private theorem ec41470_5001_1_906 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (ec41470_5001_1_381 p) ec41470_5001_1_622 → @LT.lt Real Real.instLT (ec41470_5001_1_345 p) (ec41470_5001_1_381 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_538 ec41470_5001_1_622) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_824 p d₁ d₂ d₃ (ec41470_5001_1_345 p) (ec41470_5001_1_381 p) ec41470_5001_1_538 ec41470_5001_1_622 (ec41470_5001_1_894 p d₁ d₂ d₃)

private theorem ec41470_5001_1_907 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_5001_1_586 (Nat.add ec41470_5001_1_179 ec41470_5001_1_237) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_5001_1_586 ec41470_5001_1_122 ec41470_5001_1_80 ec41470_5001_1_179 ec41470_5001_1_237 (ec41470_5001_1_588 ec41470_5001_1_75 ec41470_5001_1_150 (nat_lit 5865) (ec41470_5001_1_583 (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec41470_5001_1_733)) (ec41470_5001_1_589 ec41470_5001_1_39 ec41470_5001_1_186 (nat_lit 256) (ec41470_5001_1_582 ec41470_5001_1_16 ec41470_5001_1_39 ec41470_5001_1_183 ec41470_5001_1_706)) ec41470_5001_1_893

private theorem ec41470_5001_1_908 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_5001_1_586 ec41470_5001_1_363 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_5001_1_586 (Nat.add ec41470_5001_1_332 ec41470_5001_1_363) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_5001_1_586 ec41470_5001_1_332 ec41470_5001_1_363 Bool.true Bool.false ec41470_5001_1_907

private theorem ec41470_5001_1_909 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (ec41470_5001_1_326 d₁ d₂ d₃) ec41470_5001_1_557 → @LT.lt Real Real.instLT (ec41470_5001_1_304 p) (ec41470_5001_1_326 d₁ d₂ d₃) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_524 ec41470_5001_1_557) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_824 p d₁ d₂ d₃ (ec41470_5001_1_304 p) (ec41470_5001_1_326 d₁ d₂ d₃) ec41470_5001_1_524 ec41470_5001_1_557 (ec41470_5001_1_897 p d₁ d₂ d₃)

private theorem ec41470_5001_1_910 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.mul (Nat.succ (nat_lit 49)) ec41470_5001_1_587) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat) (k₃ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₃ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃) ↦ ec41470_5001_1_793 p d₃ ec41470_5001_1_587 Bool.false (nat_lit 49) (ec41470_5001_1_900 p r P b d₃ k₃ p₃)

private theorem ec41470_5001_1_911 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), @Eq Real (ec41470_5001_1_333 p) (ec41470_5001_1_306 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_406 ec41470_5001_1_396) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_773 p d₁ (ec41470_5001_1_306 p) (ec41470_5001_1_333 p) ec41470_5001_1_406 ec41470_5001_1_396 (ec41470_5001_1_762 p d₁ ec41470_5001_1_152 (ec41470_5001_1_306 p) (ec41470_5001_1_636 p) (ec41470_5001_1_857 p d₁)) (ec41470_5001_1_764 p d₁ ec41470_5001_1_89 (ec41470_5001_1_333 p) (ec41470_5001_1_556 p) (ec41470_5001_1_860 p d₁))

private theorem ec41470_5001_1_912 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_406 ec41470_5001_1_396) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_911 p d₁ (ec41470_5001_1_322 p)

private theorem ec41470_5001_1_913 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), @Eq Real (ec41470_5001_1_333 p) (ec41470_5001_1_306 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_406 ec41470_5001_1_396) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_792 p d₂ (ec41470_5001_1_306 p) (ec41470_5001_1_333 p) ec41470_5001_1_406 ec41470_5001_1_396 (ec41470_5001_1_768 p d₂ ec41470_5001_1_152 (ec41470_5001_1_306 p) (ec41470_5001_1_636 p) (ec41470_5001_1_858 p d₂)) (ec41470_5001_1_755 p d₂ ec41470_5001_1_89 (ec41470_5001_1_333 p) (ec41470_5001_1_556 p) (ec41470_5001_1_861 p d₂))

private theorem ec41470_5001_1_914 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_5001_1_364 d₁ d₂ d₃)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_413 ec41470_5001_1_276) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_817 p d₁ d₂ d₃ ec41470_5001_1_276 (ec41470_5001_1_364 d₁ d₂ d₃) (ec41470_5001_1_709 p d₁ d₂ d₃) (ec41470_5001_1_896 p d₁ d₂ d₃)

private theorem ec41470_5001_1_915 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) ec41470_5001_1_276 (ec41470_5001_1_709 p d₁ d₂ d₃) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_814 p d₁ d₂ d₃ ec41470_5001_1_276 (ec41470_5001_1_364 d₁ d₂ d₃) (ec41470_5001_1_709 p d₁ d₂ d₃) (ec41470_5001_1_896 p d₁ d₂ d₃)

private theorem ec41470_5001_1_916 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (ec41470_5001_1_364 d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_413 ec41470_5001_1_276) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_815 p d₁ d₂ d₃ ec41470_5001_1_276 (ec41470_5001_1_364 d₁ d₂ d₃) (ec41470_5001_1_709 p d₁ d₂ d₃) (ec41470_5001_1_896 p d₁ d₂ d₃)

private theorem ec41470_5001_1_917 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_406 ec41470_5001_1_396) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_913 p d₂ (ec41470_5001_1_322 p)

private theorem ec41470_5001_1_918 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_757 p d₂) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_5001_1_307 p) ec41470_5001_1_110) (Nat.add ec41470_5001_1_440 ec41470_5001_1_372) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_774 p d₂ (ec41470_5001_1_307 p) ec41470_5001_1_110 ec41470_5001_1_440 ec41470_5001_1_372 (ec41470_5001_1_755 p d₂ ec41470_5001_1_258 (ec41470_5001_1_307 p) (ec41470_5001_1_705 p) (ec41470_5001_1_846 p d₂)) (ec41470_5001_1_801 p d₂ (nat_lit 1048576) (ec41470_5001_1_875 p d₂))

private theorem ec41470_5001_1_919 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), @Eq Real (ec41470_5001_1_333 p) (ec41470_5001_1_306 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_406 ec41470_5001_1_396) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_791 p d₃ (ec41470_5001_1_306 p) (ec41470_5001_1_333 p) ec41470_5001_1_406 ec41470_5001_1_396 (ec41470_5001_1_763 p d₃ ec41470_5001_1_152 (ec41470_5001_1_306 p) (ec41470_5001_1_636 p) (ec41470_5001_1_859 p d₃)) (ec41470_5001_1_759 p d₃ ec41470_5001_1_89 (ec41470_5001_1_333 p) (ec41470_5001_1_556 p) (ec41470_5001_1_862 p d₃))

private theorem ec41470_5001_1_920 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_406 ec41470_5001_1_396) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_919 p d₃ (ec41470_5001_1_322 p)

private theorem ec41470_5001_1_921 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_766 p d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_5001_1_307 p) ec41470_5001_1_110) (Nat.add ec41470_5001_1_440 ec41470_5001_1_372) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_790 p d₃ (ec41470_5001_1_307 p) ec41470_5001_1_110 ec41470_5001_1_440 ec41470_5001_1_372 (ec41470_5001_1_759 p d₃ ec41470_5001_1_258 (ec41470_5001_1_307 p) (ec41470_5001_1_705 p) (ec41470_5001_1_848 p d₃)) (ec41470_5001_1_799 p d₃ (nat_lit 1048576) (ec41470_5001_1_876 p d₃))

private theorem ec41470_5001_1_922 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₂ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₂)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_455 ec41470_5001_1_369) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₂ : Nat) (k₂ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₂)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₂ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂) ↦ ec41470_5001_1_890 p d₂ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le_q842 Bool.false (ec41470_5001_1_83 d₂) (ec41470_5001_1_280 p) k₂ (ec41470_5001_1_168 (ec41470_5001_1_83 d₂) ec41470_5001_1_214 (ec41470_5001_1_107 (ec41470_5001_1_40 d₂) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 d₂).2 (ec41470_5001_1_689 p r P b d₂ p₂)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec41470_5001_1_836 p))

private theorem ec41470_5001_1_923 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.mul (Nat.succ (nat_lit 3276799999999)) ec41470_5001_1_566) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_780 p d₁ ec41470_5001_1_566 Bool.false (nat_lit 3276799999999) (ec41470_5001_1_912 p d₁)

private theorem ec41470_5001_1_924 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.mul (Nat.succ (nat_lit 3276799999999)) ec41470_5001_1_566) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_785 p d₂ ec41470_5001_1_566 Bool.false (nat_lit 3276799999999) (ec41470_5001_1_917 p d₂)

private theorem ec41470_5001_1_925 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.mul (Nat.succ (nat_lit 3276799999999)) ec41470_5001_1_566) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_793 p d₃ ec41470_5001_1_566 Bool.false (nat_lit 3276799999999) (ec41470_5001_1_920 p d₃)

private theorem ec41470_5001_1_926 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) ec41470_5001_1_641 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_596 ec41470_5001_1_641) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat) (k₃ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₃ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃) ↦ ec41470_5001_1_784 p d₃ ec41470_5001_1_596 ec41470_5001_1_641 Bool.false Bool.true (ec41470_5001_1_910 p r P b d₃ k₃ p₃)

private theorem ec41470_5001_1_927 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₂ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₂)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.mul (Nat.succ (nat_lit 49)) ec41470_5001_1_579) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₂ : Nat) (k₂ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₂)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₂ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂) ↦ ec41470_5001_1_785 p d₂ ec41470_5001_1_579 Bool.false (nat_lit 49) (ec41470_5001_1_922 p r P b d₂ k₂ p₂)

private theorem ec41470_5001_1_928 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_5001_1_586 (Nat.add ec41470_5001_1_332 ec41470_5001_1_363) (Bool.or Bool.true Bool.false) :=
  ec41470_5001_1_908 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_5001_1_586 ec41470_5001_1_336 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_5001_1_586 ec41470_5001_1_39 ec41470_5001_1_420 ec41470_5001_1_191 ec41470_5001_1_229 (ec41470_5001_1_583 ec41470_5001_1_16 ec41470_5001_1_39 ec41470_5001_1_183 ec41470_5001_1_706) (ec41470_5001_1_582 ec41470_5001_1_45 ec41470_5001_1_420 ec41470_5001_1_297 ec41470_5001_1_585) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec41470_5001_1_407 Bool.false (nat_lit 10000000000) (nat_lit 1) ec41470_5001_1_370)))

private theorem ec41470_5001_1_929 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_435 ec41470_5001_1_369) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (k₁ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) ↦ ec41470_5001_1_898 p d₁ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le_q842 Bool.false (ec41470_5001_1_84 d₁) (ec41470_5001_1_280 p) k₁ (ec41470_5001_1_168 (ec41470_5001_1_84 d₁) ec41470_5001_1_214 (ec41470_5001_1_107 (ec41470_5001_1_36 d₁) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 d₁).2 (ec41470_5001_1_688 p r P b d₁ p₁)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec41470_5001_1_836 p))

private theorem ec41470_5001_1_930 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (ec41470_5001_1_42 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_413 ec41470_5001_1_251) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_815 p d₁ d₂ d₃ ec41470_5001_1_251 (ec41470_5001_1_42 p) (ec41470_5001_1_704 p d₁ d₂ d₃) (ec41470_5001_1_915 p d₁ d₂ d₃)

private theorem ec41470_5001_1_931 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) ec41470_5001_1_251 (ec41470_5001_1_704 p d₁ d₂ d₃) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_814 p d₁ d₂ d₃ ec41470_5001_1_251 (ec41470_5001_1_42 p) (ec41470_5001_1_704 p d₁ d₂ d₃) (ec41470_5001_1_915 p d₁ d₂ d₃)

private theorem ec41470_5001_1_932 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_5001_1_42 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_413 ec41470_5001_1_251) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_817 p d₁ d₂ d₃ ec41470_5001_1_251 (ec41470_5001_1_42 p) (ec41470_5001_1_704 p d₁ d₂ d₃) (ec41470_5001_1_915 p d₁ d₂ d₃)

private theorem ec41470_5001_1_933 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_5001_1_81 d₃) (ec41470_5001_1_278 d₁ d₂)) ec41470_5001_1_653 → @Eq Real (ec41470_5001_1_364 d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_5001_1_81 d₃) (ec41470_5001_1_278 d₁ d₂)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_507 ec41470_5001_1_653) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_825 p d₁ d₂ d₃ (ec41470_5001_1_364 d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_5001_1_81 d₃) (ec41470_5001_1_278 d₁ d₂)) ec41470_5001_1_507 ec41470_5001_1_653 (ec41470_5001_1_914 p d₁ d₂ d₃)

private theorem ec41470_5001_1_934 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), @LT.lt Real Real.instLT ec41470_5001_1_319 ec41470_5001_1_119 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_437 ec41470_5001_1_371) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_779 p d₁ ec41470_5001_1_319 ec41470_5001_1_119 ec41470_5001_1_437 ec41470_5001_1_371 (ec41470_5001_1_776 p d₁ ec41470_5001_1_301 ec41470_5001_1_426 (nat_lit 100) (ec41470_5001_1_762 p d₁ ec41470_5001_1_240 ec41470_5001_1_301 (ec41470_5001_1_686 p) (ec41470_5001_1_850 p d₁))) (ec41470_5001_1_800 p d₁ (nat_lit 70) (ec41470_5001_1_874 p d₁))

private theorem ec41470_5001_1_935 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_437 ec41470_5001_1_371) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_934 p d₁ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

private theorem ec41470_5001_1_936 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), @LT.lt Real Real.instLT ec41470_5001_1_319 ec41470_5001_1_119 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_437 ec41470_5001_1_371) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_772 p d₂ ec41470_5001_1_319 ec41470_5001_1_119 ec41470_5001_1_437 ec41470_5001_1_371 (ec41470_5001_1_789 p d₂ ec41470_5001_1_301 ec41470_5001_1_426 (nat_lit 100) (ec41470_5001_1_768 p d₂ ec41470_5001_1_240 ec41470_5001_1_301 (ec41470_5001_1_686 p) (ec41470_5001_1_851 p d₂))) (ec41470_5001_1_801 p d₂ (nat_lit 70) (ec41470_5001_1_875 p d₂))

private theorem ec41470_5001_1_937 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_437 ec41470_5001_1_371) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_936 p d₂ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

private theorem ec41470_5001_1_938 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) ec41470_5001_1_685 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_574 ec41470_5001_1_685) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_777 p d₁ ec41470_5001_1_574 ec41470_5001_1_685 Bool.false Bool.false (ec41470_5001_1_923 p d₁)

private theorem ec41470_5001_1_939 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), @LT.lt Real Real.instLT ec41470_5001_1_319 ec41470_5001_1_119 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_437 ec41470_5001_1_371) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_778 p d₃ ec41470_5001_1_319 ec41470_5001_1_119 ec41470_5001_1_437 ec41470_5001_1_371 (ec41470_5001_1_771 p d₃ ec41470_5001_1_301 ec41470_5001_1_426 (nat_lit 100) (ec41470_5001_1_763 p d₃ ec41470_5001_1_240 ec41470_5001_1_301 (ec41470_5001_1_686 p) (ec41470_5001_1_852 p d₃))) (ec41470_5001_1_799 p d₃ (nat_lit 70) (ec41470_5001_1_876 p d₃))

private theorem ec41470_5001_1_940 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_437 ec41470_5001_1_371) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_939 p d₃ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

private theorem ec41470_5001_1_941 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) ec41470_5001_1_682 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_574 ec41470_5001_1_682) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_786 p d₂ ec41470_5001_1_574 ec41470_5001_1_682 Bool.false Bool.false (ec41470_5001_1_924 p d₂)

private theorem ec41470_5001_1_942 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) ec41470_5001_1_682 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_574 ec41470_5001_1_682) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_784 p d₃ ec41470_5001_1_574 ec41470_5001_1_682 Bool.false Bool.false (ec41470_5001_1_925 p d₃)

private theorem ec41470_5001_1_943 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₂ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₂)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) ec41470_5001_1_641 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_590 ec41470_5001_1_641) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₂ : Nat) (k₂ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₂)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₂ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂) ↦ ec41470_5001_1_786 p d₂ ec41470_5001_1_590 ec41470_5001_1_641 Bool.false Bool.true (ec41470_5001_1_927 p r P b d₂ k₂ p₂)

private theorem ec41470_5001_1_944 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.mul (Nat.succ (nat_lit 49)) ec41470_5001_1_573) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (k₁ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) ↦ ec41470_5001_1_780 p d₁ ec41470_5001_1_573 Bool.false (nat_lit 49) (ec41470_5001_1_929 p r P b d₁ k₁ p₁)

private theorem ec41470_5001_1_945 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), @LT.lt Real Real.instLT ec41470_5001_1_125 (ec41470_5001_1_306 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_374 ec41470_5001_1_402) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_779 p d₁ ec41470_5001_1_125 (ec41470_5001_1_306 p) ec41470_5001_1_374 ec41470_5001_1_402 (ec41470_5001_1_776 p d₁ ec41470_5001_1_75 ec41470_5001_1_350 (nat_lit 18446744073709551616) (ec41470_5001_1_762 p d₁ (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 241785163922925834980558111001000)) (ec41470_5001_1_870 p d₁))) (ec41470_5001_1_764 p d₁ ec41470_5001_1_152 (ec41470_5001_1_306 p) (ec41470_5001_1_636 p) (ec41470_5001_1_857 p d₁))

private theorem ec41470_5001_1_946 :
    @LT.lt Real Real.instLT ec41470_5001_1_122 ec41470_5001_1_431 :=
  ec41470_5001_1_154 ec41470_5001_1_555 (Nat.add ec41470_5001_1_332 ec41470_5001_1_363) ec41470_5001_1_122 ec41470_5001_1_431 ec41470_5001_1_195 (Nat.mul (nat_lit 256) ec41470_5001_1_223) (ec41470_5001_1_589 ec41470_5001_1_75 ec41470_5001_1_138 (nat_lit 5865) (ec41470_5001_1_582 (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec41470_5001_1_733)) (ec41470_5001_1_588 ec41470_5001_1_420 ec41470_5001_1_223 (nat_lit 256) (ec41470_5001_1_583 ec41470_5001_1_45 ec41470_5001_1_420 ec41470_5001_1_297 ec41470_5001_1_585)) (nat_lit 0) ((by decide +kernel)) ec41470_5001_1_928

private theorem ec41470_5001_1_947 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1200) (ec41470_5001_1_42 p))) (Nat.mul (nat_lit 1200) ec41470_5001_1_496) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_820 p d₁ d₂ d₃ (ec41470_5001_1_42 p) ec41470_5001_1_496 (nat_lit 1200) (ec41470_5001_1_932 p d₁ d₂ d₃)

private theorem ec41470_5001_1_948 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), @LT.lt Real Real.instLT ec41470_5001_1_125 (ec41470_5001_1_306 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_374 ec41470_5001_1_402) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_772 p d₂ ec41470_5001_1_125 (ec41470_5001_1_306 p) ec41470_5001_1_374 ec41470_5001_1_402 (ec41470_5001_1_789 p d₂ ec41470_5001_1_75 ec41470_5001_1_350 (nat_lit 18446744073709551616) (ec41470_5001_1_768 p d₂ (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 241785163922925834980558111001000)) (ec41470_5001_1_871 p d₂))) (ec41470_5001_1_755 p d₂ ec41470_5001_1_152 (ec41470_5001_1_306 p) (ec41470_5001_1_636 p) (ec41470_5001_1_858 p d₂))

private theorem ec41470_5001_1_949 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), @LT.lt Real Real.instLT ec41470_5001_1_125 (ec41470_5001_1_306 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_374 ec41470_5001_1_402) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_778 p d₃ ec41470_5001_1_125 (ec41470_5001_1_306 p) ec41470_5001_1_374 ec41470_5001_1_402 (ec41470_5001_1_771 p d₃ ec41470_5001_1_75 ec41470_5001_1_350 (nat_lit 18446744073709551616) (ec41470_5001_1_763 p d₃ (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 241785163922925834980558111001000)) (ec41470_5001_1_873 p d₃))) (ec41470_5001_1_759 p d₃ ec41470_5001_1_152 (ec41470_5001_1_306 p) (ec41470_5001_1_636 p) (ec41470_5001_1_859 p d₃))

private theorem ec41470_5001_1_950 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) ec41470_5001_1_641 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_581 ec41470_5001_1_641) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (k₁ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) ↦ ec41470_5001_1_777 p d₁ ec41470_5001_1_581 ec41470_5001_1_641 Bool.false Bool.true (ec41470_5001_1_944 p r P b d₁ k₁ p₁)

private theorem ec41470_5001_1_951 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_5001_1_307 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_413 ec41470_5001_1_218) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_817 p d₁ d₂ d₃ ec41470_5001_1_218 (ec41470_5001_1_307 p) (ec41470_5001_1_681 p d₁ d₂ d₃) (ec41470_5001_1_931 p d₁ d₂ d₃)

private theorem ec41470_5001_1_952 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (ec41470_5001_1_307 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_413 ec41470_5001_1_218) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_815 p d₁ d₂ d₃ ec41470_5001_1_218 (ec41470_5001_1_307 p) (ec41470_5001_1_681 p d₁ d₂ d₃) (ec41470_5001_1_931 p d₁ d₂ d₃)

private theorem ec41470_5001_1_953 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) ec41470_5001_1_218 (ec41470_5001_1_681 p d₁ d₂ d₃) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_814 p d₁ d₂ d₃ ec41470_5001_1_218 (ec41470_5001_1_307 p) (ec41470_5001_1_681 p d₁ d₂ d₃) (ec41470_5001_1_931 p d₁ d₂ d₃)

private theorem ec41470_5001_1_954 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (ec41470_5001_1_304 p) ec41470_5001_1_522 → @Eq Real (ec41470_5001_1_304 p) (ec41470_5001_1_73 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_506 ec41470_5001_1_522) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_822 p d₁ d₂ d₃ (ec41470_5001_1_73 p) (ec41470_5001_1_304 p) ec41470_5001_1_506 ec41470_5001_1_522 (ec41470_5001_1_947 p d₁ d₂ d₃)

private theorem ec41470_5001_1_955 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_5001_1_84 d₁) (ec41470_5001_1_83 d₂)) (Nat.add ec41470_5001_1_541 ec41470_5001_1_560) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_819 p d₁ d₂ d₃ (ec41470_5001_1_84 d₁) (ec41470_5001_1_83 d₂) ec41470_5001_1_541 ec41470_5001_1_560 (ec41470_5001_1_815 p d₁ d₂ d₃ ec41470_5001_1_330 (ec41470_5001_1_84 d₁) (ec41470_5001_1_753 p d₁ d₂ d₃) (ec41470_5001_1_872 p d₁ d₂ d₃)) (ec41470_5001_1_815 p d₁ d₂ d₃ ec41470_5001_1_367 (ec41470_5001_1_83 d₂) (ec41470_5001_1_802 p d₁ d₂ d₃) (ec41470_5001_1_856 p d₁ d₂ d₃))

private theorem ec41470_5001_1_956 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) ec41470_5001_1_110 ec41470_5001_1_442 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_5001_1_307 p) ec41470_5001_1_110) (Nat.add ec41470_5001_1_488 ec41470_5001_1_442) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_819 p d₁ d₂ d₃ (ec41470_5001_1_307 p) ec41470_5001_1_110 ec41470_5001_1_488 ec41470_5001_1_442 (ec41470_5001_1_952 p d₁ d₂ d₃)

private theorem ec41470_5001_1_957 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_593 p) (Nat.add ec41470_5001_1_179 ec41470_5001_1_262) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_5001_1_593 p) ec41470_5001_1_122 ec41470_5001_1_431 ec41470_5001_1_179 ec41470_5001_1_262 (ec41470_5001_1_598 p ec41470_5001_1_75 ec41470_5001_1_150 (nat_lit 5865) (ec41470_5001_1_592 p (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec41470_5001_1_739 p))) (ec41470_5001_1_597 p ec41470_5001_1_420 ec41470_5001_1_229 (nat_lit 256) (ec41470_5001_1_594 p ec41470_5001_1_45 ec41470_5001_1_420 (ec41470_5001_1_316 p) (ec41470_5001_1_591 p))) ec41470_5001_1_946

private theorem ec41470_5001_1_958 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (ec41470_5001_1_329 p) ec41470_5001_1_482 → @Eq Real (ec41470_5001_1_329 p) (ec41470_5001_1_307 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_491 ec41470_5001_1_482) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_822 p d₁ d₂ d₃ (ec41470_5001_1_307 p) (ec41470_5001_1_329 p) ec41470_5001_1_491 ec41470_5001_1_482 (ec41470_5001_1_951 p d₁ d₂ d₃)

private theorem ec41470_5001_1_959 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_5001_1_329 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_413 ec41470_5001_1_180) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_817 p d₁ d₂ d₃ ec41470_5001_1_180 (ec41470_5001_1_329 p) (ec41470_5001_1_668 p d₁ d₂ d₃) (ec41470_5001_1_953 p d₁ d₂ d₃)

private theorem ec41470_5001_1_960 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (ec41470_5001_1_329 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_413 ec41470_5001_1_180) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_815 p d₁ d₂ d₃ ec41470_5001_1_180 (ec41470_5001_1_329 p) (ec41470_5001_1_668 p d₁ d₂ d₃) (ec41470_5001_1_953 p d₁ d₂ d₃)

private theorem ec41470_5001_1_961 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) ec41470_5001_1_180 (ec41470_5001_1_668 p d₁ d₂ d₃) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_814 p d₁ d₂ d₃ ec41470_5001_1_180 (ec41470_5001_1_329 p) (ec41470_5001_1_668 p d₁ d₂ d₃) (ec41470_5001_1_953 p d₁ d₂ d₃)

private theorem ec41470_5001_1_962 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_593 p) ec41470_5001_1_365 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_593 p) (Nat.add ec41470_5001_1_356 ec41470_5001_1_365) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_5001_1_593 p) ec41470_5001_1_356 ec41470_5001_1_365 Bool.true Bool.false (ec41470_5001_1_957 p)

private theorem ec41470_5001_1_963 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), @LT.lt Real Real.instLT (ec41470_5001_1_345 p) (ec41470_5001_1_381 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_475 ec41470_5001_1_580) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_779 p d₁ (ec41470_5001_1_345 p) (ec41470_5001_1_381 p) ec41470_5001_1_475 ec41470_5001_1_580 (ec41470_5001_1_776 p d₁ (ec41470_5001_1_325 p) ec41470_5001_1_472 (nat_lit 65536) (ec41470_5001_1_762 p d₁ ec41470_5001_1_287 (ec41470_5001_1_325 p) (ec41470_5001_1_723 p d₁) (ec41470_5001_1_838 p d₁))) (ec41470_5001_1_899 p d₁)

private theorem ec41470_5001_1_964 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_475 ec41470_5001_1_580) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_963 p d₁ (ec41470_5001_1_422 p)

private theorem ec41470_5001_1_965 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_635 ec41470_5001_1_607) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_777 p d₁ ec41470_5001_1_635 ec41470_5001_1_607 Bool.false Bool.false (ec41470_5001_1_780 p d₁ ec41470_5001_1_623 Bool.false (nat_lit 327679999) (ec41470_5001_1_773 p d₁ (ec41470_5001_1_164 p) (ec41470_5001_1_325 p) ec41470_5001_1_483 ec41470_5001_1_471 (ec41470_5001_1_776 p d₁ (ec41470_5001_1_96 p) ec41470_5001_1_477 (nat_lit 10000) (ec41470_5001_1_762 p d₁ ec41470_5001_1_305 (ec41470_5001_1_96 p) (ec41470_5001_1_738 p d₁) (ec41470_5001_1_832 p d₁))) (ec41470_5001_1_764 p d₁ ec41470_5001_1_287 (ec41470_5001_1_325 p) (ec41470_5001_1_723 p d₁) (ec41470_5001_1_838 p d₁)) (ec41470_5001_1_265 p))) (ec41470_5001_1_780 p d₁ ec41470_5001_1_600 Bool.false (nat_lit 3276799999999) (ec41470_5001_1_788 p d₁ (ec41470_5001_1_333 p) (ec41470_5001_1_96 p) ec41470_5001_1_394 ec41470_5001_1_474 (ec41470_5001_1_762 p d₁ ec41470_5001_1_89 (ec41470_5001_1_333 p) (ec41470_5001_1_556 p) (ec41470_5001_1_860 p d₁)) (ec41470_5001_1_764 p d₁ ec41470_5001_1_305 (ec41470_5001_1_96 p) (ec41470_5001_1_738 p d₁) (ec41470_5001_1_832 p d₁)) (ec41470_5001_1_514 p)))

private theorem ec41470_5001_1_966 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_635 ec41470_5001_1_607) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_786 p d₂ ec41470_5001_1_635 ec41470_5001_1_607 Bool.false Bool.false (ec41470_5001_1_785 p d₂ ec41470_5001_1_623 Bool.false (nat_lit 327679999) (ec41470_5001_1_792 p d₂ (ec41470_5001_1_164 p) (ec41470_5001_1_325 p) ec41470_5001_1_483 ec41470_5001_1_471 (ec41470_5001_1_789 p d₂ (ec41470_5001_1_96 p) ec41470_5001_1_477 (nat_lit 10000) (ec41470_5001_1_768 p d₂ ec41470_5001_1_305 (ec41470_5001_1_96 p) (ec41470_5001_1_737 p d₂) (ec41470_5001_1_834 p d₂))) (ec41470_5001_1_755 p d₂ ec41470_5001_1_287 (ec41470_5001_1_325 p) (ec41470_5001_1_725 p d₂) (ec41470_5001_1_840 p d₂)) (ec41470_5001_1_265 p))) (ec41470_5001_1_785 p d₂ ec41470_5001_1_600 Bool.false (nat_lit 3276799999999) (ec41470_5001_1_782 p d₂ (ec41470_5001_1_333 p) (ec41470_5001_1_96 p) ec41470_5001_1_394 ec41470_5001_1_474 (ec41470_5001_1_768 p d₂ ec41470_5001_1_89 (ec41470_5001_1_333 p) (ec41470_5001_1_556 p) (ec41470_5001_1_861 p d₂)) (ec41470_5001_1_755 p d₂ ec41470_5001_1_305 (ec41470_5001_1_96 p) (ec41470_5001_1_737 p d₂) (ec41470_5001_1_834 p d₂)) (ec41470_5001_1_514 p)))

private theorem ec41470_5001_1_967 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (ec41470_5001_1_278 d₁ d₂) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_413 ec41470_5001_1_162) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_815 p d₁ d₂ d₃ ec41470_5001_1_162 (ec41470_5001_1_278 d₁ d₂) (ec41470_5001_1_637 p d₁ d₂ d₃) (ec41470_5001_1_961 p d₁ d₂ d₃)

private theorem ec41470_5001_1_968 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_5001_1_278 d₁ d₂)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_413 ec41470_5001_1_162) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_817 p d₁ d₂ d₃ ec41470_5001_1_162 (ec41470_5001_1_278 d₁ d₂) (ec41470_5001_1_637 p d₁ d₂ d₃) (ec41470_5001_1_961 p d₁ d₂ d₃)

private theorem ec41470_5001_1_969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) ec41470_5001_1_162 (ec41470_5001_1_637 p d₁ d₂ d₃) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_814 p d₁ d₂ d₃ ec41470_5001_1_162 (ec41470_5001_1_278 d₁ d₂) (ec41470_5001_1_637 p d₁ d₂ d₃) (ec41470_5001_1_961 p d₁ d₂ d₃)

private theorem ec41470_5001_1_970 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (ec41470_5001_1_42 p) ec41470_5001_1_495 → @LE.le Real Real.instLE (ec41470_5001_1_329 p) (ec41470_5001_1_42 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_485 ec41470_5001_1_495) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_823 p d₁ d₂ d₃ (ec41470_5001_1_329 p) (ec41470_5001_1_42 p) ec41470_5001_1_485 ec41470_5001_1_495 (ec41470_5001_1_959 p d₁ d₂ d₃)

private theorem ec41470_5001_1_971 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.mul (Nat.succ (nat_lit 4999)) ec41470_5001_1_659) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_780 p d₁ ec41470_5001_1_659 Bool.true (nat_lit 4999) (ec41470_5001_1_964 p d₁)

private theorem ec41470_5001_1_972 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), @LE.le Real Real.instLE (ec41470_5001_1_304 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_5001_1_127 d₂) ec41470_5001_1_315) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_388 ec41470_5001_1_609) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_782 p d₂ (ec41470_5001_1_304 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_5001_1_127 d₂) ec41470_5001_1_315) ec41470_5001_1_388 ec41470_5001_1_609 (ec41470_5001_1_768 p d₂ ec41470_5001_1_54 (ec41470_5001_1_304 p) (ec41470_5001_1_415 p) (ec41470_5001_1_865 p d₂)) (ec41470_5001_1_774 p d₂ (ec41470_5001_1_127 d₂) ec41470_5001_1_315 ec41470_5001_1_453 ec41470_5001_1_438 (ec41470_5001_1_755 p d₂ ec41470_5001_1_273 (ec41470_5001_1_127 d₂) (ec41470_5001_1_716 p) (ec41470_5001_1_845 p d₂)) (ec41470_5001_1_775 p d₂ ec41470_5001_1_301 ec41470_5001_1_424 (nat_lit 2) (ec41470_5001_1_755 p d₂ ec41470_5001_1_240 ec41470_5001_1_301 (ec41470_5001_1_686 p) (ec41470_5001_1_851 p d₂))))

private theorem ec41470_5001_1_973 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), @LT.lt Real Real.instLT (ec41470_5001_1_345 p) (ec41470_5001_1_381 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_475 ec41470_5001_1_571) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_772 p d₂ (ec41470_5001_1_345 p) (ec41470_5001_1_381 p) ec41470_5001_1_475 ec41470_5001_1_571 (ec41470_5001_1_789 p d₂ (ec41470_5001_1_325 p) ec41470_5001_1_472 (nat_lit 65536) (ec41470_5001_1_768 p d₂ ec41470_5001_1_287 (ec41470_5001_1_325 p) (ec41470_5001_1_725 p d₂) (ec41470_5001_1_840 p d₂))) (ec41470_5001_1_918 p d₂)

private theorem ec41470_5001_1_974 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_475 ec41470_5001_1_571) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_973 p d₂ (ec41470_5001_1_422 p)

private theorem ec41470_5001_1_975 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (Nat.add (Nat.add ec41470_5001_1_796 ec41470_5001_1_806) (Nat.mul (Nat.succ n) (Nat.add ec41470_5001_1_388 (Nat.add ec41470_5001_1_471 ec41470_5001_1_438))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃)) (Nat.add ec41470_5001_1_796 ec41470_5001_1_806) Bool.true → @LT.lt Real Real.instLT (ec41470_5001_1_389 d₃) (ec41470_5001_1_304 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_348 (ec41470_5001_1_751 p d₃) (Nat.add ec41470_5001_1_796 ec41470_5001_1_806) (ec41470_5001_1_389 d₃) (ec41470_5001_1_304 p) (Nat.add ec41470_5001_1_471 ec41470_5001_1_438) ec41470_5001_1_388 (ec41470_5001_1_790 p d₃ (ec41470_5001_1_114 d₃) ec41470_5001_1_315 ec41470_5001_1_471 ec41470_5001_1_438 (ec41470_5001_1_759 p d₃ ec41470_5001_1_287 (ec41470_5001_1_114 d₃) (ec41470_5001_1_732 p) (ec41470_5001_1_839 p d₃)) (ec41470_5001_1_783 p d₃ ec41470_5001_1_301 ec41470_5001_1_424 (nat_lit 2) (ec41470_5001_1_759 p d₃ ec41470_5001_1_240 ec41470_5001_1_301 (ec41470_5001_1_686 p) (ec41470_5001_1_852 p d₃)))) (ec41470_5001_1_763 p d₃ ec41470_5001_1_54 (ec41470_5001_1_304 p) (ec41470_5001_1_415 p) (ec41470_5001_1_866 p d₃))

private theorem ec41470_5001_1_976 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (Nat.add (Nat.add ec41470_5001_1_796 ec41470_5001_1_806) (Nat.mul (Nat.succ (nat_lit 49)) (Nat.add ec41470_5001_1_388 (Nat.add ec41470_5001_1_471 ec41470_5001_1_438))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃)) (Nat.add ec41470_5001_1_796 ec41470_5001_1_806) Bool.true → @LT.lt Real Real.instLT (ec41470_5001_1_389 d₃) (ec41470_5001_1_304 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_975 p d₃ (nat_lit 49)

private theorem ec41470_5001_1_977 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_751 p d₃)) (Nat.add ec41470_5001_1_796 ec41470_5001_1_806) Bool.true → @LT.lt Real Real.instLT (ec41470_5001_1_389 d₃) (ec41470_5001_1_304 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_976 p d₃ ((by decide +kernel))

private theorem ec41470_5001_1_978 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_625 ec41470_5001_1_607) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_784 p d₃ ec41470_5001_1_625 ec41470_5001_1_607 Bool.false Bool.false (ec41470_5001_1_793 p d₃ ec41470_5001_1_621 Bool.false (nat_lit 327679999) (ec41470_5001_1_791 p d₃ (ec41470_5001_1_164 p) (ec41470_5001_1_325 p) ec41470_5001_1_483 ec41470_5001_1_453 (ec41470_5001_1_771 p d₃ (ec41470_5001_1_96 p) ec41470_5001_1_477 (nat_lit 10000) (ec41470_5001_1_763 p d₃ ec41470_5001_1_305 (ec41470_5001_1_96 p) (ec41470_5001_1_736 p d₃) (ec41470_5001_1_831 p d₃))) (ec41470_5001_1_759 p d₃ ec41470_5001_1_273 (ec41470_5001_1_325 p) (ec41470_5001_1_716 p) (ec41470_5001_1_844 p d₃)) (ec41470_5001_1_265 p))) (ec41470_5001_1_793 p d₃ ec41470_5001_1_600 Bool.false (nat_lit 3276799999999) (ec41470_5001_1_770 p d₃ (ec41470_5001_1_333 p) (ec41470_5001_1_96 p) ec41470_5001_1_394 ec41470_5001_1_474 (ec41470_5001_1_763 p d₃ ec41470_5001_1_89 (ec41470_5001_1_333 p) (ec41470_5001_1_556 p) (ec41470_5001_1_862 p d₃)) (ec41470_5001_1_759 p d₃ ec41470_5001_1_305 (ec41470_5001_1_96 p) (ec41470_5001_1_736 p d₃) (ec41470_5001_1_831 p d₃)) (ec41470_5001_1_514 p)))

private theorem ec41470_5001_1_979 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) ec41470_5001_1_563 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_664 ec41470_5001_1_563) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_777 p d₁ ec41470_5001_1_664 ec41470_5001_1_563 Bool.true Bool.true (ec41470_5001_1_971 p d₁)

private theorem ec41470_5001_1_980 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.mul (Nat.succ (nat_lit 4999)) ec41470_5001_1_656) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_785 p d₂ ec41470_5001_1_656 Bool.true (nat_lit 4999) (ec41470_5001_1_974 p d₂)

private theorem ec41470_5001_1_981 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @Eq Real (ec41470_5001_1_328 d₁ d₂ d₃) (ec41470_5001_1_364 d₁ d₂ d₃) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_572 ec41470_5001_1_503) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_825 p d₁ d₂ d₃ (ec41470_5001_1_328 d₁ d₂ d₃) (ec41470_5001_1_364 d₁ d₂ d₃) ec41470_5001_1_572 ec41470_5001_1_503 (ec41470_5001_1_817 p d₁ d₂ d₃ ec41470_5001_1_397 (ec41470_5001_1_328 d₁ d₂ d₃) (ec41470_5001_1_807 p d₁ d₂ d₃) (ec41470_5001_1_842 p d₁ d₂ d₃)) (ec41470_5001_1_916 p d₁ d₂ d₃)

private theorem ec41470_5001_1_982 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_5001_1_306 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_413 ec41470_5001_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_817 p d₁ d₂ d₃ ec41470_5001_1_105 (ec41470_5001_1_306 p) (ec41470_5001_1_567 p d₁ d₂ d₃) (ec41470_5001_1_969 p d₁ d₂ d₃)

private theorem ec41470_5001_1_983 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) ec41470_5001_1_105 (ec41470_5001_1_567 p d₁ d₂ d₃) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_814 p d₁ d₂ d₃ ec41470_5001_1_105 (ec41470_5001_1_306 p) (ec41470_5001_1_567 p d₁ d₂ d₃) (ec41470_5001_1_969 p d₁ d₂ d₃)

private theorem ec41470_5001_1_984 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (ec41470_5001_1_306 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_413 ec41470_5001_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_815 p d₁ d₂ d₃ ec41470_5001_1_105 (ec41470_5001_1_306 p) (ec41470_5001_1_567 p d₁ d₂ d₃) (ec41470_5001_1_969 p d₁ d₂ d₃)

private theorem ec41470_5001_1_985 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), @LT.lt Real Real.instLT (ec41470_5001_1_345 p) (ec41470_5001_1_381 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_469 ec41470_5001_1_571) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_778 p d₃ (ec41470_5001_1_345 p) (ec41470_5001_1_381 p) ec41470_5001_1_469 ec41470_5001_1_571 (ec41470_5001_1_771 p d₃ (ec41470_5001_1_325 p) ec41470_5001_1_455 (nat_lit 65536) (ec41470_5001_1_763 p d₃ ec41470_5001_1_273 (ec41470_5001_1_325 p) (ec41470_5001_1_716 p) (ec41470_5001_1_844 p d₃))) (ec41470_5001_1_921 p d₃)

private theorem ec41470_5001_1_986 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_469 ec41470_5001_1_571) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_985 p d₃ (ec41470_5001_1_422 p)

private theorem ec41470_5001_1_987 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_5001_1_84 d₁) (ec41470_5001_1_83 d₂)) ec41470_5001_1_670 → @Eq Real (ec41470_5001_1_278 d₁ d₂) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_5001_1_84 d₁) (ec41470_5001_1_83 d₂)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_476 ec41470_5001_1_670) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_825 p d₁ d₂ d₃ (ec41470_5001_1_278 d₁ d₂) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_5001_1_84 d₁) (ec41470_5001_1_83 d₂)) ec41470_5001_1_476 ec41470_5001_1_670 (ec41470_5001_1_968 p d₁ d₂ d₃)

private theorem ec41470_5001_1_988 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_572 ec41470_5001_1_503) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_981 p d₁ d₂ d₃ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_5001_1_310 d₁ d₂ d₃) (ec41470_5001_1_342 d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec41470_5001_1_41 d₃) (ec41470_5001_1_215 d₁ d₂) (ec41470_5001_1_249 d₁ d₂) (ec41470_5001_1_310 d₁ d₂ d₃) (ec41470_5001_1_342 d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_q842 (ec41470_5001_1_198 d₃ (ec41470_5001_1_215 d₁ d₂)) (ec41470_5001_1_310 d₁ d₂ d₃) (ec41470_5001_1_409 d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec41470_5001_1_41 d₃) (ec41470_5001_1_215 d₁ d₂) (ec41470_5001_1_266 d₃) (ec41470_5001_1_338 d₁ d₂) (ec41470_5001_1_409 d₁ d₂ d₃) (ec41470_5001_1_64 d₃) (ec41470_5001_1_231 d₁ d₂) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec41470_5001_1_41 d₃) ec41470_5001_1_75 (ec41470_5001_1_338 d₁ d₂) (ec41470_5001_1_338 d₁ d₂) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec41470_5001_1_338 d₁ d₂)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec41470_5001_1_215 d₁ d₂) (ec41470_5001_1_41 d₃) (ec41470_5001_1_338 d₁ d₂) (ec41470_5001_1_266 d₃) (ec41470_5001_1_409 d₁ d₂ d₃) (ec41470_5001_1_231 d₁ d₂) (ec41470_5001_1_64 d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec41470_5001_1_41 d₃) (ec41470_5001_1_338 d₁ d₂) ec41470_5001_1_75 (ec41470_5001_1_338 d₁ d₂) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_q842 (ec41470_5001_1_338 d₁ d₂))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec41470_5001_1_342 d₁ d₂ d₃)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul_q842 d₁ d₂)))

private theorem ec41470_5001_1_989 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.mul (Nat.succ (nat_lit 4999)) ec41470_5001_1_652) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_793 p d₃ ec41470_5001_1_652 Bool.true (nat_lit 4999) (ec41470_5001_1_986 p d₃)

private theorem ec41470_5001_1_990 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (ec41470_5001_1_333 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_413 ec41470_5001_1_62) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_815 p d₁ d₂ d₃ ec41470_5001_1_62 (ec41470_5001_1_333 p) (ec41470_5001_1_419 d₁ d₂ d₃) (ec41470_5001_1_983 p d₁ d₂ d₃)

private theorem ec41470_5001_1_991 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) ec41470_5001_1_62 (ec41470_5001_1_419 d₁ d₂ d₃) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_814 p d₁ d₂ d₃ ec41470_5001_1_62 (ec41470_5001_1_333 p) (ec41470_5001_1_419 d₁ d₂ d₃) (ec41470_5001_1_983 p d₁ d₂ d₃)

private theorem ec41470_5001_1_992 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_5001_1_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_413 ec41470_5001_1_62) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_817 p d₁ d₂ d₃ ec41470_5001_1_62 (ec41470_5001_1_333 p) (ec41470_5001_1_419 d₁ d₂ d₃) (ec41470_5001_1_983 p d₁ d₂ d₃)

private theorem ec41470_5001_1_993 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (ec41470_5001_1_333 p) ec41470_5001_1_454 → @Eq Real (ec41470_5001_1_333 p) (ec41470_5001_1_306 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_470 ec41470_5001_1_454) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_822 p d₁ d₂ d₃ (ec41470_5001_1_306 p) (ec41470_5001_1_333 p) ec41470_5001_1_470 ec41470_5001_1_454 (ec41470_5001_1_982 p d₁ d₂ d₃)

private theorem ec41470_5001_1_994 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_593 p) (Nat.add ec41470_5001_1_356 ec41470_5001_1_365) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_5001_1_962 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_5001_1_593 p) ec41470_5001_1_335 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_5001_1_593 p) ec41470_5001_1_420 (ec41470_5001_1_92 p) ec41470_5001_1_223 ec41470_5001_1_186 (ec41470_5001_1_592 p ec41470_5001_1_45 ec41470_5001_1_420 (ec41470_5001_1_316 p) (ec41470_5001_1_591 p)) (ec41470_5001_1_594 p ec41470_5001_1_16 (ec41470_5001_1_92 p) ec41470_5001_1_183 (ec41470_5001_1_708 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec41470_5001_1_407 (ec41470_5001_1_58 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec41470_5001_1_837)))

private theorem ec41470_5001_1_995 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (Nat.add (Nat.add ec41470_5001_1_795 ec41470_5001_1_808) (Nat.mul (Nat.succ n) (Nat.add ec41470_5001_1_388 (ec41470_5001_1_450 ec41470_5001_1_438))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁)) (Nat.add ec41470_5001_1_795 ec41470_5001_1_808) Bool.true → @LT.lt Real Real.instLT (ec41470_5001_1_391 d₁) (ec41470_5001_1_304 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_892 p d₁ (ec41470_5001_1_762 p d₁ ec41470_5001_1_54 (ec41470_5001_1_304 p) (ec41470_5001_1_415 p) (ec41470_5001_1_864 p d₁))

private theorem ec41470_5001_1_996 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (Nat.add (Nat.add ec41470_5001_1_795 ec41470_5001_1_808) (Nat.mul (Nat.succ (nat_lit 49)) (Nat.add ec41470_5001_1_388 (ec41470_5001_1_450 ec41470_5001_1_438))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁)) (Nat.add ec41470_5001_1_795 ec41470_5001_1_808) Bool.true → @LT.lt Real Real.instLT (ec41470_5001_1_391 d₁) (ec41470_5001_1_304 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_995 p d₁ (nat_lit 49)

private theorem ec41470_5001_1_997 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_749 p d₁)) (Nat.add ec41470_5001_1_795 ec41470_5001_1_808) Bool.true → @LT.lt Real Real.instLT (ec41470_5001_1_391 d₁) (ec41470_5001_1_304 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_996 p d₁ ((by decide +kernel))

private theorem ec41470_5001_1_998 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) ec41470_5001_1_563 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_658 ec41470_5001_1_563) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_784 p d₃ ec41470_5001_1_658 ec41470_5001_1_563 Bool.true Bool.true (ec41470_5001_1_989 p d₃)

private theorem ec41470_5001_1_999 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.mul (Nat.succ (nat_lit 3)) ec41470_5001_1_667) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_826 p d₁ d₂ d₃ ec41470_5001_1_667 Bool.false (nat_lit 3) (ec41470_5001_1_988 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1000 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_5001_1_308 d₁ d₂ d₃)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_413 ec41470_5001_1_17) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_817 p d₁ d₂ d₃ ec41470_5001_1_17 (ec41470_5001_1_308 d₁ d₂ d₃) ec41470_5001_1_208 (ec41470_5001_1_991 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1001 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃) ec41470_5001_1_17 ec41470_5001_1_208 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_814 p d₁ d₂ d₃ ec41470_5001_1_17 (ec41470_5001_1_308 d₁ d₂ d₃) ec41470_5001_1_208 (ec41470_5001_1_991 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1002 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (ec41470_5001_1_308 d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_413 ec41470_5001_1_17) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_815 p d₁ d₂ d₃ ec41470_5001_1_17 (ec41470_5001_1_308 d₁ d₂ d₃) ec41470_5001_1_208 (ec41470_5001_1_991 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1003 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (ec41470_5001_1_96 p) ec41470_5001_1_540 → @LE.le Real Real.instLE (ec41470_5001_1_333 p) (ec41470_5001_1_96 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_452 ec41470_5001_1_540) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_823 p d₁ d₂ d₃ (ec41470_5001_1_333 p) (ec41470_5001_1_96 p) ec41470_5001_1_452 ec41470_5001_1_540 (ec41470_5001_1_992 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1004 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_5001_1_122 (ec41470_5001_1_165 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_5001_1_154 (ec41470_5001_1_562 p) (Nat.add ec41470_5001_1_356 ec41470_5001_1_365) ec41470_5001_1_122 (ec41470_5001_1_165 p) ec41470_5001_1_195 (Nat.mul (nat_lit 256) ec41470_5001_1_191) (ec41470_5001_1_597 p ec41470_5001_1_75 ec41470_5001_1_138 (nat_lit 5865) (ec41470_5001_1_594 p (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec41470_5001_1_739 p))) (ec41470_5001_1_598 p (ec41470_5001_1_92 p) ec41470_5001_1_191 (nat_lit 256) (ec41470_5001_1_592 p ec41470_5001_1_16 (ec41470_5001_1_92 p) ec41470_5001_1_183 (ec41470_5001_1_708 p))) (nat_lit 0) ((by decide +kernel)) (ec41470_5001_1_994 p)

private theorem ec41470_5001_1_1005 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) ec41470_5001_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_5001_1_413 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_815 p d₁ d₂ d₃ (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3802951800684688205108605523539263612)) (ec41470_5001_1_1001 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1006 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802951800684688205108605523539263612) ec41470_5001_1_413 (ec41470_5001_1_812 p d₁ d₂ d₃)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_5001_1_75) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_5001_1_413 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_817 p d₁ d₂ d₃ (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3802951800684688205108605523539263612)) (ec41470_5001_1_1001 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1007 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) ec41470_5001_1_110 ec41470_5001_1_442 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_5001_1_308 d₁ d₂ d₃) ec41470_5001_1_110) (Nat.add ec41470_5001_1_436 ec41470_5001_1_442) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_819 p d₁ d₂ d₃ (ec41470_5001_1_308 d₁ d₂ d₃) ec41470_5001_1_110 ec41470_5001_1_436 ec41470_5001_1_442 (ec41470_5001_1_1002 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1008 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) ec41470_5001_1_644 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_669 ec41470_5001_1_644) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_821 p d₁ d₂ d₃ ec41470_5001_1_669 ec41470_5001_1_644 Bool.false Bool.false (ec41470_5001_1_999 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1009 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (ec41470_5001_1_328 d₁ d₂ d₃) ec41470_5001_1_568 → @Eq Real (ec41470_5001_1_308 d₁ d₂ d₃) (ec41470_5001_1_328 d₁ d₂ d₃) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_439 ec41470_5001_1_568) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_825 p d₁ d₂ d₃ (ec41470_5001_1_308 d₁ d₂ d₃) (ec41470_5001_1_328 d₁ d₂ d₃) ec41470_5001_1_439 ec41470_5001_1_568 (ec41470_5001_1_1000 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1010 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @LT.lt Real Real.instLT (ec41470_5001_1_304 p) (ec41470_5001_1_326 d₁ d₂ d₃) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_524 ec41470_5001_1_557) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_909 p d₁ d₂ d₃ (ec41470_5001_1_815 p d₁ d₂ d₃ ec41470_5001_1_354 (ec41470_5001_1_326 d₁ d₂ d₃) (ec41470_5001_1_798 p d₁ d₂ d₃) (ec41470_5001_1_863 p d₁ d₂ d₃))

private theorem ec41470_5001_1_1011 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_548 p) (Nat.add ec41470_5001_1_194 ec41470_5001_1_252) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_5001_1_548 p) ec41470_5001_1_122 (ec41470_5001_1_165 p) ec41470_5001_1_194 ec41470_5001_1_252 (ec41470_5001_1_551 p ec41470_5001_1_75 ec41470_5001_1_163 (nat_lit 5865) (ec41470_5001_1_547 p (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec41470_5001_1_728 p))) (ec41470_5001_1_550 p (ec41470_5001_1_92 p) ec41470_5001_1_219 (nat_lit 256) (ec41470_5001_1_545 p ec41470_5001_1_55 (ec41470_5001_1_92 p) (ec41470_5001_1_428 p) (ec41470_5001_1_546 p))) (ec41470_5001_1_1004 p)

private theorem ec41470_5001_1_1012 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_548 p) (Nat.mul (Nat.succ (nat_lit 299)) ec41470_5001_1_353) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_5001_1_549 p ec41470_5001_1_353 Bool.true (nat_lit 299) (ec41470_5001_1_1011 p)

private theorem ec41470_5001_1_1013 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_548 p) ec41470_5001_1_378 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_548 p) (Nat.add ec41470_5001_1_380 ec41470_5001_1_378) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_5001_1_548 p) ec41470_5001_1_380 ec41470_5001_1_378 Bool.true Bool.false (ec41470_5001_1_1012 p)

private theorem ec41470_5001_1_1014 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec41470_5001_1_75)) (Nat.mul (nat_lit 18446744073709551616) ec41470_5001_1_423) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_820 p d₁ d₂ d₃ ec41470_5001_1_75 ec41470_5001_1_423 (nat_lit 18446744073709551616) (ec41470_5001_1_1006 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1015 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_5001_1_75) (Nat.mul (nat_lit 1048576) ec41470_5001_1_425) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_5001_1_818 p d₁ d₂ d₃) ec41470_5001_1_75 ec41470_5001_1_425 (nat_lit 1048576) (ec41470_5001_1_1005 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1016 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_608 ec41470_5001_1_606) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_879 p d₁ (ec41470_5001_1_780 p d₁ ec41470_5001_1_601 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_5001_1_760 p d₁) (ec41470_5001_1_299 p) (ec41470_5001_1_78 p) ec41470_5001_1_366 ec41470_5001_1_490 (ec41470_5001_1_762 p d₁ ec41470_5001_1_20 (ec41470_5001_1_299 p) ec41470_5001_1_188 (ec41470_5001_1_867 p d₁)) (ec41470_5001_1_787 p d₁ (ec41470_5001_1_42 p) ec41470_5001_1_481 (nat_lit 1100) (ec41470_5001_1_833 p d₁)) (ec41470_5001_1_246 p)))

private theorem ec41470_5001_1_1017 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_603 ec41470_5001_1_606) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_888 p d₂ (ec41470_5001_1_785 p d₂ ec41470_5001_1_601 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_5001_1_757 p d₂) (ec41470_5001_1_299 p) (ec41470_5001_1_78 p) ec41470_5001_1_366 ec41470_5001_1_490 (ec41470_5001_1_768 p d₂ ec41470_5001_1_20 (ec41470_5001_1_299 p) ec41470_5001_1_188 (ec41470_5001_1_868 p d₂)) (ec41470_5001_1_775 p d₂ (ec41470_5001_1_42 p) ec41470_5001_1_481 (nat_lit 1100) (ec41470_5001_1_830 p d₂)) (ec41470_5001_1_246 p)))

private theorem ec41470_5001_1_1018 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_5001_1_75 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add (nat_lit 0) ec41470_5001_1_425) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_824 p d₁ d₂ d₃ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_5001_1_75 (nat_lit 0) ec41470_5001_1_425 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_5001_1_818 p d₁ d₂ d₃)) (ec41470_5001_1_1005 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1019 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add (nat_lit 0) ec41470_5001_1_425) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_1018 p d₁ d₂ d₃ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec41470_5001_1_1020 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_603 ec41470_5001_1_606) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_889 p d₃ (ec41470_5001_1_793 p d₃ ec41470_5001_1_601 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_5001_1_766 p d₃) (ec41470_5001_1_299 p) (ec41470_5001_1_78 p) ec41470_5001_1_366 ec41470_5001_1_490 (ec41470_5001_1_763 p d₃ ec41470_5001_1_20 (ec41470_5001_1_299 p) ec41470_5001_1_188 (ec41470_5001_1_869 p d₃)) (ec41470_5001_1_783 p d₃ (ec41470_5001_1_42 p) ec41470_5001_1_481 (nat_lit 1100) (ec41470_5001_1_829 p d₃)) (ec41470_5001_1_246 p)))

private theorem ec41470_5001_1_1021 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_548 p) (Nat.add ec41470_5001_1_380 ec41470_5001_1_378) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_5001_1_1013 p (ec41470_5001_1_549 p ec41470_5001_1_358 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_5001_1_548 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec41470_5001_1_92 p)) (ec41470_5001_1_324 p) ec41470_5001_1_259 ec41470_5001_1_184 (ec41470_5001_1_551 p (ec41470_5001_1_92 p) ec41470_5001_1_235 (nat_lit 300) (ec41470_5001_1_547 p ec41470_5001_1_55 (ec41470_5001_1_92 p) (ec41470_5001_1_428 p) (ec41470_5001_1_546 p))) (ec41470_5001_1_545 p ec41470_5001_1_12 (ec41470_5001_1_324 p) ec41470_5001_1_177 (ec41470_5001_1_692 p)) (ec41470_5001_1_263 p).2.1))

private theorem ec41470_5001_1_1022 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (ec41470_5001_1_306 p) ec41470_5001_1_464 → @LT.lt Real Real.instLT ec41470_5001_1_125 (ec41470_5001_1_306 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_443 ec41470_5001_1_464) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_824 p d₁ d₂ d₃ ec41470_5001_1_125 (ec41470_5001_1_306 p) ec41470_5001_1_443 ec41470_5001_1_464 (ec41470_5001_1_1014 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1023 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.mul (Nat.succ (nat_lit 950737950171172051122444940658868223)) ec41470_5001_1_434) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_826 p d₁ d₂ d₃ ec41470_5001_1_434 Bool.true (nat_lit 950737950171172051122444940658868223) (ec41470_5001_1_1019 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1024 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @LT.lt Real Real.instLT (ec41470_5001_1_289 p) (ec41470_5001_1_308 d₁ d₂ d₃) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_577 ec41470_5001_1_436) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_824 p d₁ d₂ d₃ (ec41470_5001_1_289 p) (ec41470_5001_1_308 d₁ d₂ d₃) ec41470_5001_1_577 ec41470_5001_1_436 (ec41470_5001_1_817 p d₁ d₂ d₃ ec41470_5001_1_405 (ec41470_5001_1_289 p) (ec41470_5001_1_810 p d₁ d₂ d₃) (ec41470_5001_1_816 p d₁ d₂ d₃)) (ec41470_5001_1_1002 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1025 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @Eq Real (ec41470_5001_1_325 p) (ec41470_5001_1_164 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_544 ec41470_5001_1_537) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_891 p d₁ d₂ d₃ (ec41470_5001_1_887 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1026 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_544 ec41470_5001_1_537) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_1025 p d₁ d₂ d₃ (ec41470_5001_1_265 p)

private theorem ec41470_5001_1_1027 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_5001_1_81 d₃) (ec41470_5001_1_278 d₁ d₂)) (Nat.add ec41470_5001_1_565 ec41470_5001_1_473) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_819 p d₁ d₂ d₃ (ec41470_5001_1_81 d₃) (ec41470_5001_1_278 d₁ d₂) ec41470_5001_1_565 ec41470_5001_1_473 (ec41470_5001_1_815 p d₁ d₂ d₃ ec41470_5001_1_383 (ec41470_5001_1_81 d₃) (ec41470_5001_1_803 p d₁ d₂ d₃) (ec41470_5001_1_849 p d₁ d₂ d₃)) (ec41470_5001_1_967 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1028 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_5001_1_111 (ec41470_5001_1_341 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec41470_5001_1_103 (ec41470_5001_1_497 p) (Nat.add ec41470_5001_1_380 ec41470_5001_1_378) ec41470_5001_1_111 (ec41470_5001_1_341 p) (Nat.mul (nat_lit 439875) ec41470_5001_1_147) (Nat.mul (nat_lit 64) ec41470_5001_1_193) (ec41470_5001_1_550 p ec41470_5001_1_75 ec41470_5001_1_147 (nat_lit 439875) (ec41470_5001_1_545 p (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec41470_5001_1_728 p))) (ec41470_5001_1_551 p (ec41470_5001_1_324 p) ec41470_5001_1_193 (nat_lit 64) (ec41470_5001_1_547 p ec41470_5001_1_12 (ec41470_5001_1_324 p) ec41470_5001_1_177 (ec41470_5001_1_692 p))) (nat_lit 3) ((by decide +kernel)) (ec41470_5001_1_1021 p)

private theorem ec41470_5001_1_1029 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) ec41470_5001_1_655 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_462 ec41470_5001_1_655) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_821 p d₁ d₂ d₃ ec41470_5001_1_462 ec41470_5001_1_655 Bool.true Bool.true (ec41470_5001_1_1023 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1030 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.mul (Nat.succ (nat_lit 5153960755199)) ec41470_5001_1_662) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_826 p d₁ d₂ d₃ ec41470_5001_1_662 Bool.false (nat_lit 5153960755199) (ec41470_5001_1_1026 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1031 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @Eq Real (ec41470_5001_1_308 d₁ d₂ d₃) (ec41470_5001_1_328 d₁ d₂ d₃) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_439 ec41470_5001_1_568) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_1009 p d₁ d₂ d₃ (ec41470_5001_1_815 p d₁ d₂ d₃ ec41470_5001_1_397 (ec41470_5001_1_328 d₁ d₂ d₃) (ec41470_5001_1_807 p d₁ d₂ d₃) (ec41470_5001_1_842 p d₁ d₂ d₃))

private theorem ec41470_5001_1_1032 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_439 ec41470_5001_1_568) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_1031 p d₁ d₂ d₃ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_5001_1_292 d₁ d₂ d₃) (ec41470_5001_1_310 d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul_q842 (ec41470_5001_1_141 d₁ d₂) d₃))

private theorem ec41470_5001_1_1033 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_393 ec41470_5001_1_570) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_777 p d₁ ec41470_5001_1_393 ec41470_5001_1_570 Bool.true Bool.true (ec41470_5001_1_780 p d₁ ec41470_5001_1_373 Bool.true (nat_lit 60446290980731458735303557119929) (ec41470_5001_1_779 p d₁ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_5001_1_75 (nat_lit 0) ec41470_5001_1_359 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_5001_1_760 p d₁)) (ec41470_5001_1_874 p d₁) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec41470_5001_1_935 p d₁)

private theorem ec41470_5001_1_1034 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_393 ec41470_5001_1_570) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_786 p d₂ ec41470_5001_1_393 ec41470_5001_1_570 Bool.true Bool.true (ec41470_5001_1_785 p d₂ ec41470_5001_1_373 Bool.true (nat_lit 60446290980731458735303557119929) (ec41470_5001_1_772 p d₂ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_5001_1_75 (nat_lit 0) ec41470_5001_1_359 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_5001_1_757 p d₂)) (ec41470_5001_1_875 p d₂) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec41470_5001_1_937 p d₂)

private theorem ec41470_5001_1_1035 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_393 ec41470_5001_1_570) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_784 p d₃ ec41470_5001_1_393 ec41470_5001_1_570 Bool.true Bool.true (ec41470_5001_1_793 p d₃ ec41470_5001_1_373 Bool.true (nat_lit 60446290980731458735303557119929) (ec41470_5001_1_778 p d₃ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_5001_1_75 (nat_lit 0) ec41470_5001_1_359 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_5001_1_766 p d₃)) (ec41470_5001_1_876 p d₃) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec41470_5001_1_940 p d₃)

private theorem ec41470_5001_1_1036 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_624 p) (Nat.add ec41470_5001_1_232 ec41470_5001_1_275) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_5001_1_631 p ec41470_5001_1_111 (ec41470_5001_1_341 p) ec41470_5001_1_232 ec41470_5001_1_275 (ec41470_5001_1_630 p ec41470_5001_1_75 ec41470_5001_1_182 (nat_lit 439875) (ec41470_5001_1_628 p (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec41470_5001_1_804 p))) (ec41470_5001_1_633 p (ec41470_5001_1_324 p) ec41470_5001_1_257 (nat_lit 64) (ec41470_5001_1_626 p ec41470_5001_1_56 (ec41470_5001_1_324 p) ec41470_5001_1_327 (ec41470_5001_1_726 p))) (ec41470_5001_1_1028 p)

private theorem ec41470_5001_1_1037 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_624 p) (Nat.mul (Nat.succ (nat_lit 9)) ec41470_5001_1_384) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_5001_1_632 p ec41470_5001_1_384 Bool.true (nat_lit 9) (ec41470_5001_1_1036 p)

private theorem ec41470_5001_1_1038 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_624 p) ec41470_5001_1_264 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_624 p) (Nat.add ec41470_5001_1_400 ec41470_5001_1_264) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_5001_1_634 p ec41470_5001_1_400 ec41470_5001_1_264 Bool.true Bool.true (ec41470_5001_1_1037 p)

private theorem ec41470_5001_1_1039 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) ec41470_5001_1_713 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_666 ec41470_5001_1_713) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_821 p d₁ d₂ d₃ ec41470_5001_1_666 ec41470_5001_1_713 Bool.false Bool.false (ec41470_5001_1_1030 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1040 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.mul (Nat.succ (nat_lit 3)) ec41470_5001_1_647) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_826 p d₁ d₂ d₃ ec41470_5001_1_647 Bool.false (nat_lit 3) (ec41470_5001_1_1032 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1041 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_624 p) (Nat.add ec41470_5001_1_400 ec41470_5001_1_264) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_5001_1_1038 p (ec41470_5001_1_632 p ec41470_5001_1_217 Bool.true (nat_lit 4370077) (ec41470_5001_1_631 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_5001_1_75 (nat_lit 0) ec41470_5001_1_210 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_5001_1_624 p)) (ec41470_5001_1_811 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec41470_5001_1_1042 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_617 ec41470_5001_1_660) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_786 p d₂ ec41470_5001_1_617 ec41470_5001_1_660 Bool.false Bool.true (ec41470_5001_1_785 p d₂ ec41470_5001_1_614 Bool.false (nat_lit 4999) (ec41470_5001_1_782 p d₂ (ec41470_5001_1_329 p) (ec41470_5001_1_42 p) ec41470_5001_1_417 ec41470_5001_1_481 (ec41470_5001_1_768 p d₂ ec41470_5001_1_201 (ec41470_5001_1_329 p) (ec41470_5001_1_671 p) (ec41470_5001_1_854 p d₂)) (ec41470_5001_1_830 p d₂) (ec41470_5001_1_498 p))) (ec41470_5001_1_980 p d₂)

private theorem ec41470_5001_1_1043 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) ec41470_5001_1_700 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_707 ec41470_5001_1_700) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_786 p d₂ ec41470_5001_1_707 ec41470_5001_1_700 Bool.true Bool.true (ec41470_5001_1_1042 p d₂)

private theorem ec41470_5001_1_1044 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_611 ec41470_5001_1_698) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_777 p d₁ ec41470_5001_1_611 ec41470_5001_1_698 Bool.false Bool.false (ec41470_5001_1_780 p d₁ ec41470_5001_1_605 Bool.false (nat_lit 49) (ec41470_5001_1_773 p d₁ (ec41470_5001_1_73 p) (ec41470_5001_1_304 p) ec41470_5001_1_492 ec41470_5001_1_387 (ec41470_5001_1_776 p d₁ (ec41470_5001_1_42 p) ec41470_5001_1_486 (nat_lit 1200) (ec41470_5001_1_762 p d₁ ec41470_5001_1_317 (ec41470_5001_1_42 p) (ec41470_5001_1_741 p d₁) (ec41470_5001_1_767 p d₁))) (ec41470_5001_1_764 p d₁ ec41470_5001_1_54 (ec41470_5001_1_304 p) (ec41470_5001_1_415 p) (ec41470_5001_1_864 p d₁)) (ec41470_5001_1_244 p))) (ec41470_5001_1_965 p d₁)

private theorem ec41470_5001_1_1045 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_611 ec41470_5001_1_698) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_786 p d₂ ec41470_5001_1_611 ec41470_5001_1_698 Bool.false Bool.false (ec41470_5001_1_785 p d₂ ec41470_5001_1_605 Bool.false (nat_lit 49) (ec41470_5001_1_792 p d₂ (ec41470_5001_1_73 p) (ec41470_5001_1_304 p) ec41470_5001_1_492 ec41470_5001_1_387 (ec41470_5001_1_789 p d₂ (ec41470_5001_1_42 p) ec41470_5001_1_486 (nat_lit 1200) (ec41470_5001_1_768 p d₂ ec41470_5001_1_317 (ec41470_5001_1_42 p) (ec41470_5001_1_740 p d₂) (ec41470_5001_1_761 p d₂))) (ec41470_5001_1_755 p d₂ ec41470_5001_1_54 (ec41470_5001_1_304 p) (ec41470_5001_1_415 p) (ec41470_5001_1_865 p d₂)) (ec41470_5001_1_244 p))) (ec41470_5001_1_966 p d₂)

private theorem ec41470_5001_1_1046 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @Eq Real (ec41470_5001_1_304 p) (ec41470_5001_1_73 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_506 ec41470_5001_1_522) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_954 p d₁ d₂ d₃ (ec41470_5001_1_895 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1047 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_506 ec41470_5001_1_522) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_1046 p d₁ d₂ d₃ (ec41470_5001_1_244 p)

private theorem ec41470_5001_1_1048 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_611 ec41470_5001_1_696) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_784 p d₃ ec41470_5001_1_611 ec41470_5001_1_696 Bool.false Bool.false (ec41470_5001_1_793 p d₃ ec41470_5001_1_605 Bool.false (nat_lit 49) (ec41470_5001_1_791 p d₃ (ec41470_5001_1_73 p) (ec41470_5001_1_304 p) ec41470_5001_1_492 ec41470_5001_1_387 (ec41470_5001_1_771 p d₃ (ec41470_5001_1_42 p) ec41470_5001_1_486 (nat_lit 1200) (ec41470_5001_1_763 p d₃ ec41470_5001_1_317 (ec41470_5001_1_42 p) (ec41470_5001_1_742 p d₃) (ec41470_5001_1_769 p d₃))) (ec41470_5001_1_759 p d₃ ec41470_5001_1_54 (ec41470_5001_1_304 p) (ec41470_5001_1_415 p) (ec41470_5001_1_866 p d₃)) (ec41470_5001_1_244 p))) (ec41470_5001_1_978 p d₃)

private theorem ec41470_5001_1_1049 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) ec41470_5001_1_730 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_721 ec41470_5001_1_730) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_777 p d₁ ec41470_5001_1_721 ec41470_5001_1_730 Bool.false Bool.true (ec41470_5001_1_1044 p d₁)

private theorem ec41470_5001_1_1050 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) ec41470_5001_1_756 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_721 ec41470_5001_1_756) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_786 p d₂ ec41470_5001_1_721 ec41470_5001_1_756 Bool.false Bool.true (ec41470_5001_1_1045 p d₂)

private theorem ec41470_5001_1_1051 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.mul (Nat.succ (nat_lit 65535)) ec41470_5001_1_646) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_826 p d₁ d₂ d₃ ec41470_5001_1_646 Bool.false (nat_lit 65535) (ec41470_5001_1_1047 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1052 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) ec41470_5001_1_729 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_720 ec41470_5001_1_729) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_784 p d₃ ec41470_5001_1_720 ec41470_5001_1_729 Bool.false Bool.true (ec41470_5001_1_1048 p d₃)

private theorem ec41470_5001_1_1053 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @LE.le Real Real.instLE (ec41470_5001_1_333 p) (ec41470_5001_1_96 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_452 ec41470_5001_1_540) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_1003 p d₁ d₂ d₃ (ec41470_5001_1_815 p d₁ d₂ d₃ ec41470_5001_1_311 (ec41470_5001_1_96 p) (ec41470_5001_1_745 p d₁ d₂ d₃) (ec41470_5001_1_877 p d₁ d₂ d₃))

private theorem ec41470_5001_1_1054 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_452 ec41470_5001_1_540) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_1053 p d₁ d₂ d₃ (ec41470_5001_1_514 p)

private theorem ec41470_5001_1_1055 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_624 p) (Nat.add ec41470_5001_1_504 ec41470_5001_1_489) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_5001_1_634 p ec41470_5001_1_504 ec41470_5001_1_489 Bool.true Bool.true (ec41470_5001_1_634 p ec41470_5001_1_279 ec41470_5001_1_410 Bool.false Bool.true (ec41470_5001_1_632 p ec41470_5001_1_261 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_5001_1_624 p) ec41470_5001_1_112 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_5001_1_221 (nat_lit 0) (ec41470_5001_1_628 p ec41470_5001_1_30 ec41470_5001_1_112 ec41470_5001_1_204 (ec41470_5001_1_797 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_5001_1_624 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec41470_5001_1_112 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)))) (ec41470_5001_1_632 p ec41470_5001_1_398 Bool.true (nat_lit 4095) (ec41470_5001_1_631 p ec41470_5001_1_309 ec41470_5001_1_115 ec41470_5001_1_286 ec41470_5001_1_220 (ec41470_5001_1_630 p ec41470_5001_1_301 ec41470_5001_1_274 (nat_lit 10) (ec41470_5001_1_628 p ec41470_5001_1_95 ec41470_5001_1_301 (ec41470_5001_1_508 p) (ec41470_5001_1_629 p))) (ec41470_5001_1_633 p ec41470_5001_1_75 ec41470_5001_1_210 (nat_lit 7) (ec41470_5001_1_811 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec41470_5001_1_63 ec41470_5001_1_411 (Nat.add ec41470_5001_1_175 ec41470_5001_1_142) ec41470_5001_1_309 ec41470_5001_1_115 (Nat.mul (nat_lit 10) ec41470_5001_1_166) (Nat.mul (nat_lit 7) ec41470_5001_1_91) (ec41470_5001_1_466 ec41470_5001_1_301 ec41470_5001_1_166 (nat_lit 10) (ec41470_5001_1_461 ec41470_5001_1_32 ec41470_5001_1_301 ec41470_5001_1_187 ec41470_5001_1_459)) (ec41470_5001_1_465 ec41470_5001_1_75 ec41470_5001_1_91 (nat_lit 7) (ec41470_5001_1_457 (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec41470_5001_1_663)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_5001_1_456 ec41470_5001_1_319 ec41470_5001_1_119 ec41470_5001_1_175 ec41470_5001_1_142 (ec41470_5001_1_465 ec41470_5001_1_301 ec41470_5001_1_155 (nat_lit 100) (ec41470_5001_1_457 ec41470_5001_1_32 ec41470_5001_1_301 ec41470_5001_1_187 ec41470_5001_1_459)) (ec41470_5001_1_466 ec41470_5001_1_75 ec41470_5001_1_98 (nat_lit 70) (ec41470_5001_1_461 (nat_lit 1) ec41470_5001_1_75 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec41470_5001_1_663)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2))))) (ec41470_5001_1_1041 p)

private theorem ec41470_5001_1_1056 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) ec41470_5001_1_650 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_649 ec41470_5001_1_650) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_821 p d₁ d₂ d₃ ec41470_5001_1_649 ec41470_5001_1_650 Bool.false Bool.false (ec41470_5001_1_1051 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1057 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.mul (Nat.succ (nat_lit 51539607551999999)) ec41470_5001_1_642) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_826 p d₁ d₂ d₃ ec41470_5001_1_642 Bool.false (nat_lit 51539607551999999) (ec41470_5001_1_1054 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1058 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @LE.le Real Real.instLE (ec41470_5001_1_329 p) (ec41470_5001_1_42 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_485 ec41470_5001_1_495) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_970 p d₁ d₂ d₃ (ec41470_5001_1_930 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1059 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_485 ec41470_5001_1_495) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_1058 p d₁ d₂ d₃ (ec41470_5001_1_498 p)

private theorem ec41470_5001_1_1060 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_5001_1_390 (ec41470_5001_1_324 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec41470_5001_1_137 (ec41470_5001_1_610 p) (Nat.add ec41470_5001_1_504 ec41470_5001_1_489) ec41470_5001_1_390 (ec41470_5001_1_324 p) (Nat.add ec41470_5001_1_241 ec41470_5001_1_284) (ec41470_5001_1_171 ec41470_5001_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_5001_1_624 p) ec41470_5001_1_112 ec41470_5001_1_312 ec41470_5001_1_241 ec41470_5001_1_284 (ec41470_5001_1_626 p ec41470_5001_1_30 ec41470_5001_1_112 ec41470_5001_1_204 (ec41470_5001_1_797 p)) (ec41470_5001_1_633 p ec41470_5001_1_301 ec41470_5001_1_270 (nat_lit 64) (ec41470_5001_1_626 p ec41470_5001_1_95 ec41470_5001_1_301 (ec41470_5001_1_508 p) (ec41470_5001_1_629 p)))) (ec41470_5001_1_628 p ec41470_5001_1_56 (ec41470_5001_1_324 p) ec41470_5001_1_327 (ec41470_5001_1_726 p)) (nat_lit 639) ((by decide +kernel)) (ec41470_5001_1_1055 p)

private theorem ec41470_5001_1_1061 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.mul (Nat.succ (nat_lit 78643199)) ec41470_5001_1_639) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_826 p d₁ d₂ d₃ ec41470_5001_1_639 Bool.false (nat_lit 78643199) (ec41470_5001_1_1059 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @Eq Real (ec41470_5001_1_329 p) (ec41470_5001_1_307 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_491 ec41470_5001_1_482) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_958 p d₁ d₂ d₃ (ec41470_5001_1_960 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1063 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_491 ec41470_5001_1_482) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_1062 p d₁ d₂ d₃ (ec41470_5001_1_321 p)

private theorem ec41470_5001_1_1064 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.mul (Nat.succ (nat_lit 78643199)) ec41470_5001_1_638) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_826 p d₁ d₂ d₃ ec41470_5001_1_638 Bool.false (nat_lit 78643199) (ec41470_5001_1_1063 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1065 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) ec41470_5001_1_677 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_643 ec41470_5001_1_677) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_821 p d₁ d₂ d₃ ec41470_5001_1_643 ec41470_5001_1_677 Bool.false Bool.true (ec41470_5001_1_1061 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1066 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec41470_5001_1_306 p) ec41470_5001_1_125 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec41470_5001_1_306 p) ec41470_5001_1_125) (ec41470_5001_1_324 p) ec41470_5001_1_390 (ec41470_5001_1_60 (nat_lit 64) (ec41470_5001_1_306 p) ec41470_5001_1_75 ((ec41470_5001_1_263 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_5001_1_407 (ec41470_5001_1_58 p) ec41470_5001_1_837 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1))) (ec41470_5001_1_1060 p)

private theorem ec41470_5001_1_1067 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_5001_1_125 (ec41470_5001_1_306 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec41470_5001_1_306 p) ec41470_5001_1_125 (ec41470_5001_1_1066 p)

private theorem ec41470_5001_1_1068 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @Eq Real (ec41470_5001_1_278 d₁ d₂) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_5001_1_84 d₁) (ec41470_5001_1_83 d₂)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_476 ec41470_5001_1_670) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_987 p d₁ d₂ d₃ (ec41470_5001_1_955 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1069 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → ∀ (d₂ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂ → ∀ (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_476 ec41470_5001_1_670) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) (d₂ : Nat) (p₂ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂) (d₃ : Nat) ↦ ec41470_5001_1_1068 p d₁ d₂ d₃ ((ec41470_5001_1_173 d₁ d₂).2.2.2.2.2.2.2.2.2.2.1 (ec41470_5001_1_743 p r P b d₁ p₁ d₂ p₂))

private theorem ec41470_5001_1_1070 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → ∀ (d₂ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂ → ∀ (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.mul (Nat.succ (nat_lit 3)) ec41470_5001_1_694) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) (d₂ : Nat) (p₂ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂) (d₃ : Nat) ↦ ec41470_5001_1_826 p d₁ d₂ d₃ ec41470_5001_1_694 Bool.false (nat_lit 3) (ec41470_5001_1_1069 p r P b d₁ p₁ d₂ p₂ d₃)

private theorem ec41470_5001_1_1071 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_574 ec41470_5001_1_685) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_938 p d₁ (ec41470_5001_1_1016 p d₁)

private theorem ec41470_5001_1_1072 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_574 ec41470_5001_1_682) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_941 p d₂ (ec41470_5001_1_1017 p d₂)

private theorem ec41470_5001_1_1073 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_574 ec41470_5001_1_682) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_942 p d₃ (ec41470_5001_1_1020 p d₃)

private theorem ec41470_5001_1_1074 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → ∀ (d₂ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂ → ∀ (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) ec41470_5001_1_691 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_697 ec41470_5001_1_691) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) (d₂ : Nat) (p₂ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂) (d₃ : Nat) ↦ ec41470_5001_1_821 p d₁ d₂ d₃ ec41470_5001_1_697 ec41470_5001_1_691 Bool.false Bool.false (ec41470_5001_1_1070 p r P b d₁ p₁ d₂ p₂ d₃)

private theorem ec41470_5001_1_1075 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @Eq Real (ec41470_5001_1_364 d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_5001_1_81 d₃) (ec41470_5001_1_278 d₁ d₂)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_507 ec41470_5001_1_653) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_933 p d₁ d₂ d₃ (ec41470_5001_1_1027 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1076 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_5001_1_307 p) ec41470_5001_1_110) (Nat.add ec41470_5001_1_488 ec41470_5001_1_442) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_956 p d₁ d₂ d₃ (ec41470_5001_1_1015 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1077 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @Eq Real (ec41470_5001_1_333 p) (ec41470_5001_1_306 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_470 ec41470_5001_1_454) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_993 p d₁ d₂ d₃ (ec41470_5001_1_990 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1078 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_470 ec41470_5001_1_454) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_1077 p d₁ d₂ d₃ (ec41470_5001_1_322 p)

private theorem ec41470_5001_1_1079 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → ∀ (d₂ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂ → ∀ (d₃ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_507 ec41470_5001_1_653) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) (d₂ : Nat) (p₂ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂) (d₃ : Nat) (p₃ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃) ↦ ec41470_5001_1_1075 p d₁ d₂ d₃ ((ec41470_5001_1_300 d₁ d₂ d₃).2.2.2.2.2.2.2.2.2.2.1 ((ec41470_5001_1_300 d₁ d₂ d₃).1 (ec41470_5001_1_687 p r P b d₃ p₃) (ec41470_5001_1_743 p r P b d₁ p₁ d₂ p₂)))

private theorem ec41470_5001_1_1080 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_596 ec41470_5001_1_641) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat) (k₃ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₃ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃) ↦ ec41470_5001_1_926 p r P b d₃ k₃ p₃ (ec41470_5001_1_1035 p d₃)

private theorem ec41470_5001_1_1081 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.mul (Nat.succ (nat_lit 51539607551999999)) ec41470_5001_1_616) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_826 p d₁ d₂ d₃ ec41470_5001_1_616 Bool.false (nat_lit 51539607551999999) (ec41470_5001_1_1078 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1082 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → ∀ (d₂ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂ → ∀ (d₃ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.mul (Nat.succ (nat_lit 3)) ec41470_5001_1_690) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) (d₂ : Nat) (p₂ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂) (d₃ : Nat) (p₃ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃) ↦ ec41470_5001_1_826 p d₁ d₂ d₃ ec41470_5001_1_690 Bool.false (nat_lit 3) (ec41470_5001_1_1079 p r P b d₁ p₁ d₂ p₂ d₃ p₃)

private theorem ec41470_5001_1_1083 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₂ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₂)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_590 ec41470_5001_1_641) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₂ : Nat) (k₂ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₂)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₂ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂) ↦ ec41470_5001_1_943 p r P b d₂ k₂ p₂ (ec41470_5001_1_1034 p d₂)

private theorem ec41470_5001_1_1084 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) ec41470_5001_1_714 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_699 ec41470_5001_1_714) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat) (k₃ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₃ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃) ↦ ec41470_5001_1_784 p d₃ ec41470_5001_1_699 ec41470_5001_1_714 Bool.true Bool.false (ec41470_5001_1_1080 p r P b d₃ k₃ p₃)

private theorem ec41470_5001_1_1085 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) ec41470_5001_1_640 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_620 ec41470_5001_1_640) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_821 p d₁ d₂ d₃ ec41470_5001_1_620 ec41470_5001_1_640 Bool.false Bool.false (ec41470_5001_1_1081 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1086 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_581 ec41470_5001_1_641) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (k₁ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) ↦ ec41470_5001_1_950 p r P b d₁ k₁ p₁ (ec41470_5001_1_1033 p d₁)

private theorem ec41470_5001_1_1087 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₂ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₂)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) ec41470_5001_1_714 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_695 ec41470_5001_1_714) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₂ : Nat) (k₂ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₂)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₂ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂) ↦ ec41470_5001_1_786 p d₂ ec41470_5001_1_695 ec41470_5001_1_714 Bool.true Bool.false (ec41470_5001_1_1083 p r P b d₂ k₂ p₂)

private theorem ec41470_5001_1_1088 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @LT.lt Real Real.instLT ec41470_5001_1_125 (ec41470_5001_1_306 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_443 ec41470_5001_1_464) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_1022 p d₁ d₂ d₃ (ec41470_5001_1_984 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1089 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) ec41470_5001_1_715 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_693 ec41470_5001_1_715) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (k₁ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) ↦ ec41470_5001_1_777 p d₁ ec41470_5001_1_693 ec41470_5001_1_715 Bool.true Bool.false (ec41470_5001_1_1086 p r P b d₁ k₁ p₁)

private theorem ec41470_5001_1_1090 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_5001_1_818 p d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_5001_1_308 d₁ d₂ d₃) ec41470_5001_1_110) (Nat.add ec41470_5001_1_436 ec41470_5001_1_442) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_1007 p d₁ d₂ d₃ (ec41470_5001_1_1015 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1091 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_374 ec41470_5001_1_402) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_945 p d₁ (ec41470_5001_1_1067 p)

private theorem ec41470_5001_1_1092 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_374 ec41470_5001_1_402) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_948 p d₂ (ec41470_5001_1_1067 p)

private theorem ec41470_5001_1_1093 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_374 ec41470_5001_1_402) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_949 p d₃ (ec41470_5001_1_1067 p)

private theorem ec41470_5001_1_1094 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.mul (Nat.succ (nat_lit 3276799999999)) ec41470_5001_1_553) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_780 p d₁ ec41470_5001_1_553 Bool.true (nat_lit 3276799999999) (ec41470_5001_1_1091 p d₁)

private theorem ec41470_5001_1_1095 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.mul (Nat.succ (nat_lit 3276799999999)) ec41470_5001_1_553) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_785 p d₂ ec41470_5001_1_553 Bool.true (nat_lit 3276799999999) (ec41470_5001_1_1092 p d₂)

private theorem ec41470_5001_1_1096 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.mul (Nat.succ (nat_lit 3276799999999)) ec41470_5001_1_553) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_793 p d₃ ec41470_5001_1_553 Bool.true (nat_lit 3276799999999) (ec41470_5001_1_1093 p d₃)

private theorem ec41470_5001_1_1097 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) ec41470_5001_1_657 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_563 ec41470_5001_1_657) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₂ : Nat) ↦ ec41470_5001_1_786 p d₂ ec41470_5001_1_563 ec41470_5001_1_657 Bool.true Bool.false (ec41470_5001_1_1095 p d₂)

private theorem ec41470_5001_1_1098 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @LT.lt Real Real.instLT (ec41470_5001_1_345 p) (ec41470_5001_1_381 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_538 ec41470_5001_1_622) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_906 p d₁ d₂ d₃ (ec41470_5001_1_1076 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1099 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_538 ec41470_5001_1_622) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_1098 p d₁ d₂ d₃ (ec41470_5001_1_422 p)

private theorem ec41470_5001_1_1100 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_5001_1_326 d₁ d₂ d₃)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_5001_1_308 d₁ d₂ d₃) ec41470_5001_1_110) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_558 ec41470_5001_1_604) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_824 p d₁ d₂ d₃ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_5001_1_326 d₁ d₂ d₃)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_5001_1_308 d₁ d₂ d₃) ec41470_5001_1_110) ec41470_5001_1_558 ec41470_5001_1_604 (ec41470_5001_1_820 p d₁ d₂ d₃ (ec41470_5001_1_326 d₁ d₂ d₃) ec41470_5001_1_552 (nat_lit 65536) (ec41470_5001_1_817 p d₁ d₂ d₃ ec41470_5001_1_354 (ec41470_5001_1_326 d₁ d₂ d₃) (ec41470_5001_1_798 p d₁ d₂ d₃) (ec41470_5001_1_863 p d₁ d₂ d₃))) (ec41470_5001_1_1090 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1101 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_669 ec41470_5001_1_644) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_1008 p d₁ d₂ d₃ (ec41470_5001_1_1057 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1102 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.mul (Nat.succ (nat_lit 78643199)) ec41470_5001_1_676) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_826 p d₁ d₂ d₃ ec41470_5001_1_676 Bool.true (nat_lit 78643199) (ec41470_5001_1_1099 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1103 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_649 ec41470_5001_1_650) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_1056 p d₁ d₂ d₃ (ec41470_5001_1_1040 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) ec41470_5001_1_747 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_711 ec41470_5001_1_747) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_821 p d₁ d₂ d₃ ec41470_5001_1_711 ec41470_5001_1_747 Bool.false Bool.false (ec41470_5001_1_1103 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1105 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_664 ec41470_5001_1_563) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_979 p d₁ (ec41470_5001_1_1094 p d₁)

private theorem ec41470_5001_1_1106 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_658 ec41470_5001_1_563) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_998 p d₃ (ec41470_5001_1_1096 p d₃)

private theorem ec41470_5001_1_1107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_620 ec41470_5001_1_640) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_1085 p d₁ d₂ d₃ (ec41470_5001_1_1064 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1108 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_443 ec41470_5001_1_464) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_1088 p d₁ d₂ d₃ (ec41470_5001_1_1067 p)

private theorem ec41470_5001_1_1109 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.mul (Nat.succ (nat_lit 51539607551999999)) ec41470_5001_1_612) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_826 p d₁ d₂ d₃ ec41470_5001_1_612 Bool.true (nat_lit 51539607551999999) (ec41470_5001_1_1108 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1110 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → ∀ (d₂ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂ → ∀ (d₃ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_697 ec41470_5001_1_691) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) (d₂ : Nat) (p₂ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂) (d₃ : Nat) (p₃ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃) ↦ ec41470_5001_1_1074 p r P b d₁ p₁ d₂ p₂ d₃ (ec41470_5001_1_1082 p r P b d₁ p₁ d₂ p₂ d₃ p₃)

private theorem ec41470_5001_1_1111 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_699 ec41470_5001_1_714) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat) (k₃ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₃ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃) ↦ ec41470_5001_1_1084 p r P b d₃ k₃ p₃ (ec41470_5001_1_1073 p d₃)

private theorem ec41470_5001_1_1112 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_617 ec41470_5001_1_702) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_777 p d₁ ec41470_5001_1_617 ec41470_5001_1_702 Bool.false Bool.true (ec41470_5001_1_780 p d₁ ec41470_5001_1_614 Bool.false (nat_lit 4999) (ec41470_5001_1_788 p d₁ (ec41470_5001_1_329 p) (ec41470_5001_1_42 p) ec41470_5001_1_417 ec41470_5001_1_481 (ec41470_5001_1_762 p d₁ ec41470_5001_1_201 (ec41470_5001_1_329 p) (ec41470_5001_1_671 p) (ec41470_5001_1_853 p d₁)) (ec41470_5001_1_833 p d₁) (ec41470_5001_1_498 p))) (ec41470_5001_1_1105 p d₁)

private theorem ec41470_5001_1_1113 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) ec41470_5001_1_731 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_618 ec41470_5001_1_731) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_821 p d₁ d₂ d₃ ec41470_5001_1_618 ec41470_5001_1_731 Bool.true Bool.true (ec41470_5001_1_1109 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1114 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_693 ec41470_5001_1_715) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (k₁ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) ↦ ec41470_5001_1_1089 p r P b d₁ k₁ p₁ (ec41470_5001_1_1071 p d₁)

private theorem ec41470_5001_1_1115 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_666 ec41470_5001_1_713) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_1039 p d₁ d₂ d₃ (ec41470_5001_1_1101 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1116 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₂ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₂)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_695 ec41470_5001_1_714) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₂ : Nat) (k₂ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₂)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₂ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂) ↦ ec41470_5001_1_1087 p r P b d₂ k₂ p₂ (ec41470_5001_1_1072 p d₂)

private theorem ec41470_5001_1_1117 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → ∀ (d₂ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂ → ∀ (d₃ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) ec41470_5001_1_752 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_744 ec41470_5001_1_752) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) (d₂ : Nat) (p₂ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂) (d₃ : Nat) (p₃ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃) ↦ ec41470_5001_1_821 p d₁ d₂ d₃ ec41470_5001_1_744 ec41470_5001_1_752 Bool.false Bool.true (ec41470_5001_1_1110 p r P b d₁ p₁ d₂ p₂ d₃ p₃)

private theorem ec41470_5001_1_1118 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) ec41470_5001_1_806 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_796 ec41470_5001_1_806) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat) (k₃ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₃ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃) ↦ ec41470_5001_1_784 p d₃ ec41470_5001_1_796 ec41470_5001_1_806 Bool.true Bool.true (ec41470_5001_1_1111 p r P b d₃ k₃ p₃)

private theorem ec41470_5001_1_1119 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_617 ec41470_5001_1_701) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_784 p d₃ ec41470_5001_1_617 ec41470_5001_1_701 Bool.false Bool.true (ec41470_5001_1_793 p d₃ ec41470_5001_1_614 Bool.false (nat_lit 4999) (ec41470_5001_1_770 p d₃ (ec41470_5001_1_329 p) (ec41470_5001_1_42 p) ec41470_5001_1_417 ec41470_5001_1_481 (ec41470_5001_1_763 p d₃ ec41470_5001_1_201 (ec41470_5001_1_329 p) (ec41470_5001_1_671 p) (ec41470_5001_1_855 p d₃)) (ec41470_5001_1_829 p d₃) (ec41470_5001_1_498 p))) (ec41470_5001_1_1106 p d₃)

private theorem ec41470_5001_1_1120 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) ec41470_5001_1_808 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_795 ec41470_5001_1_808) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (k₁ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) ↦ ec41470_5001_1_777 p d₁ ec41470_5001_1_795 ec41470_5001_1_808 Bool.true Bool.true (ec41470_5001_1_1114 p r P b d₁ k₁ p₁)

private theorem ec41470_5001_1_1121 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₂ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₂)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) ec41470_5001_1_813 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_757 p d₂) (Nat.add ec41470_5001_1_794 ec41470_5001_1_813) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₂ : Nat) (k₂ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₂)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₂ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂) ↦ ec41470_5001_1_786 p d₂ ec41470_5001_1_794 ec41470_5001_1_813 Bool.true Bool.true (ec41470_5001_1_1116 p r P b d₂ k₂ p₂)

private theorem ec41470_5001_1_1122 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_643 ec41470_5001_1_677) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_1065 p d₁ d₂ d₃ (ec41470_5001_1_1102 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1123 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) ec41470_5001_1_727 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_719 ec41470_5001_1_727) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_821 p d₁ d₂ d₃ ec41470_5001_1_719 ec41470_5001_1_727 Bool.true Bool.true (ec41470_5001_1_1122 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_721 ec41470_5001_1_730) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ : Nat) ↦ ec41470_5001_1_1049 p d₁ (ec41470_5001_1_1112 p d₁)

private theorem ec41470_5001_1_1125 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_720 ec41470_5001_1_729) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₃ : Nat) ↦ ec41470_5001_1_1052 p d₃ (ec41470_5001_1_1119 p d₃)

private theorem ec41470_5001_1_1126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_711 ec41470_5001_1_747) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_1104 p d₁ d₂ d₃ (ec41470_5001_1_1115 p d₁ d₂ d₃)

private theorem ec41470_5001_1_1127 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_760 p d₁) (Nat.add ec41470_5001_1_795 ec41470_5001_1_808) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (k₁ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) ↦ ec41470_5001_1_1120 p r P b d₁ k₁ p₁ (ec41470_5001_1_1124 p d₁)

private theorem ec41470_5001_1_1128 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_766 p d₃) (Nat.add ec41470_5001_1_796 ec41470_5001_1_806) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat) (k₃ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₃ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃) ↦ ec41470_5001_1_1118 p r P b d₃ k₃ p₃ (ec41470_5001_1_1125 p d₃)

private theorem ec41470_5001_1_1129 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → @LT.lt Real Real.instLT (ec41470_5001_1_391 d₁) (ec41470_5001_1_304 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (k₁ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) ↦ ec41470_5001_1_997 p d₁ (ec41470_5001_1_1127 p r P b d₁ k₁ p₁)

private theorem ec41470_5001_1_1130 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → ec41470_5001_1_296 p (ec41470_5001_1_129 d₁) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (k₁ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (ec41470_5001_1_296 p (ec41470_5001_1_129 d₁)) (ec41470_5001_1_304 p) (ec41470_5001_1_391 d₁) (ec41470_5001_1_334 p (ec41470_5001_1_84 d₁) (ec41470_5001_1_559 p)) (ec41470_5001_1_1129 p r P b d₁ k₁ p₁)

private theorem ec41470_5001_1_1131 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → @LT.lt Real Real.instLT (ec41470_5001_1_129 d₁) (ec41470_5001_1_289 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (k₁ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) ↦ ec41470_5001_1_295 p (ec41470_5001_1_129 d₁) (ec41470_5001_1_1130 p r P b d₁ k₁ p₁)

private theorem ec41470_5001_1_1132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → @LT.lt Real Real.instLT (ec41470_5001_1_389 d₃) (ec41470_5001_1_304 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat) (k₃ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₃ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃) ↦ ec41470_5001_1_977 p d₃ (ec41470_5001_1_1128 p r P b d₃ k₃ p₃)

private theorem ec41470_5001_1_1133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → ec41470_5001_1_296 p (ec41470_5001_1_113 d₃) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat) (k₃ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₃ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (ec41470_5001_1_296 p (ec41470_5001_1_113 d₃)) (ec41470_5001_1_304 p) (ec41470_5001_1_389 d₃) (ec41470_5001_1_334 p (ec41470_5001_1_81 d₃) (ec41470_5001_1_559 p)) (ec41470_5001_1_1132 p r P b d₃ k₃ p₃)

private theorem ec41470_5001_1_1134 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → @LT.lt Real Real.instLT (ec41470_5001_1_113 d₃) (ec41470_5001_1_289 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₃ : Nat) (k₃ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₃ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃) ↦ ec41470_5001_1_295 p (ec41470_5001_1_113 d₃) (ec41470_5001_1_1133 p r P b d₃ k₃ p₃)

private theorem ec41470_5001_1_1135 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ d₂ d₃ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_569 ec41470_5001_1_575) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ d₂ d₃ : Nat) (k₃ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₃ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃) ↦ ec41470_5001_1_824 p d₁ d₂ d₃ (ec41470_5001_1_113 d₃) (ec41470_5001_1_289 p) ec41470_5001_1_569 ec41470_5001_1_575 (ec41470_5001_1_820 p d₁ d₂ d₃ (ec41470_5001_1_81 d₃) ec41470_5001_1_564 (nat_lit 4) (ec41470_5001_1_817 p d₁ d₂ d₃ ec41470_5001_1_383 (ec41470_5001_1_81 d₃) (ec41470_5001_1_803 p d₁ d₂ d₃) (ec41470_5001_1_849 p d₁ d₂ d₃))) (ec41470_5001_1_841 p d₁ d₂ d₃) (ec41470_5001_1_1134 p r P b d₃ k₃ p₃)

private theorem ec41470_5001_1_1136 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ d₂ d₃ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) ec41470_5001_1_672 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_673 ec41470_5001_1_672) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ d₂ d₃ : Nat) (k₃ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₃ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃) ↦ ec41470_5001_1_821 p d₁ d₂ d₃ ec41470_5001_1_673 ec41470_5001_1_672 Bool.true Bool.true (ec41470_5001_1_1135 p r P b d₁ d₂ d₃ k₃ p₃)

private theorem ec41470_5001_1_1137 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → ∀ (d₂ d₃ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_554 ec41470_5001_1_575) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (k₁ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) (d₂ d₃ : Nat) ↦ ec41470_5001_1_905 p d₁ d₂ d₃ (ec41470_5001_1_1131 p r P b d₁ k₁ p₁)

private theorem ec41470_5001_1_1138 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → ∀ (d₂ d₃ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_673 ec41470_5001_1_672) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (k₁ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) (d₂ d₃ : Nat) (k₃ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₃ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃) ↦ ec41470_5001_1_1136 p r P b d₁ d₂ d₃ k₃ p₃ (ec41470_5001_1_1137 p r P b d₁ k₁ p₁ d₂ d₃)

private theorem ec41470_5001_1_1139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → ∀ (d₂ d₃ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_618 ec41470_5001_1_731) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (k₁ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) (d₂ d₃ : Nat) (k₃ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₃ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃) ↦ ec41470_5001_1_1113 p d₁ d₂ d₃ (ec41470_5001_1_1138 p r P b d₁ k₁ p₁ d₂ d₃ k₃ p₃)

private theorem ec41470_5001_1_1140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → ∀ (d₂ : Nat), @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂ → ∀ (d₃ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add ec41470_5001_1_744 ec41470_5001_1_752) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (k₁ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) (d₂ : Nat) (p₂ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂) (d₃ : Nat) (k₃ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₃ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃) ↦ ec41470_5001_1_1117 p r P b d₁ p₁ d₂ p₂ d₃ p₃ (ec41470_5001_1_1139 p r P b d₁ k₁ p₁ d₂ d₃ k₃ p₃)

private theorem ec41470_5001_1_1142 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_826 p d₁ d₂ d₃

private theorem ec41470_5001_1_1143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_5001_1_818 p d₁ d₂ d₃) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_821 p d₁ d₂ d₃

private theorem ec41470_5001_1_1144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat), Not (@LE.le Real Real.instLE (ec41470_5001_1_303 d₁ d₂ d₃) (ec41470_5001_1_289 p)) → @LT.lt Real Real.instLT (ec41470_5001_1_289 p) (ec41470_5001_1_303 d₁ d₂ d₃) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d₁ d₂ d₃ : Nat) (h : Not (@LE.le Real Real.instLE (ec41470_5001_1_303 d₁ d₂ d₃) (ec41470_5001_1_289 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec41470_5001_1_303 d₁ d₂ d₃) (ec41470_5001_1_289 p) h

private theorem ec41470_5001_1_1145_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → ∀ (d₂ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₂)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂ → ∀ (d₃ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → Not (@LE.le Real Real.instLE (ec41470_5001_1_303 d₁ d₂ d₃) (ec41470_5001_1_289 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat) (k₁ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₁ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁) (d₂ : Nat) (k₂ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₂)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₂ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂) (d₃ : Nat) (k₃ : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (p₃ : @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃) (h : Not (@LE.le Real Real.instLE (ec41470_5001_1_303 d₁ d₂ d₃) (ec41470_5001_1_289 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 241785163922925834980558111001000) ec41470_5001_1_339 (ec41470_5001_1_750 p d₂) (Nat.add ec41470_5001_1_794 ec41470_5001_1_813) (ec41470_5001_1_1121 p r P b d₂ k₂ p₂ (ec41470_5001_1_1050 p d₂ (ec41470_5001_1_1043 p d₂ (ec41470_5001_1_1097 p d₂ (ec41470_5001_1_785 p d₂ ec41470_5001_1_654 Bool.false (nat_lit 49) (ec41470_5001_1_972 p d₂ (ec41470_5001_1_334 p (ec41470_5001_1_83 d₂) (ec41470_5001_1_559 p) (ec41470_5001_1_904 p d₁ d₂ d₃ (ec41470_5001_1_1143 p d₁ d₂ d₃ ec41470_5001_1_828 ec41470_5001_1_835 Bool.true Bool.true (ec41470_5001_1_1143 p d₁ d₂ d₃ ec41470_5001_1_746 ec41470_5001_1_809 Bool.true Bool.false (ec41470_5001_1_1143 p d₁ d₂ d₃ ec41470_5001_1_680 ec41470_5001_1_703 Bool.true Bool.false (ec41470_5001_1_1029 p d₁ d₂ d₃ (ec41470_5001_1_1142 p d₁ d₂ d₃ ec41470_5001_1_648 Bool.true (nat_lit 2) (ec41470_5001_1_1024 p d₁ d₂ d₃ (ec41470_5001_1_1144 p d₁ d₂ d₃ h)))) (ec41470_5001_1_1107 p d₁ d₂ d₃)) (ec41470_5001_1_1126 p d₁ d₂ d₃)) (ec41470_5001_1_1143 p d₁ d₂ d₃ ec41470_5001_1_805 ec41470_5001_1_827 Bool.true Bool.true (ec41470_5001_1_1123 p d₁ d₂ d₃ (ec41470_5001_1_1143 p d₁ d₂ d₃ ec41470_5001_1_674 ec41470_5001_1_665 Bool.true Bool.true (ec41470_5001_1_1100 p d₁ d₂ d₃ ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_5001_1_1141 d₁ d₂ d₃)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_5001_1_1141 d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_5001_1_289 p) (ec41470_5001_1_1141 d₁ d₂ d₃) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_5001_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 600))).1 (ec41470_5001_1_1144 p d₁ d₂ d₃ h))))) (ec41470_5001_1_1142 p d₁ d₂ d₃ ec41470_5001_1_661 Bool.true (nat_lit 65535) (ec41470_5001_1_1010 p d₁ d₂ d₃ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec41470_5001_1_289 p) (ec41470_5001_1_1141 d₁ d₂ d₃) (ec41470_5001_1_1144 p d₁ d₂ d₃ h) (ec41470_5001_1_559 p)))))) (ec41470_5001_1_1140 p r P b d₁ k₁ p₁ d₂ p₂ d₃ k₃ p₃))))))))))) ((by decide +kernel))

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_5001_1_1145_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_5001_1_1145_q842_oai
