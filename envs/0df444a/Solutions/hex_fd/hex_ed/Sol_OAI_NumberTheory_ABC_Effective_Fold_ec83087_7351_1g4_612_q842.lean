-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.ec83087_7351_1g4_612_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:56:50.507979+00:00
-- url     : https://prove2.me/submissions/e2964a40-56e6-4a3d-a520-a69791722ba5

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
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
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_54.hex_29.Def_OAIQ842AE017
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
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
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842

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
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_CongruenceBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruence bridge for padded masks

For small masks `x` and `y` congruent modulo `ℓ^s`, write `x⁻¹ * y`
as a word with small shifts divisible by `ℓ` as in `IntegralWord`.
Each letter gives a Hermite move on a repeated box whose matrix
reduces to the identity. Conjugation by `IdTrip.rematch` removes the
node offsets and lets us compose the repairs using bounds on
individual shifts alone. This gives the padded version of the
congruence bridge in §9.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open scoped Pointwise
open Real (log)
open BoxAux Hermite

/-! ## Batching and composition -/

/-! ## The padded list -/

section

variable {p : Params} {L : ℝ} {m ν : ℕ}

private theorem ec83087_3436_1_217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)

private theorem ec83087_3436_1_218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)

private theorem ec83087_3436_1_219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)

private theorem ec83087_3436_1_220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_80 (ec83087_3436_1_215 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)

private theorem ec83087_3436_1_221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_222 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_78 (ec83087_3436_1_213 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_78 (ec83087_3436_1_11 p) (ec83087_3436_1_213 p L) (ec83087_3436_1_220 p L)

private theorem ec83087_3436_1_233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_76 (ec83087_3436_1_211 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_76 (ec83087_3436_1_58 p) (ec83087_3436_1_211 p L) (ec83087_3436_1_232 p L)

private theorem ec83087_3436_1_234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_75 (ec83087_3436_1_209 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_75 ec83087_3436_1_79 (ec83087_3436_1_209 p L) (ec83087_3436_1_233 p L)

private theorem ec83087_3436_1_235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_74 (ec83087_3436_1_207 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_74 (ec83087_3436_1_70 p) (ec83087_3436_1_207 p L) (ec83087_3436_1_234 p L)

private theorem ec83087_3436_1_236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_72 (ec83087_3436_1_206 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_72 (ec83087_3436_1_56 p) (ec83087_3436_1_206 p L) (ec83087_3436_1_235 p L)

private theorem ec83087_3436_1_237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_71 (ec83087_3436_1_202 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_71 (ec83087_3436_1_69 p) (ec83087_3436_1_202 p L) (ec83087_3436_1_236 p L)

private theorem ec83087_3436_1_238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_68 (ec83087_3436_1_201 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_68 (ec83087_3436_1_27 p) (ec83087_3436_1_201 p L) (ec83087_3436_1_237 p L)

private theorem ec83087_3436_1_242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_63 (ec83087_3436_1_197 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_63 (ec83087_3436_1_66 p) (ec83087_3436_1_197 p L) (ec83087_3436_1_238 p L)

private theorem ec83087_3436_1_249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_55 (ec83087_3436_1_192 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_55 (ec83087_3436_1_67 p) (ec83087_3436_1_192 p L) (ec83087_3436_1_242 p L)

private theorem ec83087_3436_1_255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_51 (ec83087_3436_1_191 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_51 (ec83087_3436_1_31 p) (ec83087_3436_1_191 p L) (ec83087_3436_1_249 p L)

private theorem ec83087_3436_1_260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_46 (ec83087_3436_1_180 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_46 (ec83087_3436_1_65 p) (ec83087_3436_1_180 p L) (ec83087_3436_1_255 p L)

private theorem ec83087_3436_1_264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_45 (ec83087_3436_1_159 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_45 (ec83087_3436_1_54 p) (ec83087_3436_1_159 L) (ec83087_3436_1_260 p L)

private theorem ec83087_3436_1_268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_44 ec83087_3436_1_10 (ec83087_3436_1_146 L) (ec83087_3436_1_264 p L)

private theorem ec83087_3436_1_269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_44 (ec83087_3436_1_146 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_44 ec83087_3436_1_10 (ec83087_3436_1_146 L) (ec83087_3436_1_264 p L)

private theorem ec83087_3436_1_270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) ec83087_3436_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_44 ec83087_3436_1_10 (ec83087_3436_1_146 L) (ec83087_3436_1_264 p L)

private theorem ec83087_3436_1_272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) (Nat.mul (nat_lit 256) ec83087_3436_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_227 p L ec83087_3436_1_10 ec83087_3436_1_105 (nat_lit 256) (ec83087_3436_1_270 p L)

private theorem ec83087_3436_1_273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_10)) (Nat.mul (nat_lit 10) ec83087_3436_1_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_223 p L ec83087_3436_1_10 ec83087_3436_1_104 (nat_lit 10) (ec83087_3436_1_268 p L)

private theorem ec83087_3436_1_274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_38 (ec83087_3436_1_141 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_38 ec83087_3436_1_9 (ec83087_3436_1_141 L) (ec83087_3436_1_269 p L)

private theorem ec83087_3436_1_275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_38) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_38 ec83087_3436_1_9 (ec83087_3436_1_141 L) (ec83087_3436_1_269 p L)

private theorem ec83087_3436_1_276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) ec83087_3436_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_38) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_38 ec83087_3436_1_9 (ec83087_3436_1_141 L) (ec83087_3436_1_269 p L)

private theorem ec83087_3436_1_280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_36 (ec83087_3436_1_118 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_36 ec83087_3436_1_13 (ec83087_3436_1_118 L) (ec83087_3436_1_274 p L)

private theorem ec83087_3436_1_281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_36) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_36 ec83087_3436_1_13 (ec83087_3436_1_118 L) (ec83087_3436_1_274 p L)

private theorem ec83087_3436_1_282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) ec83087_3436_1_9 ec83087_3436_1_102 → @Eq Real ec83087_3436_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_108 ec83087_3436_1_102) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_221 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_10) ec83087_3436_1_9 ec83087_3436_1_108 ec83087_3436_1_102 (ec83087_3436_1_273 p L)

private theorem ec83087_3436_1_284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_13)) (Nat.mul (nat_lit 10) ec83087_3436_1_98) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_223 p L ec83087_3436_1_13 ec83087_3436_1_98 (nat_lit 10) (ec83087_3436_1_281 p L)

private theorem ec83087_3436_1_286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) ec83087_3436_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_29) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_29 ec83087_3436_1_12 (ec83087_3436_1_96 L) (ec83087_3436_1_280 p L)

private theorem ec83087_3436_1_287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_29 (ec83087_3436_1_96 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_29 ec83087_3436_1_12 (ec83087_3436_1_96 L) (ec83087_3436_1_280 p L)

private theorem ec83087_3436_1_293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_14) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_14 ec83087_3436_1_53 (ec83087_3436_1_48 L) (ec83087_3436_1_287 p L)

private theorem ec83087_3436_1_294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_9) ec83087_3436_1_101 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9)) (Nat.add ec83087_3436_1_100 ec83087_3436_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_3436_1_216 p L) ec83087_3436_1_25 ec83087_3436_1_9 ec83087_3436_1_100 ec83087_3436_1_101 (ec83087_3436_1_284 p L)

private theorem ec83087_3436_1_304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53)) (Nat.mul (nat_lit 594) ec83087_3436_1_91) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_223 p L ec83087_3436_1_53 ec83087_3436_1_91 (nat_lit 594) (ec83087_3436_1_293 p L)

private theorem ec83087_3436_1_311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) ec83087_3436_1_107 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_97 ec83087_3436_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_222 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) ec83087_3436_1_97 ec83087_3436_1_107 (ec83087_3436_1_304 p L)

private theorem ec83087_3436_1_340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real ec83087_3436_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_108 ec83087_3436_1_102) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_282 p L (ec83087_3436_1_276 p L)

private theorem ec83087_3436_1_341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_108 ec83087_3436_1_102) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_340 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec83087_3436_1_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9)) (Nat.add ec83087_3436_1_100 ec83087_3436_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_294 p L (ec83087_3436_1_275 p L)

private theorem ec83087_3436_1_349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) ec83087_3436_1_12 ec83087_3436_1_93 → @Eq Real ec83087_3436_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_153 ec83087_3436_1_93) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_221 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9) ec83087_3436_1_12 ec83087_3436_1_153 ec83087_3436_1_93 (ec83087_3436_1_346 p L)

private theorem ec83087_3436_1_350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_97 ec83087_3436_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_311 p L (ec83087_3436_1_272 p L)

private theorem ec83087_3436_1_351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_97 ec83087_3436_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_350 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec83087_3436_1_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real ec83087_3436_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_153 ec83087_3436_1_93) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_349 p L (ec83087_3436_1_286 p L)

private theorem ec83087_3436_1_373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_153 ec83087_3436_1_93) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_372 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

end

private theorem ec83087_7351_1g4_6 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec83087_7351_1g4_28 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_7351_1g4_6 p).2.2.2.2.2.1

private theorem ec83087_7351_1g4_39 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec83087_7351_1g4_31 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec83087_7351_1g4_31 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_7351_1g4_31

private theorem ec83087_7351_1g4_43 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g4_22 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_7351_1g4_22 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g4_22 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_7351_1g4_22 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_7351_1g4_22 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_7351_1g4_22 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g4_22 p) → @LE.le Real Real.instLE (ec83087_7351_1g4_22 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_7351_1g4_22 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_7351_1g4_22 p)

private theorem ec83087_7351_1g4_62 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g4_7 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_7351_1g4_7 p) ec83087_7351_1g4_21)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_7351_1g4_7 p) ec83087_7351_1g4_21)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_7351_1g4_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_7351_1g4_7 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g4_7 p) → @LE.le Real Real.instLE (ec83087_7351_1g4_7 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_7351_1g4_7 p) ec83087_7351_1g4_21) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_7351_1g4_7 p) ec83087_7351_1g4_21 ((by decide +kernel))).2

private theorem ec83087_7351_1g4_65 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g4_22 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_7351_1g4_22 p) ec83087_7351_1g4_27)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_7351_1g4_22 p) ec83087_7351_1g4_27)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_7351_1g4_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_7351_1g4_22 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g4_22 p) → @LE.le Real Real.instLE (ec83087_7351_1g4_22 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_7351_1g4_22 p) ec83087_7351_1g4_27) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_7351_1g4_43 p ec83087_7351_1g4_27 ((by decide +kernel))).2

private theorem ec83087_7351_1g4_82 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_7351_1g4_74 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_7351_1g4_74 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g4_74 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_7351_1g4_74 p))) (And (@LT.lt Real Real.instLT (ec83087_7351_1g4_74 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec83087_7351_1g4_74 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g4_74 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_7351_1g4_74 p))) (@LE.le Real Real.instLE (ec83087_7351_1g4_74 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec83087_7351_1g4_74 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_7351_1g4_74 p)

private theorem ec83087_7351_1g4_87 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_7351_1g4_81 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_7351_1g4_81 p))) (ec83087_7351_1g4_81 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_7351_1g4_81 p)

private theorem ec83087_7351_1g4_88 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_7351_1g4_79 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_7351_1g4_79 p))) (ec83087_7351_1g4_79 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_7351_1g4_79 p)

private theorem ec83087_7351_1g4_101 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec83087_7351_1g4_68 ec83087_7351_1g4_16) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec83087_7351_1g4_16) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec83087_7351_1g4_16) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec83087_7351_1g4_68 ec83087_7351_1g4_16 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec83087_7351_1g4_111 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g4_108 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g4_108 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec83087_7351_1g4_108 p)

private theorem ec83087_7351_1g4_120 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec83087_7351_1g4_73 (ec83087_7351_1g4_80 p)) (ec83087_7351_1g4_80 p) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_7351_1g4_73 (ec83087_7351_1g4_80 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))

private theorem ec83087_7351_1g4_126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_7351_1g4_122 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_7351_1g4_122 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g4_122 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_7351_1g4_122 p))) (And (@LT.lt Real Real.instLT (ec83087_7351_1g4_122 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec83087_7351_1g4_122 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g4_122 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_7351_1g4_122 p))) (@LE.le Real Real.instLE (ec83087_7351_1g4_122 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec83087_7351_1g4_122 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_7351_1g4_122 p)

private theorem ec83087_7351_1g4_131 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g4_127 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g4_127 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec83087_7351_1g4_127 p)

private theorem ec83087_7351_1g4_140 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_7351_1g4_24 ec83087_7351_1g4_130 ec83087_7351_1g4_24 ec83087_7351_1g4_130 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec83087_7351_1g4_24 ec83087_7351_1g4_130

private theorem ec83087_7351_1g4_142 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_7351_1g4_24 ec83087_7351_1g4_130 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_7351_1g4_24 ec83087_7351_1g4_130) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_24 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec83087_7351_1g4_24 ec83087_7351_1g4_130

private theorem ec83087_7351_1g4_145 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_7351_1g4_24 ec83087_7351_1g4_130 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_7351_1g4_24 ec83087_7351_1g4_130) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_24 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec83087_7351_1g4_24 ec83087_7351_1g4_130

private theorem ec83087_7351_1g4_172 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g4_127 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g4_89 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g4_127 p) (ec83087_7351_1g4_89 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g4_127 p) → @LT.lt Real Real.instLT (ec83087_7351_1g4_89 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g4_127 p) (ec83087_7351_1g4_89 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_7351_1g4_127 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g4_89 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g4_127 p) (ec83087_7351_1g4_89 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_7351_1g4_127 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec83087_7351_1g4_89 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g4_127 p) (ec83087_7351_1g4_89 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g4_127 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g4_89 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g4_127 p) (ec83087_7351_1g4_89 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g4_127 p) → @LE.le Real Real.instLE (ec83087_7351_1g4_89 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g4_127 p) (ec83087_7351_1g4_89 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_7351_1g4_127 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g4_89 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g4_127 p) (ec83087_7351_1g4_89 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_7351_1g4_127 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_7351_1g4_89 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g4_127 p) (ec83087_7351_1g4_89 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g4_127 p) → @LE.le Real Real.instLE (ec83087_7351_1g4_127 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g4_127 p) (ec83087_7351_1g4_89 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g4_89 p) → @LE.le Real Real.instLE (ec83087_7351_1g4_89 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g4_127 p) (ec83087_7351_1g4_89 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g4_127 p) (ec83087_7351_1g4_89 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g4_127 p) (ec83087_7351_1g4_89 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_7351_1g4_127 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_7351_1g4_89 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g4_127 p) (ec83087_7351_1g4_89 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g4_127 p) (ec83087_7351_1g4_89 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_7351_1g4_127 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_7351_1g4_89 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_7351_1g4_127 p) (ec83087_7351_1g4_89 p)

private theorem ec83087_7351_1g4_188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_7351_1g4_19 (ec83087_7351_1g4_179 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_7351_1g4_19 (ec83087_7351_1g4_179 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_19 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 12) ec83087_7351_1g4_19 (ec83087_7351_1g4_179 p)

private theorem ec83087_7351_1g4_189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_7351_1g4_19 (ec83087_7351_1g4_179 p) ec83087_7351_1g4_19 (ec83087_7351_1g4_179 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 12) ec83087_7351_1g4_19 (ec83087_7351_1g4_179 p)

private theorem ec83087_7351_1g4_192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_7351_1g4_19 (ec83087_7351_1g4_179 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_7351_1g4_19 (ec83087_7351_1g4_179 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_19 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 12) ec83087_7351_1g4_19 (ec83087_7351_1g4_179 p)

private theorem ec83087_7351_1g4_208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec83087_7351_1g4_108 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec83087_7351_1g4_89 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_7351_1g4_108 p) (ec83087_7351_1g4_89 p) Bool.false (nat_lit 1) (nat_lit 0) (ec83087_7351_1g4_39 (ec83087_7351_1g4_89 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

private theorem ec83087_7351_1g4_253 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_7351_1g4_24 ec83087_7351_1g4_130 ec83087_7351_1g4_3 ec83087_7351_1g4_56 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec83087_7351_1g4_24 ec83087_7351_1g4_130 ec83087_7351_1g4_3 ec83087_7351_1g4_109 ec83087_7351_1g4_56 ec83087_7351_1g4_140

private theorem ec83087_7351_1g4_289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_7351_1g4_19 (ec83087_7351_1g4_179 p) ec83087_7351_1g4_2 (ec83087_7351_1g4_99 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 12) ec83087_7351_1g4_19 (ec83087_7351_1g4_179 p) ec83087_7351_1g4_2 (ec83087_7351_1g4_122 p) (ec83087_7351_1g4_99 p) (ec83087_7351_1g4_189 p)

private theorem ec83087_7351_1g4_336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1057069793762412062005468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1057069793762412062005468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1057069793762412062005468) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)

private theorem ec83087_7351_1g4_337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1057069793762412062005468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1057069793762412062005468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1057069793762412062005468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)

private theorem ec83087_7351_1g4_338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1057069793762412062005468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1057069793762412062005468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1057069793762412062005468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)

private theorem ec83087_7351_1g4_339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)

private theorem ec83087_7351_1g4_340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_7351_1g4_335 p)

private theorem ec83087_7351_1g4_341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_7351_1g4_335 p)

private theorem ec83087_7351_1g4_342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_7351_1g4_335 p)

private theorem ec83087_7351_1g4_343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_7351_1g4_335 p)

private theorem ec83087_7351_1g4_344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_7351_1g4_335 p)

private theorem ec83087_7351_1g4_345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_7351_1g4_335 p)

private theorem ec83087_7351_1g4_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_7351_1g4_335 p)

private theorem ec83087_7351_1g4_347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_7351_1g4_335 p)

private theorem ec83087_7351_1g4_348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_7351_1g4_335 p)

private theorem ec83087_7351_1g4_349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec83087_7351_1g4_335 p)

private theorem ec83087_7351_1g4_350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_7351_1g4_335 p)

private theorem ec83087_7351_1g4_351 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_7351_1g4_109 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec83087_7351_1g4_24 ec83087_7351_1g4_130 (Nat.add ec83087_7351_1g4_59 ec83087_7351_1g4_71) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_7351_1g4_109 (nat_lit 0) (ec83087_7351_1g4_30 ec83087_7351_1g4_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_7351_1g4_141) (ec83087_7351_1g4_142 ec83087_7351_1g4_3 ec83087_7351_1g4_109 ec83087_7351_1g4_56 ec83087_7351_1g4_140) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_7351_1g4_141 ec83087_7351_1g4_59 ec83087_7351_1g4_71 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_7351_1g4_141 ec83087_7351_1g4_50 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_7351_1g4_141 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_7351_1g4_31 (nat_lit 0) ec83087_7351_1g4_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_7351_1g4_141) (ec83087_7351_1g4_145 (nat_lit 1) ec83087_7351_1g4_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_7351_1g4_253) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_7351_1g4_141 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec83087_7351_1g4_31) ec83087_7351_1g4_109 ec83087_7351_1g4_46 ec83087_7351_1g4_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_7351_1g4_141 ec83087_7351_1g4_31 ec83087_7351_1g4_37 (nat_lit 10000000000) (ec83087_7351_1g4_142 (nat_lit 1) ec83087_7351_1g4_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_7351_1g4_253)) (ec83087_7351_1g4_145 ec83087_7351_1g4_3 ec83087_7351_1g4_109 ec83087_7351_1g4_56 ec83087_7351_1g4_140) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_7351_1g4_109 ec83087_7351_1g4_31 Bool.false (nat_lit 10000000000) (nat_lit 0) ec83087_7351_1g4_101)))

private theorem ec83087_7351_1g4_352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_7351_1g4_22 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_7351_1g4_109 (ec83087_7351_1g4_22 p) ec83087_7351_1g4_351 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec83087_7351_1g4_353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_7351_1g4_22 p) ec83087_7351_1g4_27) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_7351_1g4_65 p).1 (ec83087_7351_1g4_352 p)

private theorem ec83087_7351_1g4_354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_7351_1g4_74 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_7351_1g4_82 p).2.1 ((ec83087_7351_1g4_62 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_7351_1g4_22 p) (ec83087_7351_1g4_7 p) (ec83087_7351_1g4_352 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_7351_1g4_7 p) (ec83087_7351_1g4_22 p) (ec83087_7351_1g4_28 p))))

private theorem ec83087_7351_1g4_357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_7351_1g4_122 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_7351_1g4_126 p).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 12) ec83087_7351_1g4_19 (ec83087_7351_1g4_179 p) (Nat.add ec83087_7351_1g4_58 ec83087_7351_1g4_72) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_7351_1g4_122 p) (nat_lit 0) (ec83087_7351_1g4_29 ec83087_7351_1g4_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_7351_1g4_190 p)) (ec83087_7351_1g4_188 p ec83087_7351_1g4_2 (ec83087_7351_1g4_122 p) (ec83087_7351_1g4_99 p) (ec83087_7351_1g4_189 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_7351_1g4_190 p) ec83087_7351_1g4_58 ec83087_7351_1g4_72 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_7351_1g4_190 p) ec83087_7351_1g4_49 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_7351_1g4_190 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_7351_1g4_80 p) (nat_lit 0) ec83087_7351_1g4_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_7351_1g4_190 p)) (ec83087_7351_1g4_192 p (nat_lit 1) (ec83087_7351_1g4_80 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_7351_1g4_289 p)) (ec83087_7351_1g4_353 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_7351_1g4_190 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_7351_1g4_80 p)) (ec83087_7351_1g4_122 p) ec83087_7351_1g4_47 ec83087_7351_1g4_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_7351_1g4_190 p) (ec83087_7351_1g4_80 p) ec83087_7351_1g4_42 (nat_lit 2) (ec83087_7351_1g4_188 p (nat_lit 1) (ec83087_7351_1g4_80 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_7351_1g4_289 p))) (ec83087_7351_1g4_192 p ec83087_7351_1g4_2 (ec83087_7351_1g4_122 p) (ec83087_7351_1g4_99 p) (ec83087_7351_1g4_189 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_7351_1g4_122 p) (ec83087_7351_1g4_80 p) Bool.false (nat_lit 2) (nat_lit 0) (ec83087_7351_1g4_120 p)))))

private theorem ec83087_7351_1g4_358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_132 (ec83087_7351_1g4_331 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_132 (ec83087_7351_1g4_78 p) (ec83087_7351_1g4_331 p) (ec83087_7351_1g4_339 p)

private theorem ec83087_7351_1g4_359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_128 (ec83087_7351_1g4_330 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_128 (ec83087_7351_1g4_77 p) (ec83087_7351_1g4_330 p) (ec83087_7351_1g4_358 p)

private theorem ec83087_7351_1g4_360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_93 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_124) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_124 (ec83087_7351_1g4_93 p) (ec83087_7351_1g4_329 p) (ec83087_7351_1g4_359 p)

private theorem ec83087_7351_1g4_361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_124 (ec83087_7351_1g4_329 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_124 (ec83087_7351_1g4_93 p) (ec83087_7351_1g4_329 p) (ec83087_7351_1g4_359 p)

private theorem ec83087_7351_1g4_362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (ec83087_7351_1g4_93 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_124) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_124 (ec83087_7351_1g4_93 p) (ec83087_7351_1g4_329 p) (ec83087_7351_1g4_359 p)

private theorem ec83087_7351_1g4_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_77 p)) ec83087_7351_1g4_225 → @Eq Real (ec83087_7351_1g4_93 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_77 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_222 ec83087_7351_1g4_225) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_341 p (ec83087_7351_1g4_93 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_77 p)) ec83087_7351_1g4_222 ec83087_7351_1g4_225 (ec83087_7351_1g4_360 p)

private theorem ec83087_7351_1g4_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_121 (ec83087_7351_1g4_328 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_121 (ec83087_7351_1g4_96 p) (ec83087_7351_1g4_328 p) (ec83087_7351_1g4_361 p)

private theorem ec83087_7351_1g4_365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_96 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_121) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_121 (ec83087_7351_1g4_96 p) (ec83087_7351_1g4_328 p) (ec83087_7351_1g4_361 p)

private theorem ec83087_7351_1g4_366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (ec83087_7351_1g4_96 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_121) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_121 (ec83087_7351_1g4_96 p) (ec83087_7351_1g4_328 p) (ec83087_7351_1g4_361 p)

private theorem ec83087_7351_1g4_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (ec83087_7351_1g4_125 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_119) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_119 (ec83087_7351_1g4_125 p) (ec83087_7351_1g4_326 p) (ec83087_7351_1g4_364 p)

private theorem ec83087_7351_1g4_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_125 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_119) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_119 (ec83087_7351_1g4_125 p) (ec83087_7351_1g4_326 p) (ec83087_7351_1g4_364 p)

private theorem ec83087_7351_1g4_369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_119 (ec83087_7351_1g4_326 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_119 (ec83087_7351_1g4_125 p) (ec83087_7351_1g4_326 p) (ec83087_7351_1g4_364 p)

private theorem ec83087_7351_1g4_370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_125 p))) ec83087_7351_1g4_216 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_349 p (ec83087_7351_1g4_125 p) ec83087_7351_1g4_216 (ec83087_7351_1g4_367 p)

private theorem ec83087_7351_1g4_371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g4_92 p) ec83087_7351_1g4_11) ec83087_7351_1g4_228 → @Eq Real (ec83087_7351_1g4_125 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g4_92 p) ec83087_7351_1g4_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_217 ec83087_7351_1g4_228) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_341 p (ec83087_7351_1g4_125 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g4_92 p) ec83087_7351_1g4_11) ec83087_7351_1g4_217 ec83087_7351_1g4_228 (ec83087_7351_1g4_368 p)

private theorem ec83087_7351_1g4_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_41 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_117) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_117 (ec83087_7351_1g4_41 p) (ec83087_7351_1g4_324 p) (ec83087_7351_1g4_369 p)

private theorem ec83087_7351_1g4_373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (ec83087_7351_1g4_41 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_117) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_117 (ec83087_7351_1g4_41 p) (ec83087_7351_1g4_324 p) (ec83087_7351_1g4_369 p)

private theorem ec83087_7351_1g4_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_117 (ec83087_7351_1g4_324 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_117 (ec83087_7351_1g4_41 p) (ec83087_7351_1g4_324 p) (ec83087_7351_1g4_369 p)

private theorem ec83087_7351_1g4_375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (ec83087_7351_1g4_133 p) ec83087_7351_1g4_198 → @Eq Real (ec83087_7351_1g4_133 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_125 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_216 ec83087_7351_1g4_198) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_350 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_125 p)) (ec83087_7351_1g4_133 p) ec83087_7351_1g4_216 ec83087_7351_1g4_198 (ec83087_7351_1g4_370 p)

private theorem ec83087_7351_1g4_376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g4_93 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_77 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_222 ec83087_7351_1g4_225) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_363 p (ec83087_7351_1g4_338 p ec83087_7351_1g4_128 (ec83087_7351_1g4_77 p) (ec83087_7351_1g4_330 p) (ec83087_7351_1g4_358 p))

private theorem ec83087_7351_1g4_377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_222 ec83087_7351_1g4_225) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_376 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_7351_1g4_70 p)).1

private theorem ec83087_7351_1g4_378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_7351_1g4_41 p))) (Nat.mul (nat_lit 10000) ec83087_7351_1g4_215) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_342 p (ec83087_7351_1g4_41 p) ec83087_7351_1g4_215 (nat_lit 10000) (ec83087_7351_1g4_372 p)

private theorem ec83087_7351_1g4_379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (ec83087_7351_1g4_91 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_116 (ec83087_7351_1g4_91 p) (ec83087_7351_1g4_322 p) (ec83087_7351_1g4_374 p)

private theorem ec83087_7351_1g4_380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_116 (ec83087_7351_1g4_322 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_116 (ec83087_7351_1g4_91 p) (ec83087_7351_1g4_322 p) (ec83087_7351_1g4_374 p)

private theorem ec83087_7351_1g4_381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_91 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_116 (ec83087_7351_1g4_91 p) (ec83087_7351_1g4_322 p) (ec83087_7351_1g4_374 p)

private theorem ec83087_7351_1g4_382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g4_96 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_78 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_226 ec83087_7351_1g4_219) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_350 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_78 p)) (ec83087_7351_1g4_96 p) ec83087_7351_1g4_226 ec83087_7351_1g4_219 (ec83087_7351_1g4_349 p (ec83087_7351_1g4_78 p) ec83087_7351_1g4_226 (ec83087_7351_1g4_337 p ec83087_7351_1g4_132 (ec83087_7351_1g4_78 p) (ec83087_7351_1g4_331 p) (ec83087_7351_1g4_339 p))) (ec83087_7351_1g4_366 p)

private theorem ec83087_7351_1g4_383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_226 ec83087_7351_1g4_219) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_382 p (ec83087_7351_1g4_82 p).1

private theorem ec83087_7351_1g4_384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec83087_7351_1g4_276) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_276 Bool.false (nat_lit 3199) (ec83087_7351_1g4_377 p)

private theorem ec83087_7351_1g4_385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (ec83087_7351_1g4_91 p) ec83087_7351_1g4_211 → @Eq Real (ec83087_7351_1g4_91 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_7351_1g4_41 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_218 ec83087_7351_1g4_211) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_350 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_7351_1g4_41 p)) (ec83087_7351_1g4_91 p) ec83087_7351_1g4_218 ec83087_7351_1g4_211 (ec83087_7351_1g4_378 p)

private theorem ec83087_7351_1g4_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7351_1g4_91 p))) (Nat.mul (nat_lit 65536) ec83087_7351_1g4_212) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_342 p (ec83087_7351_1g4_91 p) ec83087_7351_1g4_212 (nat_lit 65536) (ec83087_7351_1g4_381 p)

private theorem ec83087_7351_1g4_387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec83087_7351_1g4_277) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_277 Bool.false (nat_lit 3199) (ec83087_7351_1g4_383 p)

private theorem ec83087_7351_1g4_388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) ec83087_7351_1g4_280 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_279 ec83087_7351_1g4_280) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_348 p ec83087_7351_1g4_279 ec83087_7351_1g4_280 Bool.false Bool.false (ec83087_7351_1g4_384 p)

private theorem ec83087_7351_1g4_389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (ec83087_7351_1g4_40 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_114) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_114 (ec83087_7351_1g4_40 p) (ec83087_7351_1g4_321 p) (ec83087_7351_1g4_380 p)

private theorem ec83087_7351_1g4_390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_114 (ec83087_7351_1g4_321 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_114 (ec83087_7351_1g4_40 p) (ec83087_7351_1g4_321 p) (ec83087_7351_1g4_380 p)

private theorem ec83087_7351_1g4_391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_40 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_114) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_114 (ec83087_7351_1g4_40 p) (ec83087_7351_1g4_321 p) (ec83087_7351_1g4_380 p)

private theorem ec83087_7351_1g4_392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g4_81 p) ec83087_7351_1g4_45) ec83087_7351_1g4_236 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7351_1g4_91 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g4_81 p) ec83087_7351_1g4_45) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_213 ec83087_7351_1g4_236) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_347 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7351_1g4_91 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g4_81 p) ec83087_7351_1g4_45) ec83087_7351_1g4_213 ec83087_7351_1g4_236 (ec83087_7351_1g4_386 p)

private theorem ec83087_7351_1g4_393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec83087_7351_1g4_40 p)) (Nat.mul (nat_lit 3) ec83087_7351_1g4_205) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_346 p (ec83087_7351_1g4_40 p) ec83087_7351_1g4_205 (nat_lit 3) (ec83087_7351_1g4_389 p)

private theorem ec83087_7351_1g4_394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_7351_1g4_40 p))) (Nat.mul (nat_lit 300) ec83087_7351_1g4_204) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_342 p (ec83087_7351_1g4_40 p) ec83087_7351_1g4_204 (nat_lit 300) (ec83087_7351_1g4_391 p)

private theorem ec83087_7351_1g4_395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_110 (ec83087_7351_1g4_320 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_110 (ec83087_7351_1g4_90 p) (ec83087_7351_1g4_320 p) (ec83087_7351_1g4_390 p)

private theorem ec83087_7351_1g4_396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_110 (ec83087_7351_1g4_90 p) (ec83087_7351_1g4_320 p) (ec83087_7351_1g4_390 p)

private theorem ec83087_7351_1g4_397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (ec83087_7351_1g4_90 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_110 (ec83087_7351_1g4_90 p) (ec83087_7351_1g4_320 p) (ec83087_7351_1g4_390 p)

private theorem ec83087_7351_1g4_398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (ec83087_7351_1g4_90 p) ec83087_7351_1g4_200 → @Eq Real (ec83087_7351_1g4_90 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_7351_1g4_40 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_207 ec83087_7351_1g4_200) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_350 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_7351_1g4_40 p)) (ec83087_7351_1g4_90 p) ec83087_7351_1g4_207 ec83087_7351_1g4_200 (ec83087_7351_1g4_394 p)

private theorem ec83087_7351_1g4_399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7351_1g4_90 p))) (Nat.mul (nat_lit 65536) ec83087_7351_1g4_202) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_342 p (ec83087_7351_1g4_90 p) ec83087_7351_1g4_202 (nat_lit 65536) (ec83087_7351_1g4_396 p)

private theorem ec83087_7351_1g4_400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_106 (ec83087_7351_1g4_318 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_106 (ec83087_7351_1g4_133 p) (ec83087_7351_1g4_318 p) (ec83087_7351_1g4_395 p)

private theorem ec83087_7351_1g4_401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (ec83087_7351_1g4_133 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_106) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_106 (ec83087_7351_1g4_133 p) (ec83087_7351_1g4_318 p) (ec83087_7351_1g4_395 p)

private theorem ec83087_7351_1g4_402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_133 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_106) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_106 (ec83087_7351_1g4_133 p) (ec83087_7351_1g4_318 p) (ec83087_7351_1g4_395 p)

private theorem ec83087_7351_1g4_403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g4_79 p) ec83087_7351_1g4_45) ec83087_7351_1g4_234 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7351_1g4_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g4_79 p) ec83087_7351_1g4_45) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_203 ec83087_7351_1g4_234) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_347 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7351_1g4_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g4_79 p) ec83087_7351_1g4_45) ec83087_7351_1g4_203 ec83087_7351_1g4_234 (ec83087_7351_1g4_399 p)

private theorem ec83087_7351_1g4_404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_96 p)) ec83087_7351_1g4_220 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g4_133 p) (ec83087_7351_1g4_96 p))) (Nat.add ec83087_7351_1g4_197 ec83087_7351_1g4_220) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_343 p (ec83087_7351_1g4_133 p) (ec83087_7351_1g4_96 p) ec83087_7351_1g4_197 ec83087_7351_1g4_220 (ec83087_7351_1g4_402 p)

private theorem ec83087_7351_1g4_405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_103 (ec83087_7351_1g4_315 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_103 (ec83087_7351_1g4_206 p) (ec83087_7351_1g4_315 p) (ec83087_7351_1g4_400 p)

private theorem ec83087_7351_1g4_406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (ec83087_7351_1g4_206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_103 (ec83087_7351_1g4_206 p) (ec83087_7351_1g4_315 p) (ec83087_7351_1g4_400 p)

private theorem ec83087_7351_1g4_407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_206 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_103 (ec83087_7351_1g4_206 p) (ec83087_7351_1g4_315 p) (ec83087_7351_1g4_400 p)

private theorem ec83087_7351_1g4_408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (ec83087_7351_1g4_112 p) ec83087_7351_1g4_166 → @LT.lt Real Real.instLT (ec83087_7351_1g4_206 p) (ec83087_7351_1g4_112 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_195 ec83087_7351_1g4_166) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_347 p (ec83087_7351_1g4_206 p) (ec83087_7351_1g4_112 p) ec83087_7351_1g4_195 ec83087_7351_1g4_166 (ec83087_7351_1g4_407 p)

private theorem ec83087_7351_1g4_409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (ec83087_7351_1g4_13 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_102) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_102 (ec83087_7351_1g4_13 p) (ec83087_7351_1g4_313 p) (ec83087_7351_1g4_405 p)

private theorem ec83087_7351_1g4_410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_102 (ec83087_7351_1g4_313 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_102 (ec83087_7351_1g4_13 p) (ec83087_7351_1g4_313 p) (ec83087_7351_1g4_405 p)

private theorem ec83087_7351_1g4_411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_13 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_102) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_102 (ec83087_7351_1g4_13 p) (ec83087_7351_1g4_313 p) (ec83087_7351_1g4_405 p)

private theorem ec83087_7351_1g4_412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_7351_1g4_13 p))) (Nat.mul (nat_lit 80) ec83087_7351_1g4_193) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_342 p (ec83087_7351_1g4_13 p) ec83087_7351_1g4_193 (nat_lit 80) (ec83087_7351_1g4_411 p)

private theorem ec83087_7351_1g4_413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_100 (ec83087_7351_1g4_312 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_100 (ec83087_7351_1g4_81 p) (ec83087_7351_1g4_312 p) (ec83087_7351_1g4_410 p)

private theorem ec83087_7351_1g4_414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_81 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_100) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_100 (ec83087_7351_1g4_81 p) (ec83087_7351_1g4_312 p) (ec83087_7351_1g4_410 p)

private theorem ec83087_7351_1g4_415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (ec83087_7351_1g4_81 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_100) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_100 (ec83087_7351_1g4_81 p) (ec83087_7351_1g4_312 p) (ec83087_7351_1g4_410 p)

private theorem ec83087_7351_1g4_416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (ec83087_7351_1g4_77 p) ec83087_7351_1g4_223 → @Eq Real (ec83087_7351_1g4_77 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_7351_1g4_13 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_194 ec83087_7351_1g4_223) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_350 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_7351_1g4_13 p)) (ec83087_7351_1g4_77 p) ec83087_7351_1g4_194 ec83087_7351_1g4_223 (ec83087_7351_1g4_412 p)

private theorem ec83087_7351_1g4_417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) ec83087_7351_1g4_45 ec83087_7351_1g4_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g4_81 p) ec83087_7351_1g4_45) (Nat.add ec83087_7351_1g4_187 ec83087_7351_1g4_148) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_340 p (ec83087_7351_1g4_81 p) ec83087_7351_1g4_45 ec83087_7351_1g4_187 ec83087_7351_1g4_148 (ec83087_7351_1g4_415 p)

private theorem ec83087_7351_1g4_418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (ec83087_7351_1g4_95 p) ec83087_7351_1g4_184 → @Eq Real (ec83087_7351_1g4_95 p) (ec83087_7351_1g4_81 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_186 ec83087_7351_1g4_184) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_350 p (ec83087_7351_1g4_81 p) (ec83087_7351_1g4_95 p) ec83087_7351_1g4_186 ec83087_7351_1g4_184 (ec83087_7351_1g4_414 p)

private theorem ec83087_7351_1g4_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_98 (ec83087_7351_1g4_308 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_98 (ec83087_7351_1g4_95 p) (ec83087_7351_1g4_308 p) (ec83087_7351_1g4_413 p)

private theorem ec83087_7351_1g4_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (ec83087_7351_1g4_95 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_98) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_98 (ec83087_7351_1g4_95 p) (ec83087_7351_1g4_308 p) (ec83087_7351_1g4_413 p)

private theorem ec83087_7351_1g4_421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_95 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_98) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_98 (ec83087_7351_1g4_95 p) (ec83087_7351_1g4_308 p) (ec83087_7351_1g4_413 p)

private theorem ec83087_7351_1g4_422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (ec83087_7351_1g4_13 p) ec83087_7351_1g4_191 → @LE.le Real Real.instLE (ec83087_7351_1g4_95 p) (ec83087_7351_1g4_13 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_183 ec83087_7351_1g4_191) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_345 p (ec83087_7351_1g4_95 p) (ec83087_7351_1g4_13 p) ec83087_7351_1g4_183 ec83087_7351_1g4_191 (ec83087_7351_1g4_421 p)

private theorem ec83087_7351_1g4_423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_79 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_97) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_97 (ec83087_7351_1g4_79 p) (ec83087_7351_1g4_305 p) (ec83087_7351_1g4_419 p)

private theorem ec83087_7351_1g4_424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (ec83087_7351_1g4_79 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_97) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_97 (ec83087_7351_1g4_79 p) (ec83087_7351_1g4_305 p) (ec83087_7351_1g4_419 p)

private theorem ec83087_7351_1g4_425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_97 (ec83087_7351_1g4_305 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_97 (ec83087_7351_1g4_79 p) (ec83087_7351_1g4_305 p) (ec83087_7351_1g4_419 p)

private theorem ec83087_7351_1g4_426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) ec83087_7351_1g4_45 ec83087_7351_1g4_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g4_79 p) ec83087_7351_1g4_45) (Nat.add ec83087_7351_1g4_182 ec83087_7351_1g4_148) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_340 p (ec83087_7351_1g4_79 p) ec83087_7351_1g4_45 ec83087_7351_1g4_182 ec83087_7351_1g4_148 (ec83087_7351_1g4_424 p)

private theorem ec83087_7351_1g4_427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (ec83087_7351_1g4_94 p) ec83087_7351_1g4_175 → @Eq Real (ec83087_7351_1g4_94 p) (ec83087_7351_1g4_79 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_181 ec83087_7351_1g4_175) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_350 p (ec83087_7351_1g4_79 p) (ec83087_7351_1g4_94 p) ec83087_7351_1g4_181 ec83087_7351_1g4_175 (ec83087_7351_1g4_423 p)

private theorem ec83087_7351_1g4_428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (ec83087_7351_1g4_94 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_84) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_84 (ec83087_7351_1g4_94 p) (ec83087_7351_1g4_302 p) (ec83087_7351_1g4_425 p)

private theorem ec83087_7351_1g4_429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_94 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_84) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_84 (ec83087_7351_1g4_94 p) (ec83087_7351_1g4_302 p) (ec83087_7351_1g4_425 p)

private theorem ec83087_7351_1g4_430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_84 (ec83087_7351_1g4_302 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_84 (ec83087_7351_1g4_94 p) (ec83087_7351_1g4_302 p) (ec83087_7351_1g4_425 p)

private theorem ec83087_7351_1g4_431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (ec83087_7351_1g4_41 p) ec83087_7351_1g4_214 → @LE.le Real Real.instLE (ec83087_7351_1g4_94 p) (ec83087_7351_1g4_41 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_178 ec83087_7351_1g4_214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_345 p (ec83087_7351_1g4_94 p) (ec83087_7351_1g4_41 p) ec83087_7351_1g4_178 ec83087_7351_1g4_214 (ec83087_7351_1g4_429 p)

private theorem ec83087_7351_1g4_432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7351_1g4_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_75) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_75 ec83087_7351_1g4_15 (ec83087_7351_1g4_297 p) (ec83087_7351_1g4_430 p)

private theorem ec83087_7351_1g4_433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_75 (ec83087_7351_1g4_297 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_75 ec83087_7351_1g4_15 (ec83087_7351_1g4_297 p) (ec83087_7351_1g4_430 p)

private theorem ec83087_7351_1g4_434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) ec83087_7351_1g4_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_75) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_75 ec83087_7351_1g4_15 (ec83087_7351_1g4_297 p) (ec83087_7351_1g4_430 p)

private theorem ec83087_7351_1g4_435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g4_91 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_7351_1g4_41 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_218 ec83087_7351_1g4_211) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_385 p (ec83087_7351_1g4_379 p)

private theorem ec83087_7351_1g4_436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_218 ec83087_7351_1g4_211) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_435 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_7351_1g4_23 p) ec83087_7351_1g4_20 ((by decide +kernel))).2.2.1

private theorem ec83087_7351_1g4_437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g4_133 p) (ec83087_7351_1g4_96 p))) (Nat.add ec83087_7351_1g4_197 ec83087_7351_1g4_220) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_404 p (ec83087_7351_1g4_365 p)

private theorem ec83087_7351_1g4_438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g4_77 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_7351_1g4_13 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_194 ec83087_7351_1g4_223) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_416 p (ec83087_7351_1g4_337 p ec83087_7351_1g4_128 (ec83087_7351_1g4_77 p) (ec83087_7351_1g4_330 p) (ec83087_7351_1g4_358 p))

private theorem ec83087_7351_1g4_439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_194 ec83087_7351_1g4_223) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_438 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_7351_1g4_26 ((by decide +kernel))).2.2.1

private theorem ec83087_7351_1g4_440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_7351_1g4_15)) (Nat.mul (nat_lit 10) ec83087_7351_1g4_173) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_342 p ec83087_7351_1g4_15 ec83087_7351_1g4_173 (nat_lit 10) (ec83087_7351_1g4_432 p)

private theorem ec83087_7351_1g4_441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_7351_1g4_15) (Nat.mul (nat_lit 256) ec83087_7351_1g4_174) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_346 p ec83087_7351_1g4_15 ec83087_7351_1g4_174 (nat_lit 256) (ec83087_7351_1g4_434 p)

private theorem ec83087_7351_1g4_442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 16777215999)) ec83087_7351_1g4_273) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_273 Bool.false (nat_lit 16777215999) (ec83087_7351_1g4_436 p)

private theorem ec83087_7351_1g4_443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_69 (ec83087_7351_1g4_295 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_69 ec83087_7351_1g4_14 (ec83087_7351_1g4_295 p) (ec83087_7351_1g4_433 p)

private theorem ec83087_7351_1g4_444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7351_1g4_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_69 ec83087_7351_1g4_14 (ec83087_7351_1g4_295 p) (ec83087_7351_1g4_433 p)

private theorem ec83087_7351_1g4_445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) ec83087_7351_1g4_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_69 ec83087_7351_1g4_14 (ec83087_7351_1g4_295 p) (ec83087_7351_1g4_433 p)

private theorem ec83087_7351_1g4_446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (ec83087_7351_1g4_185 p) ec83087_7351_1g4_163 → @Eq Real (ec83087_7351_1g4_185 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g4_133 p) (ec83087_7351_1g4_96 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_270 ec83087_7351_1g4_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_350 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g4_133 p) (ec83087_7351_1g4_96 p)) (ec83087_7351_1g4_185 p) ec83087_7351_1g4_270 ec83087_7351_1g4_163 (ec83087_7351_1g4_437 p)

private theorem ec83087_7351_1g4_447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec83087_7351_1g4_272) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_272 Bool.false (nat_lit 3199) (ec83087_7351_1g4_439 p)

private theorem ec83087_7351_1g4_448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) ec83087_7351_1g4_14 ec83087_7351_1g4_170 → @Eq Real ec83087_7351_1g4_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_7351_1g4_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_177 ec83087_7351_1g4_170) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_350 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_7351_1g4_15) ec83087_7351_1g4_14 ec83087_7351_1g4_177 ec83087_7351_1g4_170 (ec83087_7351_1g4_440 p)

private theorem ec83087_7351_1g4_449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_279 ec83087_7351_1g4_280) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_388 p (ec83087_7351_1g4_387 p)

private theorem ec83087_7351_1g4_450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) ec83087_7351_1g4_271 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_275 ec83087_7351_1g4_271) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_348 p ec83087_7351_1g4_275 ec83087_7351_1g4_271 Bool.false Bool.false (ec83087_7351_1g4_442 p)

private theorem ec83087_7351_1g4_451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_66 (ec83087_7351_1g4_293 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_66 ec83087_7351_1g4_12 (ec83087_7351_1g4_293 p) (ec83087_7351_1g4_443 p)

private theorem ec83087_7351_1g4_452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7351_1g4_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_66) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_66 ec83087_7351_1g4_12 (ec83087_7351_1g4_293 p) (ec83087_7351_1g4_443 p)

private theorem ec83087_7351_1g4_453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) ec83087_7351_1g4_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_66) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_66 ec83087_7351_1g4_12 (ec83087_7351_1g4_293 p) (ec83087_7351_1g4_443 p)

private theorem ec83087_7351_1g4_454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) ec83087_7351_1g4_261 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_274 ec83087_7351_1g4_261) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_348 p ec83087_7351_1g4_274 ec83087_7351_1g4_261 Bool.false Bool.false (ec83087_7351_1g4_447 p)

private theorem ec83087_7351_1g4_455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g4_133 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_125 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_216 ec83087_7351_1g4_198) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_375 p (ec83087_7351_1g4_401 p)

private theorem ec83087_7351_1g4_456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_216 ec83087_7351_1g4_198) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_455 p (ec83087_7351_1g4_126 p).1

private theorem ec83087_7351_1g4_457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) ec83087_7351_1g4_113 ec83087_7351_1g4_165 → @Eq Real ec83087_7351_1g4_113 ec83087_7351_1g4_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_168 ec83087_7351_1g4_165) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_350 p ec83087_7351_1g4_12 ec83087_7351_1g4_113 ec83087_7351_1g4_168 ec83087_7351_1g4_165 (ec83087_7351_1g4_452 p)

private theorem ec83087_7351_1g4_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_63 (ec83087_7351_1g4_287 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_63 (ec83087_7351_1g4_112 p) (ec83087_7351_1g4_287 p) (ec83087_7351_1g4_451 p)

private theorem ec83087_7351_1g4_459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_63 (ec83087_7351_1g4_112 p) (ec83087_7351_1g4_287 p) (ec83087_7351_1g4_451 p)

private theorem ec83087_7351_1g4_460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (ec83087_7351_1g4_112 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_63 (ec83087_7351_1g4_112 p) (ec83087_7351_1g4_287 p) (ec83087_7351_1g4_451 p)

private theorem ec83087_7351_1g4_461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) ec83087_7351_1g4_303 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_306 ec83087_7351_1g4_303) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_348 p ec83087_7351_1g4_306 ec83087_7351_1g4_303 Bool.false Bool.false (ec83087_7351_1g4_449 p)

private theorem ec83087_7351_1g4_462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec83087_7351_1g4_266) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_266 Bool.false (nat_lit 3199) (ec83087_7351_1g4_456 p)

private theorem ec83087_7351_1g4_463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (ec83087_7351_1g4_93 p) ec83087_7351_1g4_221 → @Eq Real (ec83087_7351_1g4_112 p) (ec83087_7351_1g4_93 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_167 ec83087_7351_1g4_221) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_341 p (ec83087_7351_1g4_112 p) (ec83087_7351_1g4_93 p) ec83087_7351_1g4_167 ec83087_7351_1g4_221 (ec83087_7351_1g4_459 p)

private theorem ec83087_7351_1g4_464 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7351_1g4_113) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_61) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_61 ec83087_7351_1g4_113 (ec83087_7351_1g4_267 p) (ec83087_7351_1g4_458 p)

private theorem ec83087_7351_1g4_465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) ec83087_7351_1g4_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_61) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_61 ec83087_7351_1g4_113 (ec83087_7351_1g4_267 p) (ec83087_7351_1g4_458 p)

private theorem ec83087_7351_1g4_466 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_61 (ec83087_7351_1g4_267 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_61 ec83087_7351_1g4_113 (ec83087_7351_1g4_267 p) (ec83087_7351_1g4_458 p)

private theorem ec83087_7351_1g4_467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (ec83087_7351_1g4_185 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_54 (ec83087_7351_1g4_185 p) (ec83087_7351_1g4_209 p) (ec83087_7351_1g4_466 p)

private theorem ec83087_7351_1g4_468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_185 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_54 (ec83087_7351_1g4_185 p) (ec83087_7351_1g4_209 p) (ec83087_7351_1g4_466 p)

private theorem ec83087_7351_1g4_469 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_54 (ec83087_7351_1g4_209 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_54 (ec83087_7351_1g4_185 p) (ec83087_7351_1g4_209 p) (ec83087_7351_1g4_466 p)

private theorem ec83087_7351_1g4_470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (ec83087_7351_1g4_40 p) ec83087_7351_1g4_205 → @LE.le Real Real.instLE ec83087_7351_1g4_113 (ec83087_7351_1g4_40 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_164 ec83087_7351_1g4_205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_345 p ec83087_7351_1g4_113 (ec83087_7351_1g4_40 p) ec83087_7351_1g4_164 ec83087_7351_1g4_205 (ec83087_7351_1g4_464 p)

private theorem ec83087_7351_1g4_471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g4_90 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_7351_1g4_40 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_207 ec83087_7351_1g4_200) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_398 p (ec83087_7351_1g4_397 p)

private theorem ec83087_7351_1g4_472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_207 ec83087_7351_1g4_200) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_471 p (ec83087_7351_1g4_43 p ec83087_7351_1g4_25 ((by decide +kernel))).2.2.1

private theorem ec83087_7351_1g4_473 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) ec83087_7351_1g4_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_53) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_53 ec83087_7351_1g4_76 (ec83087_7351_1g4_158 p) (ec83087_7351_1g4_469 p)

private theorem ec83087_7351_1g4_474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_53 (ec83087_7351_1g4_158 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_53 ec83087_7351_1g4_76 (ec83087_7351_1g4_158 p) (ec83087_7351_1g4_469 p)

private theorem ec83087_7351_1g4_475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7351_1g4_76) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_53) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_53 ec83087_7351_1g4_76 (ec83087_7351_1g4_158 p) (ec83087_7351_1g4_469 p)

private theorem ec83087_7351_1g4_476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (ec83087_7351_1g4_206 p) ec83087_7351_1g4_196 → @Eq Real (ec83087_7351_1g4_206 p) (ec83087_7351_1g4_185 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_162 ec83087_7351_1g4_196) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_350 p (ec83087_7351_1g4_185 p) (ec83087_7351_1g4_206 p) ec83087_7351_1g4_162 ec83087_7351_1g4_196 (ec83087_7351_1g4_468 p)

private theorem ec83087_7351_1g4_477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 10995116277759999999)) ec83087_7351_1g4_265) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_265 Bool.false (nat_lit 10995116277759999999) (ec83087_7351_1g4_472 p)

private theorem ec83087_7351_1g4_478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_17 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_44 (ec83087_7351_1g4_17 p) (ec83087_7351_1g4_129 p) (ec83087_7351_1g4_474 p)

private theorem ec83087_7351_1g4_479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_44 (ec83087_7351_1g4_129 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_44 (ec83087_7351_1g4_17 p) (ec83087_7351_1g4_129 p) (ec83087_7351_1g4_474 p)

private theorem ec83087_7351_1g4_480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (ec83087_7351_1g4_17 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_44 (ec83087_7351_1g4_17 p) (ec83087_7351_1g4_129 p) (ec83087_7351_1g4_474 p)

private theorem ec83087_7351_1g4_481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_7351_1g4_76) (Nat.mul (nat_lit 100) ec83087_7351_1g4_157) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_346 p ec83087_7351_1g4_76 ec83087_7351_1g4_157 (nat_lit 100) (ec83087_7351_1g4_473 p)

private theorem ec83087_7351_1g4_482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_7351_1g4_76)) (Nat.mul (nat_lit 594) ec83087_7351_1g4_159) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_342 p ec83087_7351_1g4_76 ec83087_7351_1g4_159 (nat_lit 594) (ec83087_7351_1g4_475 p)

private theorem ec83087_7351_1g4_483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) ec83087_7351_1g4_11 ec83087_7351_1g4_149 → @Eq Real ec83087_7351_1g4_11 ec83087_7351_1g4_76 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_159 ec83087_7351_1g4_149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_350 p ec83087_7351_1g4_76 ec83087_7351_1g4_11 ec83087_7351_1g4_159 ec83087_7351_1g4_149 (ec83087_7351_1g4_475 p)

private theorem ec83087_7351_1g4_484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) ec83087_7351_1g4_304 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_269 ec83087_7351_1g4_304) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_348 p ec83087_7351_1g4_269 ec83087_7351_1g4_304 Bool.false Bool.false (ec83087_7351_1g4_477 p)

private theorem ec83087_7351_1g4_485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_18 (ec83087_7351_1g4_115 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_18 ec83087_7351_1g4_11 (ec83087_7351_1g4_115 p) (ec83087_7351_1g4_479 p)

private theorem ec83087_7351_1g4_486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7351_1g4_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_18) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_18 ec83087_7351_1g4_11 (ec83087_7351_1g4_115 p) (ec83087_7351_1g4_479 p)

private theorem ec83087_7351_1g4_487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) ec83087_7351_1g4_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_18) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_18 ec83087_7351_1g4_11 (ec83087_7351_1g4_115 p) (ec83087_7351_1g4_479 p)

private theorem ec83087_7351_1g4_488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec83087_7351_1g4_17 p)) (Nat.mul (nat_lit 7) ec83087_7351_1g4_153) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_346 p (ec83087_7351_1g4_17 p) ec83087_7351_1g4_153 (nat_lit 7) (ec83087_7351_1g4_480 p)

private theorem ec83087_7351_1g4_489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (ec83087_7351_1g4_40 p) ec83087_7351_1g4_205 → @Eq Real (ec83087_7351_1g4_17 p) (ec83087_7351_1g4_40 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_154 ec83087_7351_1g4_205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_341 p (ec83087_7351_1g4_17 p) (ec83087_7351_1g4_40 p) ec83087_7351_1g4_154 ec83087_7351_1g4_205 (ec83087_7351_1g4_478 p)

private theorem ec83087_7351_1g4_490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_7351_1g4_15) ec83087_7351_1g4_176 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_7351_1g4_76) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_7351_1g4_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_160 ec83087_7351_1g4_176) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_345 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_7351_1g4_76) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_7351_1g4_15) ec83087_7351_1g4_160 ec83087_7351_1g4_176 (ec83087_7351_1g4_482 p)

private theorem ec83087_7351_1g4_491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) ec83087_7351_1g4_8 ec83087_7351_1g4_55 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_336 p ec83087_7351_1g4_8 (ec83087_7351_1g4_92 p) ec83087_7351_1g4_55 (ec83087_7351_1g4_485 p)

private theorem ec83087_7351_1g4_492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (ec83087_7351_1g4_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 ec83087_7351_1g4_8) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p ec83087_7351_1g4_8 (ec83087_7351_1g4_92 p) ec83087_7351_1g4_55 (ec83087_7351_1g4_485 p)

private theorem ec83087_7351_1g4_493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g4_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 ec83087_7351_1g4_8) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p ec83087_7351_1g4_8 (ec83087_7351_1g4_92 p) ec83087_7351_1g4_55 (ec83087_7351_1g4_485 p)

private theorem ec83087_7351_1g4_494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_7351_1g4_11)) (Nat.mul (nat_lit 10) ec83087_7351_1g4_150) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_342 p ec83087_7351_1g4_11 ec83087_7351_1g4_150 (nat_lit 10) (ec83087_7351_1g4_486 p)

private theorem ec83087_7351_1g4_495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) ec83087_7351_1g4_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g4_134 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_337 p (nat_lit 1) ec83087_7351_1g4_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1057069793762412062005468)) (ec83087_7351_1g4_491 p)

private theorem ec83087_7351_1g4_496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7351_1g4_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g4_134 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_338 p (nat_lit 1) ec83087_7351_1g4_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1057069793762412062005468)) (ec83087_7351_1g4_491 p)

private theorem ec83087_7351_1g4_497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) ec83087_7351_1g4_11 ec83087_7351_1g4_149 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g4_92 p) ec83087_7351_1g4_11) (Nat.add ec83087_7351_1g4_143 ec83087_7351_1g4_149) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_340 p (ec83087_7351_1g4_92 p) ec83087_7351_1g4_11 ec83087_7351_1g4_143 ec83087_7351_1g4_149 (ec83087_7351_1g4_492 p)

private theorem ec83087_7351_1g4_498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7351_1g4_14) ec83087_7351_1g4_171 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_7351_1g4_34 ec83087_7351_1g4_14)) (Nat.add ec83087_7351_1g4_152 ec83087_7351_1g4_171) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_343 p ec83087_7351_1g4_34 ec83087_7351_1g4_14 ec83087_7351_1g4_152 ec83087_7351_1g4_171 (ec83087_7351_1g4_494 p)

private theorem ec83087_7351_1g4_499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec83087_7351_1g4_40 p)) ec83087_7351_1g4_210 → @Eq Real (ec83087_7351_1g4_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec83087_7351_1g4_40 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_144 ec83087_7351_1g4_210) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_341 p (ec83087_7351_1g4_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec83087_7351_1g4_40 p)) ec83087_7351_1g4_144 ec83087_7351_1g4_210 (ec83087_7351_1g4_493 p)

private theorem ec83087_7351_1g4_500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g4_112 p) (ec83087_7351_1g4_93 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_167 ec83087_7351_1g4_221) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_463 p (ec83087_7351_1g4_362 p)

private theorem ec83087_7351_1g4_501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_167 ec83087_7351_1g4_221) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_500 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec83087_7351_1g4_105 p) (ec83087_7351_1g4_83 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_7351_1g4_105 p) (ec83087_7351_1g4_83 p) Bool.false (nat_lit 1) (nat_lit 0) (ec83087_7351_1g4_39 (ec83087_7351_1g4_83 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)))

private theorem ec83087_7351_1g4_502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_7351_1g4_94 p) (ec83087_7351_1g4_41 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_178 ec83087_7351_1g4_214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_431 p (ec83087_7351_1g4_373 p)

private theorem ec83087_7351_1g4_503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_178 ec83087_7351_1g4_214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_502 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_7351_1g4_86 p) (ec83087_7351_1g4_23 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1 (ec83087_7351_1g4_88 p).1)

private theorem ec83087_7351_1g4_504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_7351_1g4_31)) (Nat.mul (nat_lit 69) ec83087_7351_1g4_138) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_342 p ec83087_7351_1g4_31 ec83087_7351_1g4_138 (nat_lit 69) (ec83087_7351_1g4_496 p)

private theorem ec83087_7351_1g4_505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_7351_1g4_31) (Nat.mul (nat_lit 1048576) ec83087_7351_1g4_137) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_346 p ec83087_7351_1g4_31 ec83087_7351_1g4_137 (nat_lit 1048576) (ec83087_7351_1g4_495 p)

private theorem ec83087_7351_1g4_506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec83087_7351_1g4_260) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_260 Bool.false (nat_lit 3199) (ec83087_7351_1g4_501 p)

private theorem ec83087_7351_1g4_507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 167772159999999)) ec83087_7351_1g4_262) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_262 Bool.false (nat_lit 167772159999999) (ec83087_7351_1g4_503 p)

private theorem ec83087_7351_1g4_508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_7351_1g4_31 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add (nat_lit 0) ec83087_7351_1g4_137) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_347 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_7351_1g4_31 (nat_lit 0) ec83087_7351_1g4_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_7351_1g4_335 p)) (ec83087_7351_1g4_495 p)

private theorem ec83087_7351_1g4_509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add (nat_lit 0) ec83087_7351_1g4_137) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_508 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec83087_7351_1g4_510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g4_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec83087_7351_1g4_17 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_227 ec83087_7351_1g4_156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_341 p (ec83087_7351_1g4_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec83087_7351_1g4_17 p)) ec83087_7351_1g4_227 ec83087_7351_1g4_156 (ec83087_7351_1g4_338 p ec83087_7351_1g4_132 (ec83087_7351_1g4_78 p) (ec83087_7351_1g4_331 p) (ec83087_7351_1g4_339 p)) (ec83087_7351_1g4_488 p)

private theorem ec83087_7351_1g4_511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_227 ec83087_7351_1g4_156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_510 p (ec83087_7351_1g4_62 p).2.1

private theorem ec83087_7351_1g4_512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_7351_1g4_76) ec83087_7351_1g4_161 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_7351_1g4_31) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_7351_1g4_76) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_146 ec83087_7351_1g4_161) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_347 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_7351_1g4_31) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_7351_1g4_76) ec83087_7351_1g4_146 ec83087_7351_1g4_161 (ec83087_7351_1g4_504 p)

private theorem ec83087_7351_1g4_513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 75394027712407403808666)) ec83087_7351_1g4_147) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_147 Bool.true (nat_lit 75394027712407403808666) (ec83087_7351_1g4_509 p)

private theorem ec83087_7351_1g4_514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec83087_7351_1g4_259) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_259 Bool.false (nat_lit 3199) (ec83087_7351_1g4_511 p)

private theorem ec83087_7351_1g4_515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) ec83087_7351_1g4_258 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_264 ec83087_7351_1g4_258) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_348 p ec83087_7351_1g4_264 ec83087_7351_1g4_258 Bool.false Bool.false (ec83087_7351_1g4_507 p)

private theorem ec83087_7351_1g4_516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) ec83087_7351_1g4_231 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_151 ec83087_7351_1g4_231) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_348 p ec83087_7351_1g4_151 ec83087_7351_1g4_231 Bool.true Bool.true (ec83087_7351_1g4_513 p)

private theorem ec83087_7351_1g4_517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_7351_1g4_95 p) (ec83087_7351_1g4_13 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_183 ec83087_7351_1g4_191) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_422 p (ec83087_7351_1g4_409 p)

private theorem ec83087_7351_1g4_518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_183 ec83087_7351_1g4_191) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_517 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_7351_1g4_85 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_7351_1g4_6 p).1 (ec83087_7351_1g4_87 p).1)

private theorem ec83087_7351_1g4_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 255999)) ec83087_7351_1g4_256) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_256 Bool.false (nat_lit 255999) (ec83087_7351_1g4_518 p)

private theorem ec83087_7351_1g4_520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g4_95 p) (ec83087_7351_1g4_81 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_186 ec83087_7351_1g4_184) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_418 p (ec83087_7351_1g4_420 p)

private theorem ec83087_7351_1g4_521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_186 ec83087_7351_1g4_184) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_520 p (ec83087_7351_1g4_87 p).2

private theorem ec83087_7351_1g4_522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 255999)) ec83087_7351_1g4_255) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_255 Bool.false (nat_lit 255999) (ec83087_7351_1g4_521 p)

private theorem ec83087_7351_1g4_523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec83087_7351_1g4_113 (ec83087_7351_1g4_40 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_164 ec83087_7351_1g4_205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_470 p (ec83087_7351_1g4_389 p)

private theorem ec83087_7351_1g4_524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_164 ec83087_7351_1g4_205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_523 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec83087_7351_1g4_109 (ec83087_7351_1g4_22 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec83087_7351_1g4_351)

private theorem ec83087_7351_1g4_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) ec83087_7351_1g4_263 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_257 ec83087_7351_1g4_263) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_348 p ec83087_7351_1g4_257 ec83087_7351_1g4_263 Bool.false Bool.false (ec83087_7351_1g4_522 p)

private theorem ec83087_7351_1g4_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 3298534883327999967999)) ec83087_7351_1g4_252) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_252 Bool.false (nat_lit 3298534883327999967999) (ec83087_7351_1g4_524 p)

private theorem ec83087_7351_1g4_527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g4_17 p) (ec83087_7351_1g4_40 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_154 ec83087_7351_1g4_205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_489 p (ec83087_7351_1g4_389 p)

private theorem ec83087_7351_1g4_528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_154 ec83087_7351_1g4_205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_527 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec83087_7351_1g4_7 p) (ec83087_7351_1g4_22 p) (ec83087_7351_1g4_28 p))

private theorem ec83087_7351_1g4_529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec83087_7351_1g4_206 p) (ec83087_7351_1g4_112 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_195 ec83087_7351_1g4_166) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_408 p (ec83087_7351_1g4_460 p)

private theorem ec83087_7351_1g4_530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) ec83087_7351_1g4_299 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_254 ec83087_7351_1g4_299) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_348 p ec83087_7351_1g4_254 ec83087_7351_1g4_299 Bool.false Bool.false (ec83087_7351_1g4_526 p)

private theorem ec83087_7351_1g4_531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g4_94 p) (ec83087_7351_1g4_79 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_181 ec83087_7351_1g4_175) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_427 p (ec83087_7351_1g4_428 p)

private theorem ec83087_7351_1g4_532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_181 ec83087_7351_1g4_175) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_531 p (ec83087_7351_1g4_88 p).2

private theorem ec83087_7351_1g4_533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 22399)) ec83087_7351_1g4_244) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_244 Bool.false (nat_lit 22399) (ec83087_7351_1g4_528 p)

private theorem ec83087_7351_1g4_534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 167772159999999)) ec83087_7351_1g4_248) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_248 Bool.false (nat_lit 167772159999999) (ec83087_7351_1g4_532 p)

private theorem ec83087_7351_1g4_535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) ec83087_7351_1g4_250 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_249 ec83087_7351_1g4_250) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_348 p ec83087_7351_1g4_249 ec83087_7351_1g4_250 Bool.false Bool.false (ec83087_7351_1g4_533 p)

private theorem ec83087_7351_1g4_536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g4_206 p) (ec83087_7351_1g4_185 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_162 ec83087_7351_1g4_196) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_476 p (ec83087_7351_1g4_406 p)

private theorem ec83087_7351_1g4_537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g4_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec83087_7351_1g4_40 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_144 ec83087_7351_1g4_210) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_499 p (ec83087_7351_1g4_393 p)

private theorem ec83087_7351_1g4_538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_144 ec83087_7351_1g4_210) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_537 p (ec83087_7351_1g4_65 p).2.1

private theorem ec83087_7351_1g4_539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_162 ec83087_7351_1g4_196) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_536 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec83087_7351_1g4_201 p) (ec83087_7351_1g4_180 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec83087_7351_1g4_127 p) (ec83087_7351_1g4_108 p) (ec83087_7351_1g4_89 p) (ec83087_7351_1g4_201 p) (ec83087_7351_1g4_180 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_q842 (ec83087_7351_1g4_139 p (ec83087_7351_1g4_108 p)) (ec83087_7351_1g4_201 p) (ec83087_7351_1g4_224 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec83087_7351_1g4_127 p) (ec83087_7351_1g4_108 p) (ec83087_7351_1g4_155 p) (ec83087_7351_1g4_123 p) (ec83087_7351_1g4_224 p) (ec83087_7351_1g4_131 p) (ec83087_7351_1g4_111 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec83087_7351_1g4_108 p) (ec83087_7351_1g4_155 p) ec83087_7351_1g4_31 (ec83087_7351_1g4_155 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_q842 (ec83087_7351_1g4_155 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec83087_7351_1g4_108 p) (ec83087_7351_1g4_127 p) (ec83087_7351_1g4_123 p) (ec83087_7351_1g4_155 p) (ec83087_7351_1g4_224 p) (ec83087_7351_1g4_111 p) (ec83087_7351_1g4_131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec83087_7351_1g4_108 p) ec83087_7351_1g4_31 (ec83087_7351_1g4_155 p) (ec83087_7351_1g4_155 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec83087_7351_1g4_155 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec83087_7351_1g4_180 p)) (ec83087_7351_1g4_208 p)))

private theorem ec83087_7351_1g4_540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec83087_7351_1g4_241) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_241 Bool.false (nat_lit 3199) (ec83087_7351_1g4_538 p)

private theorem ec83087_7351_1g4_541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec83087_7351_1g4_242) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_242 Bool.false (nat_lit 3199) (ec83087_7351_1g4_539 p)

private theorem ec83087_7351_1g4_542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) ec83087_7351_1g4_292 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_246 ec83087_7351_1g4_292) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_348 p ec83087_7351_1g4_246 ec83087_7351_1g4_292 Bool.false Bool.false (ec83087_7351_1g4_540 p)

private theorem ec83087_7351_1g4_543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec83087_7351_1g4_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_7351_1g4_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_177 ec83087_7351_1g4_170) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_448 p (ec83087_7351_1g4_445 p)

private theorem ec83087_7351_1g4_544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_177 ec83087_7351_1g4_170) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_543 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec83087_7351_1g4_545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 3298534883327999967999)) ec83087_7351_1g4_240) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_240 Bool.false (nat_lit 3298534883327999967999) (ec83087_7351_1g4_544 p)

private theorem ec83087_7351_1g4_546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) ec83087_7351_1g4_239 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_243 ec83087_7351_1g4_239) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_348 p ec83087_7351_1g4_243 ec83087_7351_1g4_239 Bool.false Bool.false (ec83087_7351_1g4_545 p)

private theorem ec83087_7351_1g4_547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_275 ec83087_7351_1g4_271) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_450 p (ec83087_7351_1g4_462 p)

private theorem ec83087_7351_1g4_548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g4_185 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g4_133 p) (ec83087_7351_1g4_96 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_270 ec83087_7351_1g4_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_446 p (ec83087_7351_1g4_467 p)

private theorem ec83087_7351_1g4_549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g4_81 p) ec83087_7351_1g4_45) (Nat.add ec83087_7351_1g4_187 ec83087_7351_1g4_148) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_417 p (ec83087_7351_1g4_505 p)

private theorem ec83087_7351_1g4_550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec83087_7351_1g4_113 ec83087_7351_1g4_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_168 ec83087_7351_1g4_165) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_457 p (ec83087_7351_1g4_465 p)

private theorem ec83087_7351_1g4_551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_168 ec83087_7351_1g4_165) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_550 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec83087_7351_1g4_109 Bool.false (nat_lit 10000000000) (nat_lit 1) ec83087_7351_1g4_101)

private theorem ec83087_7351_1g4_552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 3298534883327999967999)) ec83087_7351_1g4_235) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_235 Bool.false (nat_lit 3298534883327999967999) (ec83087_7351_1g4_551 p)

private theorem ec83087_7351_1g4_553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_7351_1g4_76) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_7351_1g4_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_160 ec83087_7351_1g4_176) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_490 p (ec83087_7351_1g4_441 p)

private theorem ec83087_7351_1g4_554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_160 ec83087_7351_1g4_176) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_553 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec83087_7351_1g4_555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g4_79 p) ec83087_7351_1g4_45) (Nat.add ec83087_7351_1g4_182 ec83087_7351_1g4_148) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_426 p (ec83087_7351_1g4_505 p)

private theorem ec83087_7351_1g4_556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) ec83087_7351_1g4_281 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_237 ec83087_7351_1g4_281) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_348 p ec83087_7351_1g4_237 ec83087_7351_1g4_281 Bool.false Bool.false (ec83087_7351_1g4_552 p)

private theorem ec83087_7351_1g4_557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 128849018879999998749)) ec83087_7351_1g4_238) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_238 Bool.false (nat_lit 128849018879999998749) (ec83087_7351_1g4_554 p)

private theorem ec83087_7351_1g4_558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_270 ec83087_7351_1g4_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_548 p ((ec83087_7351_1g4_172 p).2.2.2.2.2.2.2.2.2.2.1 ((ec83087_7351_1g4_172 p).1 (ec83087_7351_1g4_357 p) (ec83087_7351_1g4_354 p)))

private theorem ec83087_7351_1g4_559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_7351_1g4_34 ec83087_7351_1g4_14)) (Nat.add ec83087_7351_1g4_152 ec83087_7351_1g4_171) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_498 p (ec83087_7351_1g4_444 p)

private theorem ec83087_7351_1g4_560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec83087_7351_1g4_290) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_290 Bool.false (nat_lit 3199) (ec83087_7351_1g4_558 p)

private theorem ec83087_7351_1g4_561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) ec83087_7351_1g4_12 ec83087_7351_1g4_169 → @Eq Real ec83087_7351_1g4_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_7351_1g4_34 ec83087_7351_1g4_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_233 ec83087_7351_1g4_169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_350 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_7351_1g4_34 ec83087_7351_1g4_14) ec83087_7351_1g4_12 ec83087_7351_1g4_233 ec83087_7351_1g4_169 (ec83087_7351_1g4_559 p)

private theorem ec83087_7351_1g4_562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec83087_7351_1g4_11 ec83087_7351_1g4_76 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_159 ec83087_7351_1g4_149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_483 p (ec83087_7351_1g4_487 p)

private theorem ec83087_7351_1g4_563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_159 ec83087_7351_1g4_149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_562 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec83087_7351_1g4_564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_274 ec83087_7351_1g4_261) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_454 p (ec83087_7351_1g4_514 p)

private theorem ec83087_7351_1g4_565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 32985348833279999676799)) ec83087_7351_1g4_229) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_229 Bool.false (nat_lit 32985348833279999676799) (ec83087_7351_1g4_563 p)

private theorem ec83087_7351_1g4_566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) ec83087_7351_1g4_245 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_232 ec83087_7351_1g4_245) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_348 p ec83087_7351_1g4_232 ec83087_7351_1g4_245 Bool.false Bool.false (ec83087_7351_1g4_565 p)

private theorem ec83087_7351_1g4_567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g4_335 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g4_92 p) ec83087_7351_1g4_11) (Nat.add ec83087_7351_1g4_143 ec83087_7351_1g4_149) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_497 p (ec83087_7351_1g4_487 p)

private theorem ec83087_7351_1g4_568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_7351_1g4_31) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_7351_1g4_76) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_146 ec83087_7351_1g4_161) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_512 p (ec83087_7351_1g4_481 p)

private theorem ec83087_7351_1g4_569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_146 ec83087_7351_1g4_161) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_568 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec83087_7351_1g4_570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 1095216660479999989342)) ec83087_7351_1g4_230) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_230 Bool.true (nat_lit 1095216660479999989342) (ec83087_7351_1g4_569 p)

private theorem ec83087_7351_1g4_571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7351_1g4_91 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g4_81 p) ec83087_7351_1g4_45) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_213 ec83087_7351_1g4_236) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_392 p (ec83087_7351_1g4_549 p)

private theorem ec83087_7351_1g4_572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_213 ec83087_7351_1g4_236) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_571 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_7351_1g4_81 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_7351_1g4_23 p) ec83087_7351_1g4_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1)

private theorem ec83087_7351_1g4_573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 255999)) ec83087_7351_1g4_286) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_286 Bool.true (nat_lit 255999) (ec83087_7351_1g4_572 p)

private theorem ec83087_7351_1g4_574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7351_1g4_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g4_79 p) ec83087_7351_1g4_45) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_203 ec83087_7351_1g4_234) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_403 p (ec83087_7351_1g4_555 p)

private theorem ec83087_7351_1g4_575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_203 ec83087_7351_1g4_234) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_574 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_7351_1g4_79 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_7351_1g4_22 p) ec83087_7351_1g4_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)

private theorem ec83087_7351_1g4_576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 167772159999999)) ec83087_7351_1g4_284) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_284 Bool.true (nat_lit 167772159999999) (ec83087_7351_1g4_575 p)

private theorem ec83087_7351_1g4_577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g4_125 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g4_92 p) ec83087_7351_1g4_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_217 ec83087_7351_1g4_228) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_371 p (ec83087_7351_1g4_567 p)

private theorem ec83087_7351_1g4_578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) ec83087_7351_1g4_288 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_285 ec83087_7351_1g4_288) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_348 p ec83087_7351_1g4_285 ec83087_7351_1g4_288 Bool.true Bool.true (ec83087_7351_1g4_576 p)

private theorem ec83087_7351_1g4_579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_217 ec83087_7351_1g4_228) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_577 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec83087_7351_1g4_122 p) (ec83087_7351_1g4_80 p) Bool.false (nat_lit 2) (nat_lit 1) (ec83087_7351_1g4_120 p) ((by decide +kernel))).1 (ec83087_7351_1g4_353 p))

private theorem ec83087_7351_1g4_580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec83087_7351_1g4_282) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_282 Bool.false (nat_lit 3199) (ec83087_7351_1g4_579 p)

private theorem ec83087_7351_1g4_581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_264 ec83087_7351_1g4_258) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_515 p (ec83087_7351_1g4_519 p)

private theorem ec83087_7351_1g4_582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_257 ec83087_7351_1g4_263) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_525 p (ec83087_7351_1g4_506 p)

private theorem ec83087_7351_1g4_583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) ec83087_7351_1g4_291 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_283 ec83087_7351_1g4_291) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_348 p ec83087_7351_1g4_283 ec83087_7351_1g4_291 Bool.false Bool.false (ec83087_7351_1g4_580 p)

private theorem ec83087_7351_1g4_584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_269 ec83087_7351_1g4_304) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_484 p (ec83087_7351_1g4_547 p)

private theorem ec83087_7351_1g4_585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec83087_7351_1g4_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_7351_1g4_34 ec83087_7351_1g4_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_233 ec83087_7351_1g4_169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_561 p (ec83087_7351_1g4_453 p)

private theorem ec83087_7351_1g4_586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_233 ec83087_7351_1g4_169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_585 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec83087_7351_1g4_587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.mul (Nat.succ (nat_lit 3298534883327999967999)) ec83087_7351_1g4_278) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_344 p ec83087_7351_1g4_278 Bool.false (nat_lit 3298534883327999967999) (ec83087_7351_1g4_586 p)

private theorem ec83087_7351_1g4_588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) ec83087_7351_1g4_319 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_314 ec83087_7351_1g4_319) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_348 p ec83087_7351_1g4_314 ec83087_7351_1g4_319 Bool.false Bool.false (ec83087_7351_1g4_584 p)

private theorem ec83087_7351_1g4_589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_306 ec83087_7351_1g4_303) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_461 p (ec83087_7351_1g4_564 p)

private theorem ec83087_7351_1g4_590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_249 ec83087_7351_1g4_250) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_535 p (ec83087_7351_1g4_534 p)

private theorem ec83087_7351_1g4_591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) ec83087_7351_1g4_298 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_296 ec83087_7351_1g4_298) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_348 p ec83087_7351_1g4_296 ec83087_7351_1g4_298 Bool.false Bool.false (ec83087_7351_1g4_590 p)

private theorem ec83087_7351_1g4_592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_151 ec83087_7351_1g4_231) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_516 p (ec83087_7351_1g4_570 p)

private theorem ec83087_7351_1g4_593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_243 ec83087_7351_1g4_239) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_546 p (ec83087_7351_1g4_557 p)

private theorem ec83087_7351_1g4_594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_232 ec83087_7351_1g4_245) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_566 p (ec83087_7351_1g4_541 p)

private theorem ec83087_7351_1g4_595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_254 ec83087_7351_1g4_299) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_530 p (ec83087_7351_1g4_581 p)

private theorem ec83087_7351_1g4_596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) ec83087_7351_1g4_323 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_311 ec83087_7351_1g4_323) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_348 p ec83087_7351_1g4_311 ec83087_7351_1g4_323 Bool.false Bool.true (ec83087_7351_1g4_595 p)

private theorem ec83087_7351_1g4_597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_283 ec83087_7351_1g4_291) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_583 p (ec83087_7351_1g4_560 p)

private theorem ec83087_7351_1g4_598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_237 ec83087_7351_1g4_281) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_556 p (ec83087_7351_1g4_587 p)

private theorem ec83087_7351_1g4_599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) ec83087_7351_1g4_294 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_301 ec83087_7351_1g4_294) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_348 p ec83087_7351_1g4_301 ec83087_7351_1g4_294 Bool.false Bool.false (ec83087_7351_1g4_598 p)

private theorem ec83087_7351_1g4_600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_285 ec83087_7351_1g4_288) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_578 p (ec83087_7351_1g4_573 p)

private theorem ec83087_7351_1g4_601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) ec83087_7351_1g4_310 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_309 ec83087_7351_1g4_310) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_348 p ec83087_7351_1g4_309 ec83087_7351_1g4_310 Bool.true Bool.false (ec83087_7351_1g4_600 p)

private theorem ec83087_7351_1g4_602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_246 ec83087_7351_1g4_292) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_542 p (ec83087_7351_1g4_594 p)

private theorem ec83087_7351_1g4_603 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) ec83087_7351_1g4_316 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_307 ec83087_7351_1g4_316) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_348 p ec83087_7351_1g4_307 ec83087_7351_1g4_316 Bool.false Bool.false (ec83087_7351_1g4_602 p)

private theorem ec83087_7351_1g4_604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_296 ec83087_7351_1g4_298) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_591 p (ec83087_7351_1g4_582 p)

private theorem ec83087_7351_1g4_605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_314 ec83087_7351_1g4_319) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_588 p (ec83087_7351_1g4_589 p)

private theorem ec83087_7351_1g4_606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_301 ec83087_7351_1g4_294) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_599 p (ec83087_7351_1g4_593 p)

private theorem ec83087_7351_1g4_607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_309 ec83087_7351_1g4_310) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_601 p (ec83087_7351_1g4_597 p)

private theorem ec83087_7351_1g4_608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_311 ec83087_7351_1g4_323) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_596 p (ec83087_7351_1g4_607 p)

private theorem ec83087_7351_1g4_609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_307 ec83087_7351_1g4_316) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_603 p (ec83087_7351_1g4_606 p)

private theorem ec83087_7351_1g4_610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) ec83087_7351_1g4_334 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_327 ec83087_7351_1g4_334) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_348 p ec83087_7351_1g4_327 ec83087_7351_1g4_334 Bool.false Bool.true (ec83087_7351_1g4_609 p)

private theorem ec83087_7351_1g4_611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g4_335 p) (Nat.add ec83087_7351_1g4_327 ec83087_7351_1g4_334) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g4_610 p (ec83087_7351_1g4_608 p)

private theorem ec83087_7351_1g4_612_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec83087_7351_1g4_104 p) (ec83087_7351_1g4_199 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec83087_7351_1g4_104 p) (ec83087_7351_1g4_199 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 1057069793762412062005468) ec83087_7351_1g4_134 (ec83087_7351_1g4_333 p) (Nat.add ec83087_7351_1g4_355 ec83087_7351_1g4_356) (ec83087_7351_1g4_348 p ec83087_7351_1g4_355 ec83087_7351_1g4_356 Bool.true Bool.true (ec83087_7351_1g4_348 p ec83087_7351_1g4_325 ec83087_7351_1g4_332 Bool.true Bool.false (ec83087_7351_1g4_348 p ec83087_7351_1g4_300 ec83087_7351_1g4_317 Bool.true Bool.false (ec83087_7351_1g4_348 p ec83087_7351_1g4_251 ec83087_7351_1g4_268 Bool.true Bool.true (ec83087_7351_1g4_344 p ec83087_7351_1g4_247 Bool.true (nat_lit 3199) (ec83087_7351_1g4_529 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec83087_7351_1g4_201 p) (ec83087_7351_1g4_105 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec83087_7351_1g4_104 p) (ec83087_7351_1g4_199 p) h) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_7351_1g4_107 p) (ec83087_7351_1g4_127 p)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_7351_1g4_89 p) (ec83087_7351_1g4_108 p) (ec83087_7351_1g4_354 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_7351_1g4_108 p) (ec83087_7351_1g4_89 p) (ec83087_7351_1g4_208 p))) (ec83087_7351_1g4_357 p))))) (ec83087_7351_1g4_592 p)) (ec83087_7351_1g4_604 p)) (ec83087_7351_1g4_605 p)) (ec83087_7351_1g4_611 p)) ((by decide +kernel))

end OAI.NumberTheory.ABC.Effective.Fold
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.ec83087_7351_1g4_612_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.ec83087_7351_1g4_612_q842_oai
