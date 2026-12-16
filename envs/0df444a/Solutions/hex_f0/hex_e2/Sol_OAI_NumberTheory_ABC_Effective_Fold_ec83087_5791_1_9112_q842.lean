-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9112_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:54:35.435564+00:00
-- url     : https://prove2.me/submissions/08b04e3f-a233-4b67-baf5-239cf4bc2e76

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
import Definitions.hex_18.hex_73.Def_OAIQ842AE015
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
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
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_4e.hex_eb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_de.hex_35.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_77.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_q842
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

variable {P : PacketSys (G p.s ℤ)}
  (hL : p.X ^ 100 ≤ L) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
  (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν)

include hL hm fit

variable (hP : P.Strong p.σ.a p.q)
include hP

omit fit hP hm hL in
private theorem ec83087_5791_1_12 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_19 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (@LT.lt Real Real.instLT (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
private theorem ec83087_5791_1_39 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

omit fit hP hm hL in
private theorem ec83087_5791_1_140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_39 p).2

omit fit hP hm hL in
private theorem ec83087_5791_1_141 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_39 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)

omit fit hP hm hL in
private theorem ec83087_5791_1_145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_140 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_147 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false

omit fit hP hm hL in
private theorem ec83087_5791_1_151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
private theorem ec83087_5791_1_158 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_140 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_190 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec83087_5791_1_147 (nat_lit 0)

omit fit hP hm hL in
private theorem ec83087_5791_1_203 :
    ∀ (ν : Nat), @Eq Real (ec83087_5791_1_154 ν) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_154 ν) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec83087_5791_1_154 ν)

omit fit hP hm hL in
private theorem ec83087_5791_1_220 :
    ∀ (ν : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_154 ν) a) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_154 ν) c) :=
  fun (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec83087_5791_1_154 ν)

omit fit hP hm hL in
private theorem ec83087_5791_1_295 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 5) y) :=
  ec83087_5791_1_190 (nat_lit 5)

omit fit hP hm hL in
private theorem ec83087_5791_1_303 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec83087_5791_1_190 (nat_lit 64)

omit fit hP hm hL in
private theorem ec83087_5791_1_422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LE.le Real Real.instLE (ec83087_5791_1_205 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_5791_1_205 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_481 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_5791_1_551 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
private theorem ec83087_5791_1_577 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 s ec83087_5791_1_336 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
private theorem ec83087_5791_1_654 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_336 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
private theorem ec83087_5791_1_662 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_336 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
private theorem ec83087_5791_1_701 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec83087_5791_1_336 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
private theorem ec83087_5791_1_940 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_5791_1_949 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_5791_1_956 :
    @LE.le Real Real.instLE ec83087_5791_1_465 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec83087_5791_1_465 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)

omit fit hP hm hL in
private theorem ec83087_5791_1_964 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  ec83087_5791_1_940.1

omit fit hP hm hL in
private theorem ec83087_5791_1_965 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_222)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_222)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_222 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_222) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_151 p ec83087_5791_1_222 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_968 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_166)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_166)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_166 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_166) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_143 p ec83087_5791_1_166 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_164)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_164)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_164) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_151 p ec83087_5791_1_164 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1103 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_222)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_222 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_965 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_166)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_166 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_968 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_5791_1_248 p) ec83087_5791_1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1109 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_164)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_969 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_208)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_208)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_208 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LE.le Real Real.instLE (ec83087_5791_1_205 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_208) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_422 p ec83087_5791_1_208 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_248 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_248 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_248 p) → @LE.le Real Real.instLE (ec83087_5791_1_248 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_5791_1_248 p) ec83087_5791_1_163 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_248 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1183 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_208)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_208 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1182 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5791_1_1316 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5791_1_1316 p))) (ec83087_5791_1_1316 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_5791_1_1316 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5791_1_1315 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5791_1_1315 p))) (ec83087_5791_1_1315 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_5791_1_1315 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5791_1_1316 p))) (ec83087_5791_1_1316 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1330 p).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5791_1_1316 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1330 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5791_1_1315 p))) (ec83087_5791_1_1315 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1360 p).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5791_1_1315 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1360 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LT.lt Real Real.instLT (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1269 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1269 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1242 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) (ec83087_5791_1_1242 p) (ec83087_5791_1_145 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1269 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1269 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1430 p).2.2.2.2

omit fit hP hm hL in
private theorem ec83087_5791_1_1503 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec83087_5791_1_1271 (ec83087_5791_1_144 m)) (ec83087_5791_1_144 m) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_5791_1_1271 (ec83087_5791_1_144 m) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

omit fit hP hm hL in
private theorem ec83087_5791_1_1521 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec83087_5791_1_1271 ec83087_5791_1_169) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec83087_5791_1_169) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec83087_5791_1_169) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec83087_5791_1_1271 ec83087_5791_1_169 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

omit fit hP hm hL in
private theorem ec83087_5791_1_1555 :
    ∀ (m : Nat), @Eq Real (ec83087_5791_1_1525 m) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1525 m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec83087_5791_1_1525 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_1705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1315 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1315 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_5791_1_1315 p)).2.1 (ec83087_5791_1_1107 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1746 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_335 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561

omit fit hP hm hL in
private theorem ec83087_5791_1_1747 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 ec83087_5791_1_335 ec83087_5791_1_1561 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561

omit fit hP hm hL in
private theorem ec83087_5791_1_1748 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561

omit fit hP hm hL in
private theorem ec83087_5791_1_1752 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_335 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561

omit fit hP hm hL in
private theorem ec83087_5791_1_1758 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1744 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1744 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_1744

omit fit hP hm hL in
private theorem ec83087_5791_1_1760 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_1744 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_1744 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_1744

omit fit hP hm hL in
private theorem ec83087_5791_1_1775 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1744 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1744 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_1744

omit fit hP hm hL in
private theorem ec83087_5791_1_1812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1480 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.q p)).1 (ec83087_5791_1_19 p ec83087_5791_1_222 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 75))).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1834 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_249 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677

omit fit hP hm hL in
private theorem ec83087_5791_1_1836 :
    ∀ (m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1816 m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec83087_5791_1_1816 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_q842 (ec83087_5791_1_1816 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_1842 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 ec83087_5791_1_249 ec83087_5791_1_1677 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677

omit fit hP hm hL in
private theorem ec83087_5791_1_1848 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_249 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677

omit fit hP hm hL in
private theorem ec83087_5791_1_1859 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_1841

omit fit hP hm hL in
private theorem ec83087_5791_1_1871 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1841 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_1841

omit fit hP hm hL in
private theorem ec83087_5791_1_1929 :
    ∀ (m : Nat) (t : Int), @Eq Real (ec83087_5791_1_1889 m t) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1889 m t) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec83087_5791_1_1889 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_2047 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1341 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_5791_1_1378 p) (ec83087_5791_1_141 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2049 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1341 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_5791_1_1341 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_5791_1_141 p) (ec83087_5791_1_1378 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2064 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_638 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838

omit fit hP hm hL in
private theorem ec83087_5791_1_2068 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 ec83087_5791_1_638 ec83087_5791_1_1838 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838

omit fit hP hm hL in
private theorem ec83087_5791_1_2079 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_638 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838

omit fit hP hm hL in
private theorem ec83087_5791_1_2083 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838

omit fit hP hm hL in
private theorem ec83087_5791_1_2096 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_2066

omit fit hP hm hL in
private theorem ec83087_5791_1_2098 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_2066

omit fit hP hm hL in
private theorem ec83087_5791_1_2099 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_2066

omit fit hP hm hL in
private theorem ec83087_5791_1_2101 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_2066

omit fit hP hm hL in
private theorem ec83087_5791_1_2102 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_2066

omit fit hP hm hL in
private theorem ec83087_5791_1_2104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1355 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_248 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_5791_1_1355 p) (ec83087_5791_1_248 p) (ec83087_5791_1_12 p) (ec83087_5791_1_1376 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2105 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_426 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915

omit fit hP hm hL in
private theorem ec83087_5791_1_2110 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_366 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927

omit fit hP hm hL in
private theorem ec83087_5791_1_2117 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 ec83087_5791_1_426 ec83087_5791_1_1915 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915

omit fit hP hm hL in
private theorem ec83087_5791_1_2123 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915

omit fit hP hm hL in
private theorem ec83087_5791_1_2128 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 ec83087_5791_1_366 ec83087_5791_1_1927 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927

omit fit hP hm hL in
private theorem ec83087_5791_1_2152 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_426 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915

omit fit hP hm hL in
private theorem ec83087_5791_1_2157 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927

omit fit hP hm hL in
private theorem ec83087_5791_1_2165 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_366 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927

omit fit hP hm hL in
private theorem ec83087_5791_1_2170 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2140 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2140 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_2140

omit fit hP hm hL in
private theorem ec83087_5791_1_2172 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2140 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2140 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_2140

omit fit hP hm hL in
private theorem ec83087_5791_1_2174 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2140 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2140 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_2140

omit fit hP hm hL in
private theorem ec83087_5791_1_2175 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2109 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2109 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_2109

omit fit hP hm hL in
private theorem ec83087_5791_1_2181 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2109 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2109 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_2109

omit fit hP hm hL in
private theorem ec83087_5791_1_2190 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_227 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013

omit fit hP hm hL in
private theorem ec83087_5791_1_2198 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 ec83087_5791_1_227 ec83087_5791_1_2013 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013

omit fit hP hm hL in
private theorem ec83087_5791_1_2206 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_227 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013

omit fit hP hm hL in
private theorem ec83087_5791_1_2253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) ec83087_5791_1_349 (ec83087_5791_1_2053 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_349 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_349 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2281 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2281 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2281 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2281 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2281 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2281 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2281 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2368 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec83087_5791_1_1525 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) (ec83087_5791_1_144 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_5791_1_1525 m) (ec83087_5791_1_144 m) Bool.false (nat_lit 10) (nat_lit 0) (ec83087_5791_1_1503 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2424 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_5791_1_1654) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec83087_5791_1_1654 Bool.false (nat_lit 10000000000) (nat_lit 1) ec83087_5791_1_1521

omit fit hP hm hL in
private theorem ec83087_5791_1_2506 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_280) ec83087_5791_1_795 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280)) (Nat.mul n ec83087_5791_1_795) :=
  ec83087_5791_1_2096 ec83087_5791_1_280 ec83087_5791_1_795

omit fit hP hm hL in
private theorem ec83087_5791_1_2526 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_336 d) :=
  ec83087_5791_1_654 ec83087_5791_1_2310

omit fit hP hm hL in
private theorem ec83087_5791_1_2527 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_336 d) :=
  ec83087_5791_1_662 ec83087_5791_1_2310

omit fit hP hm hL in
private theorem ec83087_5791_1_2529 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 ec83087_5791_1_336 ec83087_5791_1_2310 :=
  ec83087_5791_1_577 ec83087_5791_1_2310

omit fit hP hm hL in
private theorem ec83087_5791_1_2531 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 d t :=
  ec83087_5791_1_551 ec83087_5791_1_2310

omit fit hP hm hL in
private theorem ec83087_5791_1_2540 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2530 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2530 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_2530

omit fit hP hm hL in
private theorem ec83087_5791_1_2561 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2530 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2530 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_2530

omit fit hP hm hL in
private theorem ec83087_5791_1_2577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) ec83087_5791_1_336 (ec83087_5791_1_2380 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_577 (ec83087_5791_1_2380 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_336 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_654 (ec83087_5791_1_2380 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_336 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_662 (ec83087_5791_1_2380 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_551 (ec83087_5791_1_2380 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2599 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2599 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2599 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2599 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2599 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2599 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2921 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) ec83087_5791_1_554 (ec83087_5791_1_2759 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2928 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_554 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2930 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_554 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2934 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2938 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2916 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2916 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2916 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2945 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2916 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2947 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2916 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2916 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2916 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2951 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2916 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2916 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2916 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2961 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2916 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3108 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 ec83087_5791_1_243 ec83087_5791_1_1284 :=
  ec83087_5791_1_1748 ec83087_5791_1_243 ec83087_5791_1_155 ec83087_5791_1_1284 ec83087_5791_1_1747

omit fit hP hm hL in
private theorem ec83087_5791_1_3310 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 ec83087_5791_1_60 ec83087_5791_1_766 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 ec83087_5791_1_60 ec83087_5791_1_1289 ec83087_5791_1_766 ec83087_5791_1_1842

omit fit hP hm hL in
private theorem ec83087_5791_1_3415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_166) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_968 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1242 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec83087_5791_1_969 p).1 (ec83087_5791_1_2047 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec83087_5791_1_1242 p) (ec83087_5791_1_145 p)))

omit fit hP hm hL in
private theorem ec83087_5791_1_3686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec83087_5791_1_2884 m ν t) (ec83087_5791_1_2095 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_2884 m ν t) (ec83087_5791_1_2095 p m ν ℓ)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec83087_5791_1_2884 m ν t) (ec83087_5791_1_2095 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3697 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 ec83087_5791_1_404 ec83087_5791_1_1545 :=
  ec83087_5791_1_2083 ec83087_5791_1_404 ec83087_5791_1_155 ec83087_5791_1_1545 ec83087_5791_1_2068

omit fit hP hm hL in
private theorem ec83087_5791_1_3747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_3738 p m ν ℓ t) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_3738 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_3738 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3759 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1256 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_5791_1_1256 p) (ec83087_5791_1_171 p) (ec83087_5791_1_158 p) (ec83087_5791_1_3415 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_171 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1256 p) (ec83087_5791_1_171 p) (ec83087_5791_1_3415 p) (ec83087_5791_1_158 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3764 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 ec83087_5791_1_188 ec83087_5791_1_1660 :=
  ec83087_5791_1_2157 ec83087_5791_1_188 ec83087_5791_1_146 ec83087_5791_1_1660 ec83087_5791_1_2128

omit fit hP hm hL in
private theorem ec83087_5791_1_3770 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_3738 p m ν ℓ t) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_3738 p m ν ℓ t))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_3738 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_5791_1_3738 p m ν ℓ t)).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_3774 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 ec83087_5791_1_210 ec83087_5791_1_1675 :=
  ec83087_5791_1_2123 ec83087_5791_1_210 ec83087_5791_1_153 ec83087_5791_1_1675 ec83087_5791_1_2117

omit fit hP hm hL in
private theorem ec83087_5791_1_3807 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 ec83087_5791_1_84 ec83087_5791_1_812 :=
  ec83087_5791_1_1748 ec83087_5791_1_84 ec83087_5791_1_153 ec83087_5791_1_812 ec83087_5791_1_3108

omit fit hP hm hL in
private theorem ec83087_5791_1_3810 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 ec83087_5791_1_14 ec83087_5791_1_903 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 ec83087_5791_1_14 ec83087_5791_1_1654 ec83087_5791_1_903 ec83087_5791_1_2198

omit fit hP hm hL in
private theorem ec83087_5791_1_3875 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) ec83087_5791_1_251 (ec83087_5791_1_1750 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2271 p ec83087_5791_1_251 (ec83087_5791_1_410 p) (ec83087_5791_1_1750 p) (ec83087_5791_1_2253 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3921 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p)) → @LT.lt Real Real.instLT (ec83087_5791_1_1534 p) (ec83087_5791_1_3738 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3929 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @LT.lt Real Real.instLT (ec83087_5791_1_1534 p) (ec83087_5791_1_3738 p m ν ℓ t) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1534 p) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1534 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_3738 p m ν ℓ t)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec83087_5791_1_1534 p) (ec83087_5791_1_3738 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4014 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 ec83087_5791_1_207 ec83087_5791_1_1280 :=
  ec83087_5791_1_2531 ec83087_5791_1_207 ec83087_5791_1_1693 ec83087_5791_1_1280 ec83087_5791_1_2529

omit fit hP hm hL in
private theorem ec83087_5791_1_4042 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) ec83087_5791_1_207 (ec83087_5791_1_1327 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2596 p ec83087_5791_1_207 ec83087_5791_1_1693 (ec83087_5791_1_1327 p) (ec83087_5791_1_2577 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4090 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @LT.lt Real Real.instLT (ec83087_5791_1_1534 p) (ec83087_5791_1_3738 p m ν ℓ t) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_3738 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1534 p) (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1812 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4111 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 ec83087_5791_1_195 ec83087_5791_1_1281 :=
  ec83087_5791_1_2083 ec83087_5791_1_195 ec83087_5791_1_146 ec83087_5791_1_1281 ec83087_5791_1_3697

omit fit hP hm hL in
private theorem ec83087_5791_1_4186 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 ec83087_5791_1_80 ec83087_5791_1_862 :=
  ec83087_5791_1_2157 ec83087_5791_1_80 ec83087_5791_1_1289 ec83087_5791_1_862 ec83087_5791_1_3764

omit fit hP hm hL in
private theorem ec83087_5791_1_4187 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 ec83087_5791_1_111 ec83087_5791_1_744 :=
  ec83087_5791_1_2123 ec83087_5791_1_111 ec83087_5791_1_1289 ec83087_5791_1_744 ec83087_5791_1_3774

omit fit hP hm hL in
private theorem ec83087_5791_1_4193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1430 p).1 (ec83087_5791_1_3760 p) ((ec83087_5791_1_965 p).1 (ec83087_5791_1_2047 p))

omit fit hP hm hL in
private theorem ec83087_5791_1_4268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) ec83087_5791_1_388 (ec83087_5791_1_2063 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2934 p ec83087_5791_1_388 ec83087_5791_1_1289 (ec83087_5791_1_2063 p) (ec83087_5791_1_2921 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) ec83087_5791_1_17 ec83087_5791_1_774 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2271 p ec83087_5791_1_17 (ec83087_5791_1_1379 p) ec83087_5791_1_774 (ec83087_5791_1_3875 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1269 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1480 p).2.2.2.2.2.2.1 (ec83087_5791_1_4193 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4337 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 ec83087_5791_1_1 ec83087_5791_1_798 :=
  ec83087_5791_1_2531 ec83087_5791_1_1 ec83087_5791_1_156 ec83087_5791_1_798 ec83087_5791_1_4014

omit fit hP hm hL in
private theorem ec83087_5791_1_4353 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 ec83087_5791_1_126 ec83087_5791_1_898 :=
  ec83087_5791_1_2083 ec83087_5791_1_126 ec83087_5791_1_156 ec83087_5791_1_898 ec83087_5791_1_4111

omit fit hP hm hL in
private theorem ec83087_5791_1_4370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) ec83087_5791_1_1 ec83087_5791_1_798 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2596 p ec83087_5791_1_1 (ec83087_5791_1_410 p) ec83087_5791_1_798 (ec83087_5791_1_4042 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec83087_5791_1_1534 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec83087_5791_1_2393 m ν t))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec83087_5791_1_1534 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 5) (ec83087_5791_1_2393 m ν t)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_295 (ec83087_5791_1_1534 p) (ec83087_5791_1_2393 m ν t) (ec83087_5791_1_4193 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_638 (nat_lit 1)) :=
  ec83087_5791_1_2064 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec83087_5791_1_4353

omit fit hP hm hL in
private theorem ec83087_5791_1_4551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) ec83087_5791_1_170 ec83087_5791_1_1385 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2934 p ec83087_5791_1_170 (ec83087_5791_1_1379 p) ec83087_5791_1_1385 (ec83087_5791_1_4268 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) ec83087_5791_1_136 ec83087_5791_1_860 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2934 p ec83087_5791_1_136 ec83087_5791_1_465 ec83087_5791_1_860 (ec83087_5791_1_4551 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4744 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_554 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2930 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec83087_5791_1_4679 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4927 :
    @LT.lt Real Real.instLT ec83087_5791_1_1324 ec83087_5791_1_461 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 (Nat.add ec83087_5791_1_875 ec83087_5791_1_690) ec83087_5791_1_1324 ec83087_5791_1_461 (Nat.mul (nat_lit 10) ec83087_5791_1_618) (Nat.mul (nat_lit 7) ec83087_5791_1_414) (ec83087_5791_1_1871 ec83087_5791_1_1289 ec83087_5791_1_618 (nat_lit 10) (ec83087_5791_1_1848 ec83087_5791_1_60 ec83087_5791_1_1289 ec83087_5791_1_766 ec83087_5791_1_1842)) (ec83087_5791_1_1859 ec83087_5791_1_280 ec83087_5791_1_414 (nat_lit 7) (ec83087_5791_1_1834 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec83087_5791_1_3310)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_1841 ec83087_5791_1_1359 ec83087_5791_1_518 ec83087_5791_1_875 ec83087_5791_1_690 (ec83087_5791_1_1859 ec83087_5791_1_1289 ec83087_5791_1_545 (nat_lit 100) (ec83087_5791_1_1834 ec83087_5791_1_60 ec83087_5791_1_1289 ec83087_5791_1_766 ec83087_5791_1_1842)) (ec83087_5791_1_1871 ec83087_5791_1_280 ec83087_5791_1_397 (nat_lit 70) (ec83087_5791_1_1848 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec83087_5791_1_3310)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2)

omit fit hP hm hL in
private theorem ec83087_5791_1_5049 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29948245430391919615230268497876222836) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29948245430391919615230268497876222836) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) d t_1 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5050 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29948245430391919615230268497876222836) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29948245430391919615230268497876222836) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1762 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5051 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5053 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29948245430391919615230268497876222836) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29948245430391919615230268497876222836) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29948245430391919615230268497876222836) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1762 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5055 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_5052 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5056 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_5052 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5057 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_5052 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5058 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_5052 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5059 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_5791_1_5052 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5060 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_5052 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5061 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_5052 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5791_1_5052 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5063 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_5052 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5078 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_157 p)) ec83087_5791_1_2366 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec83087_5791_1_157 p))) (Nat.mul n ec83087_5791_1_2366) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5058 p m ν ℓ t (ec83087_5791_1_157 p) ec83087_5791_1_2366

omit fit hP hm hL in
private theorem ec83087_5791_1_5087 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_3341 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.mul (Nat.succ (nat_lit 12)) ec83087_5791_1_3341) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5055 p m ν ℓ t ec83087_5791_1_3341 Bool.true (nat_lit 12)

omit fit hP hm hL in
private theorem ec83087_5791_1_5097 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_3486 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.mul (Nat.succ (nat_lit 196607)) ec83087_5791_1_3486) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5055 p m ν ℓ t ec83087_5791_1_3486 Bool.true (nat_lit 196607)

omit fit hP hm hL in
private theorem ec83087_5791_1_5104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_3510 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.mul (Nat.succ (nat_lit 7)) ec83087_5791_1_3510) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5055 p m ν ℓ t ec83087_5791_1_3510 Bool.true (nat_lit 7)

omit fit hP hm hL in
private theorem ec83087_5791_1_5107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_3688 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.mul (Nat.succ (nat_lit 2)) ec83087_5791_1_3688) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5055 p m ν ℓ t ec83087_5791_1_3688 Bool.true (nat_lit 2)

omit fit hP hm hL in
private theorem ec83087_5791_1_5112 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_3383 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_1974 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3383 ec83087_5791_1_1974) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5060 p m ν ℓ t ec83087_5791_1_3383 ec83087_5791_1_1974 Bool.true Bool.true

omit fit hP hm hL in
private theorem ec83087_5791_1_5130 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1654 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 (Nat.add ec83087_5791_1_943 ec83087_5791_1_1257) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1654 (nat_lit 0) (ec83087_5791_1_306 ec83087_5791_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_5791_1_2211) (ec83087_5791_1_2206 ec83087_5791_1_14 ec83087_5791_1_1654 ec83087_5791_1_903 ec83087_5791_1_2198) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_2211 ec83087_5791_1_943 ec83087_5791_1_1257 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_2211 ec83087_5791_1_620 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_2211 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 (nat_lit 0) ec83087_5791_1_357 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_5791_1_2211) (ec83087_5791_1_2190 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_5791_1_3810) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_2211 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec83087_5791_1_280) ec83087_5791_1_1654 ec83087_5791_1_629 ec83087_5791_1_697 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_2211 ec83087_5791_1_280 ec83087_5791_1_340 (nat_lit 10000000000) (ec83087_5791_1_2206 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_5791_1_3810)) (ec83087_5791_1_2190 ec83087_5791_1_14 ec83087_5791_1_1654 ec83087_5791_1_903 ec83087_5791_1_2198) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_5791_1_1654 ec83087_5791_1_280 Bool.false (nat_lit 10000000000) (nat_lit 0) ec83087_5791_1_1521)))

omit fit hP hm hL in
private theorem ec83087_5791_1_5138 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_5791_1_1654) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec83087_5791_1_1654 (ec83087_5791_1_205 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec83087_5791_1_5130

omit fit hP hm hL in
private theorem ec83087_5791_1_5139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_205 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1654 (ec83087_5791_1_205 p) ec83087_5791_1_5130 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_5149 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_3516 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_4139 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3516 ec83087_5791_1_4139) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5060 p m ν ℓ t ec83087_5791_1_3516 ec83087_5791_1_4139 Bool.true Bool.true

omit fit hP hm hL in
private theorem ec83087_5791_1_5169 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_3878 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_4442 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3878 ec83087_5791_1_4442) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5060 p m ν ℓ t ec83087_5791_1_3878 ec83087_5791_1_4442 Bool.true Bool.false

omit fit hP hm hL in
private theorem ec83087_5791_1_5299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_4678 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_4801 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_4678 ec83087_5791_1_4801) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5060 p m ν ℓ t ec83087_5791_1_4678 ec83087_5791_1_4801 Bool.true Bool.false

omit fit hP hm hL in
private theorem ec83087_5791_1_5326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_4783 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_4829 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_4783 ec83087_5791_1_4829) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5060 p m ν ℓ t ec83087_5791_1_4783 ec83087_5791_1_4829 Bool.true Bool.true

omit fit hP hm hL in
private theorem ec83087_5791_1_5332 :
    ∀ (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_2884 m ν t) (ec83087_5791_1_2448 m ν t) :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec83087_5791_1_2168 m ν t) (ec83087_5791_1_1525 m) (ec83087_5791_1_310 m) (ec83087_5791_1_2884 m ν t) (ec83087_5791_1_2448 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_q842 (ec83087_5791_1_2334 m ν t (ec83087_5791_1_1525 m)) (ec83087_5791_1_2884 m ν t) (ec83087_5791_1_3103 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec83087_5791_1_2168 m ν t) (ec83087_5791_1_1525 m) (ec83087_5791_1_2454 m ν t) (ec83087_5791_1_1816 m) (ec83087_5791_1_3103 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec83087_5791_1_154 ν) (ec83087_5791_1_1889 m t) (ec83087_5791_1_1195 ν) (ec83087_5791_1_2221 m t) (ec83087_5791_1_2454 m ν t) (ec83087_5791_1_203 ν) (ec83087_5791_1_1929 m t) (ec83087_5791_1_220 ν ec83087_5791_1_280 (ec83087_5791_1_2221 m t) (ec83087_5791_1_2221 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec83087_5791_1_2221 m t)))) (ec83087_5791_1_1555 m) (ec83087_5791_1_220 ν (ec83087_5791_1_2221 m t) (ec83087_5791_1_1816 m) (ec83087_5791_1_2959 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec83087_5791_1_1889 m t) ec83087_5791_1_280 (ec83087_5791_1_1816 m) (ec83087_5791_1_1816 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec83087_5791_1_1816 m))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec83087_5791_1_1772 m ν) (ec83087_5791_1_1889 m t) (ec83087_5791_1_2055 m ν) (ec83087_5791_1_2221 m t) (ec83087_5791_1_3103 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec83087_5791_1_1525 m) (ec83087_5791_1_154 ν) (ec83087_5791_1_1816 m) (ec83087_5791_1_1195 ν) (ec83087_5791_1_2055 m ν) (ec83087_5791_1_1555 m) (ec83087_5791_1_203 ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec83087_5791_1_154 ν) (ec83087_5791_1_1816 m) ec83087_5791_1_280 (ec83087_5791_1_1816 m) (ec83087_5791_1_1836 m))) (ec83087_5791_1_1929 m t) (ec83087_5791_1_220 ν (ec83087_5791_1_1816 m) (ec83087_5791_1_2221 m t) (ec83087_5791_1_2959 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec83087_5791_1_1889 m t) (ec83087_5791_1_1816 m) ec83087_5791_1_280 (ec83087_5791_1_1816 m) (ec83087_5791_1_1836 m))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale_q842 (ec83087_5791_1_2168 m ν t) (nat_lit 10) (ec83087_5791_1_144 m) (ec83087_5791_1_2393 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec83087_5791_1_2393 m ν t))) (ec83087_5791_1_2368 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_5344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) ec83087_5791_1_1740 (ec83087_5791_1_4975 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5049 p m ν ℓ t ec83087_5791_1_1740 (ec83087_5791_1_1534 p) (ec83087_5791_1_4975 p m ν ℓ t) (ec83087_5791_1_5051 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (ec83087_5791_1_1534 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1762 ec83087_5791_1_1740) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5053 p m ν ℓ t ec83087_5791_1_1740 (ec83087_5791_1_1534 p) (ec83087_5791_1_4975 p m ν ℓ t) (ec83087_5791_1_5051 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_4997 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_5111 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_4997 ec83087_5791_1_5111) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5060 p m ν ℓ t ec83087_5791_1_4997 ec83087_5791_1_5111 Bool.true Bool.true

omit fit hP hm hL in
private theorem ec83087_5791_1_5374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) ec83087_5791_1_1669 (ec83087_5791_1_4955 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5049 p m ν ℓ t ec83087_5791_1_1669 (ec83087_5791_1_1308 p) (ec83087_5791_1_4955 p m ν ℓ t) (ec83087_5791_1_5344 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) ec83087_5791_1_1620 (ec83087_5791_1_4918 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5049 p m ν ℓ t ec83087_5791_1_1620 (ec83087_5791_1_1601 p) (ec83087_5791_1_4918 p m ν ℓ t) (ec83087_5791_1_5374 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5398 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 (Nat.add ec83087_5791_1_1607 ec83087_5791_1_2830) (Bool.or Bool.true Bool.true) :=
  ec83087_5791_1_2102 ec83087_5791_1_1607 ec83087_5791_1_2830 Bool.true Bool.true (ec83087_5791_1_2098 ec83087_5791_1_1541 Bool.true (nat_lit 12799) (ec83087_5791_1_2099 ec83087_5791_1_511 ec83087_5791_1_276 ec83087_5791_1_1032 ec83087_5791_1_1213 (ec83087_5791_1_2506 (nat_lit 69) ec83087_5791_1_4466) (ec83087_5791_1_2101 ec83087_5791_1_146 ec83087_5791_1_1160 (nat_lit 100) (ec83087_5791_1_2079 ec83087_5791_1_195 ec83087_5791_1_146 ec83087_5791_1_1281 ec83087_5791_1_3697)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 (Nat.add ec83087_5791_1_1408 ec83087_5791_1_1492) ec83087_5791_1_511 ec83087_5791_1_276 (Nat.mul (nat_lit 69) ec83087_5791_1_537) (Nat.mul (nat_lit 100) ec83087_5791_1_1004) (ec83087_5791_1_2181 ec83087_5791_1_280 ec83087_5791_1_537 (nat_lit 69) (ec83087_5791_1_2110 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec83087_5791_1_4186)) (ec83087_5791_1_2175 ec83087_5791_1_146 ec83087_5791_1_1004 (nat_lit 100) (ec83087_5791_1_2165 ec83087_5791_1_188 ec83087_5791_1_146 ec83087_5791_1_1660 ec83087_5791_1_2128)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_2109 ec83087_5791_1_1408 ec83087_5791_1_1492 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_2109 ec83087_5791_1_511 ec83087_5791_1_1359 ec83087_5791_1_791 ec83087_5791_1_1045 (ec83087_5791_1_2175 ec83087_5791_1_280 ec83087_5791_1_678 (nat_lit 69) (ec83087_5791_1_2165 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec83087_5791_1_4186)) (ec83087_5791_1_2181 ec83087_5791_1_1289 ec83087_5791_1_907 (nat_lit 100) (ec83087_5791_1_2110 ec83087_5791_1_80 ec83087_5791_1_1289 ec83087_5791_1_862 ec83087_5791_1_3764)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_2109 ec83087_5791_1_1390 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_2109 ec83087_5791_1_1289 ec83087_5791_1_146 ec83087_5791_1_916 ec83087_5791_1_1056 (ec83087_5791_1_2165 ec83087_5791_1_80 ec83087_5791_1_1289 ec83087_5791_1_862 ec83087_5791_1_3764) (ec83087_5791_1_2110 ec83087_5791_1_188 ec83087_5791_1_146 ec83087_5791_1_1660 ec83087_5791_1_2128) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec83087_5791_1_2102 ec83087_5791_1_1651 ec83087_5791_1_2012 Bool.true Bool.false (ec83087_5791_1_2098 ec83087_5791_1_1598 Bool.true (nat_lit 99) (ec83087_5791_1_2099 ec83087_5791_1_430 ec83087_5791_1_278 ec83087_5791_1_992 ec83087_5791_1_1247 (ec83087_5791_1_2506 (nat_lit 20493) ec83087_5791_1_4466) (ec83087_5791_1_2101 ec83087_5791_1_155 ec83087_5791_1_1230 (nat_lit 1280) (ec83087_5791_1_2079 ec83087_5791_1_404 ec83087_5791_1_155 ec83087_5791_1_1545 ec83087_5791_1_2068)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 (Nat.add ec83087_5791_1_1495 ec83087_5791_1_1530) ec83087_5791_1_430 ec83087_5791_1_278 (Nat.mul (nat_lit 20493) ec83087_5791_1_631) (Nat.mul (nat_lit 1280) ec83087_5791_1_979) (ec83087_5791_1_1758 ec83087_5791_1_280 ec83087_5791_1_631 (nat_lit 20493) (ec83087_5791_1_1746 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec83087_5791_1_3807)) (ec83087_5791_1_1775 ec83087_5791_1_155 ec83087_5791_1_979 (nat_lit 1280) (ec83087_5791_1_1752 ec83087_5791_1_243 ec83087_5791_1_155 ec83087_5791_1_1284 ec83087_5791_1_1747)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_1744 ec83087_5791_1_1495 ec83087_5791_1_1530 Bool.true Bool.false (ec83087_5791_1_1760 ec83087_5791_1_1403 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_1744 ec83087_5791_1_430 ec83087_5791_1_258 ec83087_5791_1_874 ec83087_5791_1_1087 (ec83087_5791_1_1775 ec83087_5791_1_280 ec83087_5791_1_676 (nat_lit 20493) (ec83087_5791_1_1752 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec83087_5791_1_3807)) (ec83087_5791_1_1758 ec83087_5791_1_153 ec83087_5791_1_787 (nat_lit 12800) (ec83087_5791_1_1746 ec83087_5791_1_84 ec83087_5791_1_153 ec83087_5791_1_812 ec83087_5791_1_3108)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 (Nat.add ec83087_5791_1_1490 ec83087_5791_1_1575) ec83087_5791_1_430 ec83087_5791_1_258 (Nat.mul (nat_lit 20493) ec83087_5791_1_588) (Nat.mul (nat_lit 12800) ec83087_5791_1_971) (ec83087_5791_1_2170 ec83087_5791_1_280 ec83087_5791_1_588 (nat_lit 20493) (ec83087_5791_1_2105 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec83087_5791_1_4187)) (ec83087_5791_1_2172 ec83087_5791_1_153 ec83087_5791_1_971 (nat_lit 12800) (ec83087_5791_1_2152 ec83087_5791_1_210 ec83087_5791_1_153 ec83087_5791_1_1675 ec83087_5791_1_2117)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_2140 ec83087_5791_1_1490 ec83087_5791_1_1575 Bool.true Bool.false (ec83087_5791_1_2174 ec83087_5791_1_1429 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_2140 ec83087_5791_1_511 ec83087_5791_1_1359 ec83087_5791_1_789 ec83087_5791_1_978 (ec83087_5791_1_2172 ec83087_5791_1_280 ec83087_5791_1_643 (nat_lit 69) (ec83087_5791_1_2152 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec83087_5791_1_4187)) (ec83087_5791_1_2170 ec83087_5791_1_1289 ec83087_5791_1_857 (nat_lit 100) (ec83087_5791_1_2105 ec83087_5791_1_111 ec83087_5791_1_1289 ec83087_5791_1_744 ec83087_5791_1_3774)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec83087_5791_1_2174 ec83087_5791_1_1509 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec83087_5791_1_2140 ec83087_5791_1_1339 ec83087_5791_1_256 ec83087_5791_1_1007 ec83087_5791_1_1176 (ec83087_5791_1_2172 ec83087_5791_1_1289 ec83087_5791_1_831 (nat_lit 594) (ec83087_5791_1_2152 ec83087_5791_1_111 ec83087_5791_1_1289 ec83087_5791_1_744 ec83087_5791_1_3774)) (ec83087_5791_1_2170 ec83087_5791_1_153 ec83087_5791_1_1096 (nat_lit 256) (ec83087_5791_1_2105 ec83087_5791_1_210 ec83087_5791_1_153 ec83087_5791_1_1675 ec83087_5791_1_2117)) ec83087_5791_1_964)))))) (ec83087_5791_1_1760 ec83087_5791_1_1461 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_1744 ec83087_5791_1_259 ec83087_5791_1_155 ec83087_5791_1_1088 ec83087_5791_1_1059 (ec83087_5791_1_1775 ec83087_5791_1_153 ec83087_5791_1_825 (nat_lit 10) (ec83087_5791_1_1752 ec83087_5791_1_84 ec83087_5791_1_153 ec83087_5791_1_812 ec83087_5791_1_3108)) (ec83087_5791_1_1746 ec83087_5791_1_243 ec83087_5791_1_155 ec83087_5791_1_1284 ec83087_5791_1_1747) ec83087_5791_1_481)))))) (ec83087_5791_1_2098 ec83087_5791_1_1934 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_2066 ec83087_5791_1_886 ec83087_5791_1_156 ec83087_5791_1_1621 ec83087_5791_1_1008 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec83087_5791_1_2066 ec83087_5791_1_279 ec83087_5791_1_155 ec83087_5791_1_1205 ec83087_5791_1_1206 (ec83087_5791_1_2096 ec83087_5791_1_146 ec83087_5791_1_1130 (nat_lit 10) (ec83087_5791_1_2064 ec83087_5791_1_195 ec83087_5791_1_146 ec83087_5791_1_1281 ec83087_5791_1_3697)) (ec83087_5791_1_2064 ec83087_5791_1_404 ec83087_5791_1_155 ec83087_5791_1_1545 ec83087_5791_1_2068)) (ec83087_5791_1_2079 ec83087_5791_1_126 ec83087_5791_1_156 ec83087_5791_1_898 ec83087_5791_1_4111) ec83087_5791_1_949)))

omit fit hP hm hL in
private theorem ec83087_5791_1_5413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (ec83087_5791_1_3754 p m ν ℓ t) ec83087_5791_1_2138 → @LT.lt Real Real.instLT (ec83087_5791_1_1601 p) (ec83087_5791_1_3754 p m ν ℓ t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2584 ec83087_5791_1_2138) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5057 p m ν ℓ t (ec83087_5791_1_1601 p) (ec83087_5791_1_3754 p m ν ℓ t) ec83087_5791_1_2584 ec83087_5791_1_2138 (ec83087_5791_1_5050 p m ν ℓ t ec83087_5791_1_1620 (ec83087_5791_1_1601 p) (ec83087_5791_1_4918 p m ν ℓ t) (ec83087_5791_1_5374 p m ν ℓ t))

omit fit hP hm hL in
private theorem ec83087_5791_1_5432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) ec83087_5791_1_1585 (ec83087_5791_1_4893 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5049 p m ν ℓ t ec83087_5791_1_1585 (ec83087_5791_1_2393 m ν t) (ec83087_5791_1_4893 p m ν ℓ t) (ec83087_5791_1_5387 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (ec83087_5791_1_2393 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1762 ec83087_5791_1_1585) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5053 p m ν ℓ t ec83087_5791_1_1585 (ec83087_5791_1_2393 m ν t) (ec83087_5791_1_4893 p m ν ℓ t) (ec83087_5791_1_5387 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_2393 m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1762 ec83087_5791_1_1585) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5050 p m ν ℓ t ec83087_5791_1_1585 (ec83087_5791_1_2393 m ν t) (ec83087_5791_1_4893 p m ν ℓ t) (ec83087_5791_1_5387 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5438 :
    @LT.lt Real Real.instLT ec83087_5791_1_458 ec83087_5791_1_257 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 (Nat.add ec83087_5791_1_1607 ec83087_5791_1_2830) ec83087_5791_1_458 ec83087_5791_1_257 (Nat.mul (nat_lit 5865) ec83087_5791_1_883) (Nat.mul (nat_lit 256) ec83087_5791_1_1022) (ec83087_5791_1_2101 ec83087_5791_1_280 ec83087_5791_1_883 (nat_lit 5865) (ec83087_5791_1_2079 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec83087_5791_1_4353)) (ec83087_5791_1_2096 ec83087_5791_1_156 ec83087_5791_1_1022 (nat_lit 256) (ec83087_5791_1_2064 ec83087_5791_1_126 ec83087_5791_1_156 ec83087_5791_1_898 ec83087_5791_1_4111)) (nat_lit 499) ((by decide +kernel)) ec83087_5791_1_5398

omit fit hP hm hL in
private theorem ec83087_5791_1_5451 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2530 (Nat.add ec83087_5791_1_861 ec83087_5791_1_1089) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_2530 ec83087_5791_1_458 ec83087_5791_1_257 ec83087_5791_1_861 ec83087_5791_1_1089 (ec83087_5791_1_2561 ec83087_5791_1_280 ec83087_5791_1_680 (nat_lit 5865) (ec83087_5791_1_2527 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec83087_5791_1_4337)) (ec83087_5791_1_2540 ec83087_5791_1_156 ec83087_5791_1_760 (nat_lit 256) (ec83087_5791_1_2526 ec83087_5791_1_1 ec83087_5791_1_156 ec83087_5791_1_798 ec83087_5791_1_4014)) ec83087_5791_1_5438

omit fit hP hm hL in
private theorem ec83087_5791_1_5455 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2530 ec83087_5791_1_1489 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2530 (Nat.add ec83087_5791_1_1409 ec83087_5791_1_1489) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_2530 ec83087_5791_1_1409 ec83087_5791_1_1489 Bool.true Bool.false ec83087_5791_1_5451

omit fit hP hm hL in
private theorem ec83087_5791_1_5483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec83087_5791_1_2393 m ν t)) (Nat.mul (nat_lit 10) ec83087_5791_1_2554) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5061 p m ν ℓ t (ec83087_5791_1_2393 m ν t) ec83087_5791_1_2554 (nat_lit 10) (ec83087_5791_1_5433 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec83087_5791_1_2393 m ν t))) (Nat.mul (nat_lit 32) ec83087_5791_1_2563) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5058 p m ν ℓ t (ec83087_5791_1_2393 m ν t) ec83087_5791_1_2563 (nat_lit 32) (ec83087_5791_1_5434 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5511 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2530 (Nat.add ec83087_5791_1_1409 ec83087_5791_1_1489) (Bool.or Bool.true Bool.false) :=
  ec83087_5791_1_5455 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_2530 ec83087_5791_1_1396 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_2530 ec83087_5791_1_156 ec83087_5791_1_1693 ec83087_5791_1_822 ec83087_5791_1_1067 (ec83087_5791_1_2527 ec83087_5791_1_1 ec83087_5791_1_156 ec83087_5791_1_798 ec83087_5791_1_4014) (ec83087_5791_1_2526 ec83087_5791_1_207 ec83087_5791_1_1693 ec83087_5791_1_1280 ec83087_5791_1_2529) ec83087_5791_1_2424))

omit fit hP hm hL in
private theorem ec83087_5791_1_5514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_362 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1762 ec83087_5791_1_1550) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5050 p m ν ℓ t ec83087_5791_1_1550 (ec83087_5791_1_362 p) (ec83087_5791_1_4883 p m ν ℓ t) (ec83087_5791_1_5432 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) ec83087_5791_1_1550 (ec83087_5791_1_4883 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5049 p m ν ℓ t ec83087_5791_1_1550 (ec83087_5791_1_362 p) (ec83087_5791_1_4883 p m ν ℓ t) (ec83087_5791_1_5432 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (ec83087_5791_1_362 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1762 ec83087_5791_1_1550) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5053 p m ν ℓ t ec83087_5791_1_1550 (ec83087_5791_1_362 p) (ec83087_5791_1_4883 p m ν ℓ t) (ec83087_5791_1_5432 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5528 :
    @LT.lt Real Real.instLT ec83087_5791_1_458 ec83087_5791_1_1749 :=
  ec83087_5791_1_701 ec83087_5791_1_2310 (Nat.add ec83087_5791_1_1409 ec83087_5791_1_1489) ec83087_5791_1_458 ec83087_5791_1_1749 ec83087_5791_1_784 (Nat.mul (nat_lit 256) ec83087_5791_1_1064) (ec83087_5791_1_2540 ec83087_5791_1_280 ec83087_5791_1_650 (nat_lit 5865) (ec83087_5791_1_2526 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec83087_5791_1_4337)) (ec83087_5791_1_2561 ec83087_5791_1_1693 ec83087_5791_1_1064 (nat_lit 256) (ec83087_5791_1_2527 ec83087_5791_1_207 ec83087_5791_1_1693 ec83087_5791_1_1280 ec83087_5791_1_2529)) (nat_lit 0) ((by decide +kernel)) ec83087_5791_1_5511

omit fit hP hm hL in
private theorem ec83087_5791_1_5550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1308 p)) ec83087_5791_1_2663 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_362 p) (ec83087_5791_1_1308 p))) (Nat.add ec83087_5791_1_2494 ec83087_5791_1_2663) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_5791_1_5052 p m ν ℓ t) (ec83087_5791_1_362 p) (ec83087_5791_1_1308 p) ec83087_5791_1_2494 ec83087_5791_1_2663 (ec83087_5791_1_5514 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2599 p) (Nat.add ec83087_5791_1_861 ec83087_5791_1_1169) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2599 p) ec83087_5791_1_458 ec83087_5791_1_1749 ec83087_5791_1_861 ec83087_5791_1_1169 (ec83087_5791_1_2609 p ec83087_5791_1_280 ec83087_5791_1_680 (nat_lit 5865) (ec83087_5791_1_2591 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec83087_5791_1_4370 p))) (ec83087_5791_1_2605 p ec83087_5791_1_1693 ec83087_5791_1_1067 (nat_lit 256) (ec83087_5791_1_2582 p ec83087_5791_1_207 ec83087_5791_1_1693 (ec83087_5791_1_1327 p) (ec83087_5791_1_2577 p))) ec83087_5791_1_5528

omit fit hP hm hL in
private theorem ec83087_5791_1_5563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2599 p) ec83087_5791_1_1486 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2599 p) (Nat.add ec83087_5791_1_1442 ec83087_5791_1_1486) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2599 p) ec83087_5791_1_1442 ec83087_5791_1_1486 Bool.true Bool.false (ec83087_5791_1_5551 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_152 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1762 ec83087_5791_1_1515) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5050 p m ν ℓ t ec83087_5791_1_1515 (ec83087_5791_1_152 p) (ec83087_5791_1_4873 p m ν ℓ t) (ec83087_5791_1_5515 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (ec83087_5791_1_152 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1762 ec83087_5791_1_1515) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5053 p m ν ℓ t ec83087_5791_1_1515 (ec83087_5791_1_152 p) (ec83087_5791_1_4873 p m ν ℓ t) (ec83087_5791_1_5515 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) ec83087_5791_1_1515 (ec83087_5791_1_4873 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5049 p m ν ℓ t ec83087_5791_1_1515 (ec83087_5791_1_152 p) (ec83087_5791_1_4873 p m ν ℓ t) (ec83087_5791_1_5515 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec83087_5791_1_152 p))) (Nat.mul (nat_lit 3) ec83087_5791_1_2432) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5058 p m ν ℓ t (ec83087_5791_1_152 p) ec83087_5791_1_2432 (nat_lit 3) (ec83087_5791_1_5566 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2599 p) (Nat.add ec83087_5791_1_1442 ec83087_5791_1_1486) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_5563 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2599 p) ec83087_5791_1_1399 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_2599 p) ec83087_5791_1_1693 (ec83087_5791_1_410 p) ec83087_5791_1_1064 ec83087_5791_1_760 (ec83087_5791_1_2591 p ec83087_5791_1_207 ec83087_5791_1_1693 (ec83087_5791_1_1327 p) (ec83087_5791_1_2577 p)) (ec83087_5791_1_2582 p ec83087_5791_1_1 (ec83087_5791_1_410 p) ec83087_5791_1_798 (ec83087_5791_1_4042 p)) (ec83087_5791_1_5138 p)))

omit fit hP hm hL in
private theorem ec83087_5791_1_5617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) ec83087_5791_1_1472 (ec83087_5791_1_4858 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5049 p m ν ℓ t ec83087_5791_1_1472 (ec83087_5791_1_1299 p) (ec83087_5791_1_4858 p m ν ℓ t) (ec83087_5791_1_5568 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (ec83087_5791_1_1299 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1762 ec83087_5791_1_1472) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5053 p m ν ℓ t ec83087_5791_1_1472 (ec83087_5791_1_1299 p) (ec83087_5791_1_4858 p m ν ℓ t) (ec83087_5791_1_5568 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1299 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1762 ec83087_5791_1_1472) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5050 p m ν ℓ t ec83087_5791_1_1472 (ec83087_5791_1_1299 p) (ec83087_5791_1_4858 p m ν ℓ t) (ec83087_5791_1_5568 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (ec83087_5791_1_1299 p) ec83087_5791_1_2385 → @Eq Real (ec83087_5791_1_1299 p) (ec83087_5791_1_308 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2510 ec83087_5791_1_2385) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5056 p m ν ℓ t (ec83087_5791_1_308 p) (ec83087_5791_1_1299 p) ec83087_5791_1_2510 ec83087_5791_1_2385 (ec83087_5791_1_5594 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_458 (ec83087_5791_1_633 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_701 (ec83087_5791_1_2380 p) (Nat.add ec83087_5791_1_1442 ec83087_5791_1_1486) ec83087_5791_1_458 (ec83087_5791_1_633 p) ec83087_5791_1_784 (Nat.mul (nat_lit 256) ec83087_5791_1_822) (ec83087_5791_1_2605 p ec83087_5791_1_280 ec83087_5791_1_650 (nat_lit 5865) (ec83087_5791_1_2582 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec83087_5791_1_4370 p))) (ec83087_5791_1_2609 p (ec83087_5791_1_410 p) ec83087_5791_1_822 (nat_lit 256) (ec83087_5791_1_2591 p ec83087_5791_1_1 (ec83087_5791_1_410 p) ec83087_5791_1_798 (ec83087_5791_1_4042 p))) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_5616 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (ec83087_5791_1_362 p) ec83087_5791_1_2499 → @LE.le Real Real.instLE (ec83087_5791_1_1299 p) (ec83087_5791_1_362 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2422 ec83087_5791_1_2499) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5063 p m ν ℓ t (ec83087_5791_1_1299 p) (ec83087_5791_1_362 p) ec83087_5791_1_2422 ec83087_5791_1_2499 (ec83087_5791_1_5619 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) (Nat.add ec83087_5791_1_850 ec83087_5791_1_1144) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2281 p) ec83087_5791_1_458 (ec83087_5791_1_633 p) ec83087_5791_1_850 ec83087_5791_1_1144 (ec83087_5791_1_2290 p ec83087_5791_1_280 ec83087_5791_1_548 (nat_lit 5865) (ec83087_5791_1_2269 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec83087_5791_1_4290 p))) (ec83087_5791_1_2293 p (ec83087_5791_1_410 p) ec83087_5791_1_990 (nat_lit 256) (ec83087_5791_1_2280 p ec83087_5791_1_251 (ec83087_5791_1_410 p) (ec83087_5791_1_1750 p) (ec83087_5791_1_2253 p))) (ec83087_5791_1_5657 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) (Nat.mul (Nat.succ (nat_lit 299)) ec83087_5791_1_1466) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2294 p ec83087_5791_1_1466 Bool.true (nat_lit 299) (ec83087_5791_1_5678 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) ec83087_5791_1_1523 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) (Nat.add ec83087_5791_1_1532 ec83087_5791_1_1523) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2281 p) ec83087_5791_1_1532 ec83087_5791_1_1523 Bool.true Bool.false (ec83087_5791_1_5682 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) ec83087_5791_1_1420 (ec83087_5791_1_4844 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5049 p m ν ℓ t ec83087_5791_1_1420 (ec83087_5791_1_157 p) (ec83087_5791_1_4844 p m ν ℓ t) (ec83087_5791_1_5617 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5690 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_157 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1762 ec83087_5791_1_1420) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5050 p m ν ℓ t ec83087_5791_1_1420 (ec83087_5791_1_157 p) (ec83087_5791_1_4844 p m ν ℓ t) (ec83087_5791_1_5617 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (ec83087_5791_1_157 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1762 ec83087_5791_1_1420) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5053 p m ν ℓ t ec83087_5791_1_1420 (ec83087_5791_1_157 p) (ec83087_5791_1_4844 p m ν ℓ t) (ec83087_5791_1_5617 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) (Nat.add ec83087_5791_1_1532 ec83087_5791_1_1523) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_5686 p (ec83087_5791_1_2294 p ec83087_5791_1_1458 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_2281 p) (ec83087_5791_1_538 p) (ec83087_5791_1_1379 p) ec83087_5791_1_1136 ec83087_5791_1_835 (ec83087_5791_1_2290 p (ec83087_5791_1_410 p) ec83087_5791_1_1052 (nat_lit 300) (ec83087_5791_1_2269 p ec83087_5791_1_251 (ec83087_5791_1_410 p) (ec83087_5791_1_1750 p) (ec83087_5791_1_2253 p))) (ec83087_5791_1_2280 p ec83087_5791_1_17 (ec83087_5791_1_1379 p) ec83087_5791_1_774 (ec83087_5791_1_3875 p)) (ec83087_5791_1_1191 p)))

omit fit hP hm hL in
private theorem ec83087_5791_1_5712 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (Nat.add (Nat.add ec83087_5791_1_4997 ec83087_5791_1_5111) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 32) ec83087_5791_1_2563) ec83087_5791_1_2711)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (Nat.add ec83087_5791_1_4997 ec83087_5791_1_5111) s → @LE.le Real Real.instLE (ec83087_5791_1_1534 p) (ec83087_5791_1_2475 m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) (Nat.add ec83087_5791_1_4997 ec83087_5791_1_5111) (ec83087_5791_1_1534 p) (ec83087_5791_1_2475 m ν t) ec83087_5791_1_2711 (Nat.mul (nat_lit 32) ec83087_5791_1_2563) (ec83087_5791_1_5345 p m ν ℓ t) (ec83087_5791_1_5484 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (Nat.add (Nat.add ec83087_5791_1_4997 ec83087_5791_1_5111) (Nat.mul (Nat.succ (nat_lit 4)) (Nat.add (Nat.mul (nat_lit 32) ec83087_5791_1_2563) ec83087_5791_1_2711)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (Nat.add ec83087_5791_1_4997 ec83087_5791_1_5111) s → @LE.le Real Real.instLE (ec83087_5791_1_1534 p) (ec83087_5791_1_2475 m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5712 p m ν ℓ t (nat_lit 4)

omit fit hP hm hL in
private theorem ec83087_5791_1_5714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (Nat.add ec83087_5791_1_4997 ec83087_5791_1_5111) s → @LE.le Real Real.instLE (ec83087_5791_1_1534 p) (ec83087_5791_1_2475 m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5713 p m ν ℓ t ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_5791_1_5715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (Nat.add ec83087_5791_1_4997 ec83087_5791_1_5111) Bool.true → @LE.le Real Real.instLE (ec83087_5791_1_1534 p) (ec83087_5791_1_2475 m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5714 p m ν ℓ t Bool.true

omit fit hP hm hL in
private theorem ec83087_5791_1_5721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_362 p) (ec83087_5791_1_1308 p))) (Nat.add ec83087_5791_1_2494 ec83087_5791_1_2663) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5550 p m ν ℓ t (ec83087_5791_1_5050 p m ν ℓ t ec83087_5791_1_1669 (ec83087_5791_1_1308 p) (ec83087_5791_1_4955 p m ν ℓ t) (ec83087_5791_1_5344 p m ν ℓ t))

omit fit hP hm hL in
private theorem ec83087_5791_1_5731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 150) (ec83087_5791_1_157 p))) (Nat.mul (nat_lit 150) ec83087_5791_1_2366) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5078 p m ν ℓ t (nat_lit 150) (ec83087_5791_1_5690 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec83087_5791_1_157 p))) (Nat.mul (nat_lit 1000) ec83087_5791_1_2366) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5078 p m ν ℓ t (nat_lit 1000) (ec83087_5791_1_5690 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_504 (ec83087_5791_1_1435 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) (Nat.add ec83087_5791_1_1532 ec83087_5791_1_1523) ec83087_5791_1_504 (ec83087_5791_1_1435 p) (Nat.mul (nat_lit 439875) ec83087_5791_1_674) (Nat.mul (nat_lit 64) ec83087_5791_1_804) (ec83087_5791_1_2293 p ec83087_5791_1_280 ec83087_5791_1_674 (nat_lit 439875) (ec83087_5791_1_2280 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec83087_5791_1_4290 p))) (ec83087_5791_1_2290 p (ec83087_5791_1_1379 p) ec83087_5791_1_804 (nat_lit 64) (ec83087_5791_1_2269 p ec83087_5791_1_17 (ec83087_5791_1_1379 p) ec83087_5791_1_774 (ec83087_5791_1_3875 p))) (nat_lit 3) ((by decide +kernel)) (ec83087_5791_1_5705 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_363 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1762 ec83087_5791_1_1358) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5050 p m ν ℓ t ec83087_5791_1_1358 (ec83087_5791_1_363 p) (ec83087_5791_1_4823 p m ν ℓ t) (ec83087_5791_1_5689 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5756 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (ec83087_5791_1_363 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1762 ec83087_5791_1_1358) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5053 p m ν ℓ t ec83087_5791_1_1358 (ec83087_5791_1_363 p) (ec83087_5791_1_4823 p m ν ℓ t) (ec83087_5791_1_5689 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5757 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) ec83087_5791_1_1358 (ec83087_5791_1_4823 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5049 p m ν ℓ t ec83087_5791_1_1358 (ec83087_5791_1_363 p) (ec83087_5791_1_4823 p m ν ℓ t) (ec83087_5791_1_5689 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (ec83087_5791_1_1304 p) ec83087_5791_1_2263 → @Eq Real (ec83087_5791_1_1304 p) (ec83087_5791_1_273 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2391 ec83087_5791_1_2263) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5056 p m ν ℓ t (ec83087_5791_1_273 p) (ec83087_5791_1_1304 p) ec83087_5791_1_2391 ec83087_5791_1_2263 (ec83087_5791_1_5732 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5778 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (ec83087_5791_1_1308 p) ec83087_5791_1_2658 → @Eq Real (ec83087_5791_1_1308 p) (ec83087_5791_1_282 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2421 ec83087_5791_1_2658) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5056 p m ν ℓ t (ec83087_5791_1_282 p) (ec83087_5791_1_1308 p) ec83087_5791_1_2421 ec83087_5791_1_2658 (ec83087_5791_1_5731 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (ec83087_5791_1_1601 p) ec83087_5791_1_2604 → @Eq Real (ec83087_5791_1_1601 p) (ec83087_5791_1_1501 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3701 ec83087_5791_1_2604) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5056 p m ν ℓ t (ec83087_5791_1_1501 p) (ec83087_5791_1_1601 p) ec83087_5791_1_3701 ec83087_5791_1_2604 (ec83087_5791_1_5721 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.add ec83087_5791_1_1078 ec83087_5791_1_1194) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2951 p ec83087_5791_1_504 (ec83087_5791_1_1435 p) ec83087_5791_1_1078 ec83087_5791_1_1194 (ec83087_5791_1_2938 p ec83087_5791_1_280 ec83087_5791_1_880 (nat_lit 439875) (ec83087_5791_1_2928 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec83087_5791_1_4679 p))) (ec83087_5791_1_2947 p (ec83087_5791_1_1379 p) ec83087_5791_1_1170 (nat_lit 64) (ec83087_5791_1_2930 p ec83087_5791_1_170 (ec83087_5791_1_1379 p) ec83087_5791_1_1385 (ec83087_5791_1_4268 p))) (ec83087_5791_1_5745 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5809 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.mul (Nat.succ (nat_lit 9)) ec83087_5791_1_1553) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2945 p ec83087_5791_1_1553 Bool.true (nat_lit 9) (ec83087_5791_1_5796 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5810 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_5791_1_363 p))) (Nat.mul (nat_lit 10000) ec83087_5791_1_2308) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5058 p m ν ℓ t (ec83087_5791_1_363 p) ec83087_5791_1_2308 (nat_lit 10000) (ec83087_5791_1_5755 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) ec83087_5791_1_1188 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.add ec83087_5791_1_1608 ec83087_5791_1_1188) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2961 p ec83087_5791_1_1608 ec83087_5791_1_1188 Bool.true Bool.true (ec83087_5791_1_5809 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1304 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1762 ec83087_5791_1_1297) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5050 p m ν ℓ t ec83087_5791_1_1297 (ec83087_5791_1_1304 p) (ec83087_5791_1_4799 p m ν ℓ t) (ec83087_5791_1_5757 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) ec83087_5791_1_1297 (ec83087_5791_1_4799 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5049 p m ν ℓ t ec83087_5791_1_1297 (ec83087_5791_1_1304 p) (ec83087_5791_1_4799 p m ν ℓ t) (ec83087_5791_1_5757 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5825 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (ec83087_5791_1_1304 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1762 ec83087_5791_1_1297) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5053 p m ν ℓ t ec83087_5791_1_1297 (ec83087_5791_1_1304 p) (ec83087_5791_1_4799 p m ν ℓ t) (ec83087_5791_1_5757 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5838 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.add ec83087_5791_1_1608 ec83087_5791_1_1188) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_5811 p (ec83087_5791_1_2945 p ec83087_5791_1_976 Bool.true (nat_lit 4370077) (ec83087_5791_1_2951 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 (nat_lit 0) ec83087_5791_1_780 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_2916 p)) (ec83087_5791_1_4744 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

omit fit hP hm hL in
private theorem ec83087_5791_1_5856 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (ec83087_5791_1_1381 p) ec83087_5791_1_2242 → @Eq Real (ec83087_5791_1_1381 p) (ec83087_5791_1_605 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2364 ec83087_5791_1_2242) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5056 p m ν ℓ t (ec83087_5791_1_605 p) (ec83087_5791_1_1381 p) ec83087_5791_1_2364 ec83087_5791_1_2242 (ec83087_5791_1_5810 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5873 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (ec83087_5791_1_152 p) ec83087_5791_1_2444 → @Eq Real (ec83087_5791_1_152 p) (ec83087_5791_1_1304 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2268 ec83087_5791_1_2444) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5056 p m ν ℓ t (ec83087_5791_1_1304 p) (ec83087_5791_1_152 p) ec83087_5791_1_2268 ec83087_5791_1_2444 (ec83087_5791_1_5823 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5889 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1381 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1762 ec83087_5791_1_1266) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5050 p m ν ℓ t ec83087_5791_1_1266 (ec83087_5791_1_1381 p) (ec83087_5791_1_4762 p m ν ℓ t) (ec83087_5791_1_5824 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5890 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (ec83087_5791_1_1381 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1762 ec83087_5791_1_1266) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5053 p m ν ℓ t ec83087_5791_1_1266 (ec83087_5791_1_1381 p) (ec83087_5791_1_4762 p m ν ℓ t) (ec83087_5791_1_5824 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5891 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) ec83087_5791_1_1266 (ec83087_5791_1_4762 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5049 p m ν ℓ t ec83087_5791_1_1266 (ec83087_5791_1_1381 p) (ec83087_5791_1_4762 p m ν ℓ t) (ec83087_5791_1_5824 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5929 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5791_1_1381 p))) (Nat.mul (nat_lit 65536) ec83087_5791_1_2237) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5058 p m ν ℓ t (ec83087_5791_1_1381 p) ec83087_5791_1_2237 (nat_lit 65536) (ec83087_5791_1_5889 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5937 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) ec83087_5791_1_1228 (ec83087_5791_1_4735 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5049 p m ν ℓ t ec83087_5791_1_1228 (ec83087_5791_1_1315 p) (ec83087_5791_1_4735 p m ν ℓ t) (ec83087_5791_1_5891 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5938 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (ec83087_5791_1_1315 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1762 ec83087_5791_1_1228) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5053 p m ν ℓ t ec83087_5791_1_1228 (ec83087_5791_1_1315 p) (ec83087_5791_1_4735 p m ν ℓ t) (ec83087_5791_1_5891 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5939 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1315 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1762 ec83087_5791_1_1228) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5050 p m ν ℓ t ec83087_5791_1_1228 (ec83087_5791_1_1315 p) (ec83087_5791_1_4735 p m ν ℓ t) (ec83087_5791_1_5891 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5940 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.add ec83087_5791_1_2065 ec83087_5791_1_1996) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2961 p ec83087_5791_1_2065 ec83087_5791_1_1996 Bool.true Bool.true (ec83087_5791_1_2961 p ec83087_5791_1_1235 ec83087_5791_1_1653 Bool.false Bool.true (ec83087_5791_1_2945 p ec83087_5791_1_1154 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_2916 p) ec83087_5791_1_465 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1100 (nat_lit 0) (ec83087_5791_1_2928 p ec83087_5791_1_136 ec83087_5791_1_465 ec83087_5791_1_860 (ec83087_5791_1_4551 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_5791_1_2916 p)) ec83087_5791_1_956)) (ec83087_5791_1_2945 p ec83087_5791_1_1599 Bool.true (nat_lit 4095) (ec83087_5791_1_2951 p ec83087_5791_1_1324 ec83087_5791_1_461 ec83087_5791_1_1245 ec83087_5791_1_991 (ec83087_5791_1_2938 p ec83087_5791_1_1289 ec83087_5791_1_1218 (nat_lit 10) (ec83087_5791_1_2928 p ec83087_5791_1_388 ec83087_5791_1_1289 (ec83087_5791_1_2063 p) (ec83087_5791_1_2921 p))) (ec83087_5791_1_2947 p ec83087_5791_1_280 ec83087_5791_1_780 (nat_lit 7) (ec83087_5791_1_4744 p)) ec83087_5791_1_4927))) (ec83087_5791_1_5838 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5972 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (ec83087_5791_1_1549 p) ec83087_5791_1_3100 → @LT.lt Real Real.instLT (ec83087_5791_1_1439 p) (ec83087_5791_1_1549 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2274 ec83087_5791_1_3100) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5057 p m ν ℓ t (ec83087_5791_1_1439 p) (ec83087_5791_1_1549 p) ec83087_5791_1_2274 ec83087_5791_1_3100 (ec83087_5791_1_5929 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5973 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @Eq Real (ec83087_5791_1_1308 p) (ec83087_5791_1_282 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2421 ec83087_5791_1_2658) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5778 p m ν ℓ t (ec83087_5791_1_5053 p m ν ℓ t ec83087_5791_1_1669 (ec83087_5791_1_1308 p) (ec83087_5791_1_4955 p m ν ℓ t) (ec83087_5791_1_5344 p m ν ℓ t))

omit fit hP hm hL in
private theorem ec83087_5791_1_5974 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2421 ec83087_5791_1_2658) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5973 p m ν ℓ t (ec83087_5791_1_1103 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5979 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_451 ec83087_5791_1_1904 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1315 p) ec83087_5791_1_451) (Nat.add ec83087_5791_1_2188 ec83087_5791_1_1904) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5062 p m ν ℓ t (ec83087_5791_1_1315 p) ec83087_5791_1_451 ec83087_5791_1_2188 ec83087_5791_1_1904 (ec83087_5791_1_5938 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5981 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (ec83087_5791_1_1417 p) ec83087_5791_1_2084 → @Eq Real (ec83087_5791_1_1417 p) (ec83087_5791_1_1315 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2197 ec83087_5791_1_2084) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5056 p m ν ℓ t (ec83087_5791_1_1315 p) (ec83087_5791_1_1417 p) ec83087_5791_1_2197 ec83087_5791_1_2084 (ec83087_5791_1_5939 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5996 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) ec83087_5791_1_1147 (ec83087_5791_1_4592 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5049 p m ν ℓ t ec83087_5791_1_1147 (ec83087_5791_1_3754 p m ν ℓ t) (ec83087_5791_1_4592 p m ν ℓ t) (ec83087_5791_1_5937 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5997 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (ec83087_5791_1_3754 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1762 ec83087_5791_1_1147) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5053 p m ν ℓ t ec83087_5791_1_1147 (ec83087_5791_1_3754 p m ν ℓ t) (ec83087_5791_1_4592 p m ν ℓ t) (ec83087_5791_1_5937 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5998 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_3754 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1762 ec83087_5791_1_1147) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5050 p m ν ℓ t ec83087_5791_1_1147 (ec83087_5791_1_3754 p m ν ℓ t) (ec83087_5791_1_4592 p m ν ℓ t) (ec83087_5791_1_5937 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5999 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_1576 (ec83087_5791_1_1379 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) (Nat.add ec83087_5791_1_2065 ec83087_5791_1_1996) ec83087_5791_1_1576 (ec83087_5791_1_1379 p) (Nat.add ec83087_5791_1_1044 ec83087_5791_1_1267) (ec83087_5791_1_722 ec83087_5791_1_170) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5791_1_2916 p) ec83087_5791_1_465 ec83087_5791_1_1323 ec83087_5791_1_1044 ec83087_5791_1_1267 (ec83087_5791_1_2930 p ec83087_5791_1_136 ec83087_5791_1_465 ec83087_5791_1_860 (ec83087_5791_1_4551 p)) (ec83087_5791_1_2947 p ec83087_5791_1_1289 ec83087_5791_1_1201 (nat_lit 64) (ec83087_5791_1_2930 p ec83087_5791_1_388 ec83087_5791_1_1289 (ec83087_5791_1_2063 p) (ec83087_5791_1_2921 p)))) (ec83087_5791_1_2928 p ec83087_5791_1_170 (ec83087_5791_1_1379 p) ec83087_5791_1_1385 (ec83087_5791_1_4268 p)) (nat_lit 639) ((by decide +kernel)) (ec83087_5791_1_5940 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6026 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.mul (Nat.succ (nat_lit 196607)) ec83087_5791_1_3665) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5055 p m ν ℓ t ec83087_5791_1_3665 Bool.false (nat_lit 196607) (ec83087_5791_1_5974 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6048 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5791_1_3754 p m ν ℓ t))) (Nat.mul (nat_lit 65536) ec83087_5791_1_2108) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5058 p m ν ℓ t (ec83087_5791_1_3754 p m ν ℓ t) ec83087_5791_1_2108 (nat_lit 65536) (ec83087_5791_1_5998 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6050 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @Eq Real (ec83087_5791_1_1601 p) (ec83087_5791_1_1501 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3701 ec83087_5791_1_2604) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5782 p m ν ℓ t (ec83087_5791_1_5053 p m ν ℓ t ec83087_5791_1_1620 (ec83087_5791_1_1601 p) (ec83087_5791_1_4918 p m ν ℓ t) (ec83087_5791_1_5374 p m ν ℓ t))

omit fit hP hm hL in
private theorem ec83087_5791_1_6051 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) ec83087_5791_1_983 (ec83087_5791_1_4520 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5049 p m ν ℓ t ec83087_5791_1_983 (ec83087_5791_1_1417 p) (ec83087_5791_1_4520 p m ν ℓ t) (ec83087_5791_1_5996 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6052 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (ec83087_5791_1_1417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1762 ec83087_5791_1_983) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5053 p m ν ℓ t ec83087_5791_1_983 (ec83087_5791_1_1417 p) (ec83087_5791_1_4520 p m ν ℓ t) (ec83087_5791_1_5996 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6053 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1417 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1762 ec83087_5791_1_983) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5050 p m ν ℓ t ec83087_5791_1_983 (ec83087_5791_1_1417 p) (ec83087_5791_1_4520 p m ν ℓ t) (ec83087_5791_1_5996 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6060 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_5791_1_1316 p) ec83087_5791_1_534 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_5791_1_1316 p) ec83087_5791_1_534) (ec83087_5791_1_1379 p) ec83087_5791_1_1576 (ec83087_5791_1_303 (ec83087_5791_1_1316 p) ec83087_5791_1_280 ((ec83087_5791_1_1182 p).1 (ec83087_5791_1_5139 p))) (ec83087_5791_1_5999 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6061 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3701 ec83087_5791_1_2604) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6050 p m ν ℓ t (ec83087_5791_1_4306 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_1316 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec83087_5791_1_1316 p) ec83087_5791_1_534 (ec83087_5791_1_6060 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6094 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @LE.le Real Real.instLE (ec83087_5791_1_1299 p) (ec83087_5791_1_362 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2422 ec83087_5791_1_2499) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5663 p m ν ℓ t (ec83087_5791_1_5516 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6098 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2422 ec83087_5791_1_2499) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6094 p m ν ℓ t (ec83087_5791_1_3759 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6120 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (ec83087_5791_1_157 p) ec83087_5791_1_2365 → @LE.le Real Real.instLE (ec83087_5791_1_1417 p) (ec83087_5791_1_157 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2089 ec83087_5791_1_2365) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5063 p m ν ℓ t (ec83087_5791_1_1417 p) (ec83087_5791_1_157 p) ec83087_5791_1_2089 ec83087_5791_1_2365 (ec83087_5791_1_6053 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6123 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_3738 p m ν ℓ t) ec83087_5791_1_451) ec83087_5791_1_2851 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5791_1_3754 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_3738 p m ν ℓ t) ec83087_5791_1_451) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2208 ec83087_5791_1_2851) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5057 p m ν ℓ t (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5791_1_3754 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_3738 p m ν ℓ t) ec83087_5791_1_451) ec83087_5791_1_2208 ec83087_5791_1_2851 (ec83087_5791_1_6048 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6130 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.mul (Nat.succ (nat_lit 196607)) ec83087_5791_1_4081) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5055 p m ν ℓ t ec83087_5791_1_4081 Bool.false (nat_lit 196607) (ec83087_5791_1_6061 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6131 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_2145 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1762 ec83087_5791_1_893) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5050 p m ν ℓ t ec83087_5791_1_893 (ec83087_5791_1_2145 p m ν ℓ) (ec83087_5791_1_4404 p m ν ℓ t) (ec83087_5791_1_6051 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) ec83087_5791_1_893 (ec83087_5791_1_4404 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5049 p m ν ℓ t ec83087_5791_1_893 (ec83087_5791_1_2145 p m ν ℓ) (ec83087_5791_1_4404 p m ν ℓ t) (ec83087_5791_1_6051 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (ec83087_5791_1_2145 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1762 ec83087_5791_1_893) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5053 p m ν ℓ t ec83087_5791_1_893 (ec83087_5791_1_2145 p m ν ℓ) (ec83087_5791_1_4404 p m ν ℓ t) (ec83087_5791_1_6051 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6157 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.mul (Nat.succ (nat_lit 196607)) ec83087_5791_1_3565) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5055 p m ν ℓ t ec83087_5791_1_3565 Bool.false (nat_lit 196607) (ec83087_5791_1_6098 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6168 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5791_1_2145 p m ν ℓ))) (Nat.mul (nat_lit 2) ec83087_5791_1_2024) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5058 p m ν ℓ t (ec83087_5791_1_2145 p m ν ℓ) ec83087_5791_1_2024 (nat_lit 2) (ec83087_5791_1_6131 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (ec83087_5791_1_1316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1762 ec83087_5791_1_630) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5053 p m ν ℓ t ec83087_5791_1_630 (ec83087_5791_1_1316 p) (ec83087_5791_1_4348 p m ν ℓ t) (ec83087_5791_1_6132 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) ec83087_5791_1_630 (ec83087_5791_1_4348 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5049 p m ν ℓ t ec83087_5791_1_630 (ec83087_5791_1_1316 p) (ec83087_5791_1_4348 p m ν ℓ t) (ec83087_5791_1_6132 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1316 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1762 ec83087_5791_1_630) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5050 p m ν ℓ t ec83087_5791_1_630 (ec83087_5791_1_1316 p) (ec83087_5791_1_4348 p m ν ℓ t) (ec83087_5791_1_6132 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_4102 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3623 ec83087_5791_1_4102) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5060 p m ν ℓ t ec83087_5791_1_3623 ec83087_5791_1_4102 Bool.false Bool.false (ec83087_5791_1_6157 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @Eq Real (ec83087_5791_1_1299 p) (ec83087_5791_1_308 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2510 ec83087_5791_1_2385) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5640 p m ν ℓ t (ec83087_5791_1_5618 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6228 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2510 ec83087_5791_1_2385) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6227 p m ν ℓ t (ec83087_5791_1_1104 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6230 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (ec83087_5791_1_1534 p) ec83087_5791_1_2711 → @LT.lt Real Real.instLT (ec83087_5791_1_2203 p m ν ℓ) (ec83087_5791_1_1534 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2061 ec83087_5791_1_2711) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5057 p m ν ℓ t (ec83087_5791_1_2203 p m ν ℓ) (ec83087_5791_1_1534 p) ec83087_5791_1_2061 ec83087_5791_1_2711 (ec83087_5791_1_6168 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (ec83087_5791_1_1418 p) ec83087_5791_1_1936 → @Eq Real (ec83087_5791_1_1418 p) (ec83087_5791_1_1316 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_1981 ec83087_5791_1_1936) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5056 p m ν ℓ t (ec83087_5791_1_1316 p) (ec83087_5791_1_1418 p) ec83087_5791_1_1981 ec83087_5791_1_1936 (ec83087_5791_1_6190 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1418 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1762 ec83087_5791_1_358) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5050 p m ν ℓ t ec83087_5791_1_358 (ec83087_5791_1_1418 p) (ec83087_5791_1_4263 p m ν ℓ t) (ec83087_5791_1_6189 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) ec83087_5791_1_358 (ec83087_5791_1_4263 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5049 p m ν ℓ t ec83087_5791_1_358 (ec83087_5791_1_1418 p) (ec83087_5791_1_4263 p m ν ℓ t) (ec83087_5791_1_6189 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (ec83087_5791_1_1418 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1762 ec83087_5791_1_358) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5053 p m ν ℓ t ec83087_5791_1_358 (ec83087_5791_1_1418 p) (ec83087_5791_1_4263 p m ν ℓ t) (ec83087_5791_1_6189 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.mul (Nat.succ (nat_lit 196607)) ec83087_5791_1_3556) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5055 p m ν ℓ t ec83087_5791_1_3556 Bool.false (nat_lit 196607) (ec83087_5791_1_6228 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (ec83087_5791_1_363 p) ec83087_5791_1_2300 → @LE.le Real Real.instLE (ec83087_5791_1_1418 p) (ec83087_5791_1_363 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_1957 ec83087_5791_1_2300) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5063 p m ν ℓ t (ec83087_5791_1_1418 p) (ec83087_5791_1_363 p) ec83087_5791_1_1957 ec83087_5791_1_2300 (ec83087_5791_1_6237 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) ec83087_5791_1_236 (ec83087_5791_1_3846 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5049 p m ν ℓ t ec83087_5791_1_236 (ec83087_5791_1_2884 m ν t) (ec83087_5791_1_3846 p m ν ℓ t) (ec83087_5791_1_6238 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (ec83087_5791_1_2884 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1762 ec83087_5791_1_236) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5053 p m ν ℓ t ec83087_5791_1_236 (ec83087_5791_1_2884 m ν t) (ec83087_5791_1_3846 p m ν ℓ t) (ec83087_5791_1_6238 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_2884 m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1762 ec83087_5791_1_236) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5050 p m ν ℓ t ec83087_5791_1_236 (ec83087_5791_1_2884 m ν t) (ec83087_5791_1_3846 p m ν ℓ t) (ec83087_5791_1_6238 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t) ec83087_5791_1_123 (ec83087_5791_1_3784 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5049 p m ν ℓ t ec83087_5791_1_123 ec83087_5791_1_280 (ec83087_5791_1_3784 p m ν ℓ t) (ec83087_5791_1_6299 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1762 ec83087_5791_1_123) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5050 p m ν ℓ t ec83087_5791_1_123 ec83087_5791_1_280 (ec83087_5791_1_3784 p m ν ℓ t) (ec83087_5791_1_6299 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1762 ec83087_5791_1_123) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5053 p m ν ℓ t ec83087_5791_1_123 ec83087_5791_1_280 (ec83087_5791_1_3784 p m ν ℓ t) (ec83087_5791_1_6299 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (ec83087_5791_1_2145 p m ν ℓ) ec83087_5791_1_2037 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_2884 m ν t) (ec83087_5791_1_2145 p m ν ℓ)) (Nat.add ec83087_5791_1_1908 ec83087_5791_1_2037) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5062 p m ν ℓ t (ec83087_5791_1_2884 m ν t) (ec83087_5791_1_2145 p m ν ℓ) ec83087_5791_1_1908 ec83087_5791_1_2037 (ec83087_5791_1_6300 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (ec83087_5791_1_2448 m ν t) ec83087_5791_1_2572 → @Eq Real (ec83087_5791_1_2884 m ν t) (ec83087_5791_1_2448 m ν t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_1901 ec83087_5791_1_2572) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5059 p m ν ℓ t (ec83087_5791_1_2884 m ν t) (ec83087_5791_1_2448 m ν t) ec83087_5791_1_1901 ec83087_5791_1_2572 (ec83087_5791_1_6301 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @LT.lt Real Real.instLT (ec83087_5791_1_2203 p m ν ℓ) (ec83087_5791_1_1534 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2061 ec83087_5791_1_2711) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6230 p m ν ℓ t (ec83087_5791_1_5345 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @LT.lt Real Real.instLT (ec83087_5791_1_1601 p) (ec83087_5791_1_3754 p m ν ℓ t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2584 ec83087_5791_1_2138) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5413 p m ν ℓ t (ec83087_5791_1_5997 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec83087_5791_1_280)) (Nat.mul (nat_lit 18446744073709551616) ec83087_5791_1_1860) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5058 p m ν ℓ t ec83087_5791_1_280 ec83087_5791_1_1860 (nat_lit 18446744073709551616) (ec83087_5791_1_6360 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_5791_1_280) (Nat.mul (nat_lit 1048576) ec83087_5791_1_1870) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5061 p m ν ℓ t ec83087_5791_1_280 ec83087_5791_1_1870 (nat_lit 1048576) (ec83087_5791_1_6361 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @Eq Real (ec83087_5791_1_152 p) (ec83087_5791_1_1304 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2268 ec83087_5791_1_2444) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5873 p m ν ℓ t (ec83087_5791_1_5567 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2268 ec83087_5791_1_2444) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6412 p m ν ℓ t (ec83087_5791_1_1474 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_3738 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1762 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5050 p m ν ℓ t (nat_lit 1) (ec83087_5791_1_3738 p m ν ℓ t) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29948245430391919615230268497876222836)) (ec83087_5791_1_6359 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (ec83087_5791_1_3738 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1762 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5053 p m ν ℓ t (nat_lit 1) (ec83087_5791_1_3738 p m ν ℓ t) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29948245430391919615230268497876222836)) (ec83087_5791_1_6359 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add (nat_lit 0) ec83087_5791_1_1870) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5057 p m ν ℓ t OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 (nat_lit 0) ec83087_5791_1_1870 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_5052 p m ν ℓ t)) (ec83087_5791_1_6361 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add (nat_lit 0) ec83087_5791_1_1870) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6453 p m ν ℓ t OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

omit fit hP hm hL in
private theorem ec83087_5791_1_6459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (ec83087_5791_1_1316 p) ec83087_5791_1_1993 → @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_1316 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_1896 ec83087_5791_1_1993) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5057 p m ν ℓ t ec83087_5791_1_534 (ec83087_5791_1_1316 p) ec83087_5791_1_1896 ec83087_5791_1_1993 (ec83087_5791_1_6410 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.mul (Nat.succ (nat_lit 589823)) ec83087_5791_1_3485) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5055 p m ν ℓ t ec83087_5791_1_3485 Bool.false (nat_lit 589823) (ec83087_5791_1_6413 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_451 ec83087_5791_1_1904 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_3738 p m ν ℓ t) ec83087_5791_1_451) (Nat.add ec83087_5791_1_1825 ec83087_5791_1_1904) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5062 p m ν ℓ t (ec83087_5791_1_3738 p m ν ℓ t) ec83087_5791_1_451 ec83087_5791_1_1825 ec83087_5791_1_1904 (ec83087_5791_1_6415 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (ec83087_5791_1_3694 p m ν ℓ t) ec83087_5791_1_2998 → @Eq Real (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_3694 p m ν ℓ t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_1817 ec83087_5791_1_2998) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5059 p m ν ℓ t (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_3694 p m ν ℓ t) ec83087_5791_1_1817 ec83087_5791_1_2998 (ec83087_5791_1_6414 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.mul (Nat.succ (nat_lit 7487061357597979902589253907693699071)) ec83087_5791_1_1914) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5055 p m ν ℓ t ec83087_5791_1_1914 Bool.true (nat_lit 7487061357597979902589253907693699071) (ec83087_5791_1_6454 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_4054 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3515 ec83087_5791_1_4054) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5060 p m ν ℓ t ec83087_5791_1_3515 ec83087_5791_1_4054 Bool.false Bool.false (ec83087_5791_1_6460 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @LT.lt Real Real.instLT (ec83087_5791_1_1534 p) (ec83087_5791_1_3738 p m ν ℓ t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2688 ec83087_5791_1_1825) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5057 p m ν ℓ t (ec83087_5791_1_1534 p) (ec83087_5791_1_3738 p m ν ℓ t) ec83087_5791_1_2688 ec83087_5791_1_1825 (ec83087_5791_1_5050 p m ν ℓ t ec83087_5791_1_1740 (ec83087_5791_1_1534 p) (ec83087_5791_1_4975 p m ν ℓ t) (ec83087_5791_1_5051 p m ν ℓ t)) (ec83087_5791_1_6415 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @Eq Real (ec83087_5791_1_1304 p) (ec83087_5791_1_273 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2391 ec83087_5791_1_2263) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5777 p m ν ℓ t (ec83087_5791_1_5825 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2391 ec83087_5791_1_2263) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6559 p m ν ℓ t (ec83087_5791_1_1109 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.mul (Nat.succ (nat_lit 589823)) ec83087_5791_1_3469) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5055 p m ν ℓ t ec83087_5791_1_3469 Bool.false (nat_lit 589823) (ec83087_5791_1_6560 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_3619 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3499 ec83087_5791_1_3619) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5060 p m ν ℓ t ec83087_5791_1_3499 ec83087_5791_1_3619 Bool.false Bool.false (ec83087_5791_1_6588 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @Eq Real (ec83087_5791_1_1381 p) (ec83087_5791_1_605 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2364 ec83087_5791_1_2242) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5856 p m ν ℓ t (ec83087_5791_1_5890 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2364 ec83087_5791_1_2242) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6636 p m ν ℓ t (ec83087_5791_1_1189 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.mul (Nat.succ (nat_lit 40587440947199)) ec83087_5791_1_3418) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5055 p m ν ℓ t ec83087_5791_1_3418 Bool.false (nat_lit 40587440947199) (ec83087_5791_1_6637 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @Eq Real (ec83087_5791_1_2884 m ν t) (ec83087_5791_1_2448 m ν t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_1901 ec83087_5791_1_2572) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6364 p m ν ℓ t (ec83087_5791_1_5483 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @LE.le Real Real.instLE (ec83087_5791_1_1417 p) (ec83087_5791_1_157 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2089 ec83087_5791_1_2365) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6120 p m ν ℓ t (ec83087_5791_1_5691 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2089 ec83087_5791_1_2365) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6673 p m ν ℓ t (ec83087_5791_1_2049 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_3689 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3458 ec83087_5791_1_3689) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5060 p m ν ℓ t ec83087_5791_1_3458 ec83087_5791_1_3689 Bool.false Bool.false (ec83087_5791_1_6653 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6708 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.mul (Nat.succ (nat_lit 619315199)) ec83087_5791_1_3308) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5055 p m ν ℓ t ec83087_5791_1_3308 Bool.false (nat_lit 619315199) (ec83087_5791_1_6677 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6738 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_1901 ec83087_5791_1_2572) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6657 p m ν ℓ t (ec83087_5791_1_5332 m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_4383 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3357 ec83087_5791_1_4383) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5060 p m ν ℓ t ec83087_5791_1_3357 ec83087_5791_1_4383 Bool.false Bool.true (ec83087_5791_1_6708 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.mul (Nat.succ (nat_lit 15)) ec83087_5791_1_3345) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5055 p m ν ℓ t ec83087_5791_1_3345 Bool.false (nat_lit 15) (ec83087_5791_1_6738 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_3238 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3379 ec83087_5791_1_3238) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5060 p m ν ℓ t ec83087_5791_1_3379 ec83087_5791_1_3238 Bool.false Bool.false (ec83087_5791_1_6765 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @LE.le Real Real.instLE (ec83087_5791_1_1418 p) (ec83087_5791_1_363 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_1957 ec83087_5791_1_2300) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6297 p m ν ℓ t (ec83087_5791_1_5756 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6825 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_1957 ec83087_5791_1_2300) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6823 p m ν ℓ t (ec83087_5791_1_2104 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6849 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @Eq Real (ec83087_5791_1_1417 p) (ec83087_5791_1_1315 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2197 ec83087_5791_1_2084) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5981 p m ν ℓ t (ec83087_5791_1_6052 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6850 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2197 ec83087_5791_1_2084) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6849 p m ν ℓ t (ec83087_5791_1_1377 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6860 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.mul (Nat.succ (nat_lit 405874409471999999)) ec83087_5791_1_3194) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5055 p m ν ℓ t ec83087_5791_1_3194 Bool.false (nat_lit 405874409471999999) (ec83087_5791_1_6825 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6887 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.mul (Nat.succ (nat_lit 619315199)) ec83087_5791_1_3207) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5055 p m ν ℓ t ec83087_5791_1_3207 Bool.false (nat_lit 619315199) (ec83087_5791_1_6850 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6992 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3623 ec83087_5791_1_4102) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6220 p m ν ℓ t (ec83087_5791_1_6130 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7017 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1315 p) ec83087_5791_1_451) (Nat.add ec83087_5791_1_2188 ec83087_5791_1_1904) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5979 p m ν ℓ t (ec83087_5791_1_6411 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7020 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_4496 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_4494 ec83087_5791_1_4496) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5060 p m ν ℓ t ec83087_5791_1_4494 ec83087_5791_1_4496 Bool.false Bool.true (ec83087_5791_1_6992 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7060 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @Eq Real (ec83087_5791_1_1418 p) (ec83087_5791_1_1316 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_1981 ec83087_5791_1_1936) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6231 p m ν ℓ t (ec83087_5791_1_6239 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7061 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_1981 ec83087_5791_1_1936) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_7060 p m ν ℓ t (ec83087_5791_1_1375 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_2884 m ν t) (ec83087_5791_1_2145 p m ν ℓ)) (Nat.add ec83087_5791_1_1908 ec83087_5791_1_2037) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6362 p m ν ℓ t (ec83087_5791_1_6133 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7083 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.mul (Nat.succ (nat_lit 405874409471999999)) ec83087_5791_1_2995) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5055 p m ν ℓ t ec83087_5791_1_2995 Bool.false (nat_lit 405874409471999999) (ec83087_5791_1_7061 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7106 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_3237 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3051 ec83087_5791_1_3237) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5060 p m ν ℓ t ec83087_5791_1_3051 ec83087_5791_1_3237 Bool.false Bool.false (ec83087_5791_1_7083 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7146 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_1316 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_1896 ec83087_5791_1_1993) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6459 p m ν ℓ t (ec83087_5791_1_6188 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5052 p m ν ℓ t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_3738 p m ν ℓ t) ec83087_5791_1_451) (Nat.add ec83087_5791_1_1825 ec83087_5791_1_1904) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6467 p m ν ℓ t (ec83087_5791_1_6411 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3458 ec83087_5791_1_3689) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6692 p m ν ℓ t (ec83087_5791_1_6026 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3499 ec83087_5791_1_3619) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6613 p m ν ℓ t (ec83087_5791_1_6281 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_4569 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_4300 ec83087_5791_1_4569) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5060 p m ν ℓ t ec83087_5791_1_4300 ec83087_5791_1_4569 Bool.false Bool.false (ec83087_5791_1_7289 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @LT.lt Real Real.instLT (ec83087_5791_1_1439 p) (ec83087_5791_1_1549 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2274 ec83087_5791_1_3100) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5972 p m ν ℓ t (ec83087_5791_1_7017 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2274 ec83087_5791_1_3100) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_7501 p m ν ℓ t (ec83087_5791_1_1705 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.mul (Nat.succ (nat_lit 619315199)) ec83087_5791_1_3834) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5055 p m ν ℓ t ec83087_5791_1_3834 Bool.true (nat_lit 619315199) (ec83087_5791_1_7502 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_3705 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3857 ec83087_5791_1_3705) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5060 p m ν ℓ t ec83087_5791_1_3857 ec83087_5791_1_3705 Bool.true Bool.true (ec83087_5791_1_7520 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_1896 ec83087_5791_1_1993) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_7146 p m ν ℓ t (ec83087_5791_1_6062 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.mul (Nat.succ (nat_lit 405874409471999999)) ec83087_5791_1_2982) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5055 p m ν ℓ t ec83087_5791_1_2982 Bool.true (nat_lit 405874409471999999) (ec83087_5791_1_7628 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_3536 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3014 ec83087_5791_1_3536) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5060 p m ν ℓ t ec83087_5791_1_3014 ec83087_5791_1_3536 Bool.true Bool.true (ec83087_5791_1_7651 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @Eq Real (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_3694 p m ν ℓ t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_1817 ec83087_5791_1_2998) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6478 p m ν ℓ t (ec83087_5791_1_7062 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_1817 ec83087_5791_1_2998) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_7715 p m ν ℓ t (ec83087_5791_1_3686 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5791_1_3754 p m ν ℓ t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_3738 p m ν ℓ t) ec83087_5791_1_451) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2208 ec83087_5791_1_2851) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6123 p m ν ℓ t (ec83087_5791_1_7243 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.mul (Nat.succ (nat_lit 15)) ec83087_5791_1_3618) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5055 p m ν ℓ t ec83087_5791_1_3618 Bool.false (nat_lit 15) (ec83087_5791_1_7717 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_4308 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3645 ec83087_5791_1_4308) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5060 p m ν ℓ t ec83087_5791_1_3645 ec83087_5791_1_4308 Bool.false Bool.false (ec83087_5791_1_7733 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3379 ec83087_5791_1_3238) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6792 p m ν ℓ t (ec83087_5791_1_6860 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7797 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_4598 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_4162 ec83087_5791_1_4598) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5060 p m ν ℓ t ec83087_5791_1_4162 ec83087_5791_1_4598 Bool.false Bool.true (ec83087_5791_1_7767 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7959 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3051 ec83087_5791_1_3237) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_7106 p m ν ℓ t (ec83087_5791_1_6887 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8156 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3515 ec83087_5791_1_4054) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6509 p m ν ℓ t (ec83087_5791_1_7959 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3645 ec83087_5791_1_4308) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_7761 p m ν ℓ t (ec83087_5791_1_7251 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_4300 ec83087_5791_1_4569) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_7327 p m ν ℓ t (ec83087_5791_1_8217 p m ν ℓ t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8836 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec83087_5791_1_1534 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec83087_5791_1_2393 m ν t))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec83087_5791_1_1534 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 5) (ec83087_5791_1_2393 m ν t)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_4433 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8910 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_4496 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_4494 ec83087_5791_1_4496) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_7020 p m ν ℓ t

omit fit hP hm hL in
private theorem ec83087_5791_1_8925 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @LT.lt Real Real.instLT (ec83087_5791_1_2203 p m ν ℓ) (ec83087_5791_1_1534 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_2061 ec83087_5791_1_2711) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_6378 p m ν ℓ t

omit fit hP hm hL in
private theorem ec83087_5791_1_8931 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_3510 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.mul (Nat.succ (nat_lit 7)) ec83087_5791_1_3510) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5104 p m ν ℓ t

omit fit hP hm hL in
private theorem ec83087_5791_1_8935 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_3536 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3014 ec83087_5791_1_3536) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_7668 p m ν ℓ t

omit fit hP hm hL in
private theorem ec83087_5791_1_8946 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29948245430391919615230268497876222836) ec83087_5791_1_1762 (ec83087_5791_1_4993 p m ν ℓ t)) (Nat.add ec83087_5791_1_4997 ec83087_5791_1_5111) Bool.true → @LE.le Real Real.instLE (ec83087_5791_1_1534 p) (ec83087_5791_1_2475 m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_5715 p m ν ℓ t

omit fit hP hm hL in
private theorem ec83087_5791_1_8951 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p)) → @LT.lt Real Real.instLT (ec83087_5791_1_1534 p) (ec83087_5791_1_3738 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (h : Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p))) ↦ ec83087_5791_1_3921 p m ν ℓ t h

omit fit hP hm hL in
private theorem ec83087_5791_1_8952 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_3738 p m ν ℓ t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (h : Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p))) ↦ ec83087_5791_1_4090 p m ν ℓ t (ec83087_5791_1_8951 p m ν ℓ t h)

omit fit hP hm hL in
private theorem ec83087_5791_1_8953 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1534 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_3738 p m ν ℓ t)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (h : Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p))) ↦ ec83087_5791_1_3929 p m ν ℓ t (ec83087_5791_1_8951 p m ν ℓ t h) (ec83087_5791_1_4193 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_8955 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_4139 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_3516 ec83087_5791_1_4139) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (h : Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p))) ↦ ec83087_5791_1_5149 p m ν ℓ t (ec83087_5791_1_5097 p m ν ℓ t (ec83087_5791_1_6388 p m ν ℓ t (ec83087_5791_1_8953 p m ν ℓ t h)))

omit fit hP hm hL in
private theorem ec83087_5791_1_8957 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_5111 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_4997 ec83087_5791_1_5111) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (h : Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p))) ↦ ec83087_5791_1_5347 p m ν ℓ t (ec83087_5791_1_5299 p m ν ℓ t (ec83087_5791_1_5169 p m ν ℓ t (ec83087_5791_1_5112 p m ν ℓ t (ec83087_5791_1_5087 p m ν ℓ t (ec83087_5791_1_6555 p m ν ℓ t (ec83087_5791_1_8951 p m ν ℓ t h))) (ec83087_5791_1_6496 p m ν ℓ t)) (ec83087_5791_1_8156 p m ν ℓ t)) (ec83087_5791_1_8441 p m ν ℓ t))

omit fit hP hm hL in
private theorem ec83087_5791_1_8958 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) ec83087_5791_1_4829 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5052 p m ν ℓ t) (Nat.add ec83087_5791_1_4783 ec83087_5791_1_4829) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (h : Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p))) ↦ ec83087_5791_1_5326 p m ν ℓ t (ec83087_5791_1_7797 p m ν ℓ t (ec83087_5791_1_6760 p m ν ℓ t (ec83087_5791_1_7552 p m ν ℓ t (ec83087_5791_1_5107 p m ν ℓ t (ec83087_5791_1_7726 p m ν ℓ t (ec83087_5791_1_3770 p m ν ℓ t (ec83087_5791_1_3747 p m ν ℓ t (ec83087_5791_1_8952 p m ν ℓ t h))))))))

omit fit hP hm hL in
private theorem ec83087_5791_1_9112_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec83087_5791_1_8890 p m ν ℓ) (ec83087_5791_1_1534 p) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec83087_5791_1_1534 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 5) (ec83087_5791_1_2393 m ν t)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (h : Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec83087_5791_1_8890 p m ν ℓ) (ec83087_5791_1_1534 p)) ↦ ec83087_5791_1_8836 p m ν t (ec83087_5791_1_8946 p m ν ℓ t (ec83087_5791_1_8957 p m ν ℓ t h (ec83087_5791_1_8958 p m ν ℓ t h (ec83087_5791_1_8910 p m ν ℓ t (ec83087_5791_1_8955 p m ν ℓ t h (ec83087_5791_1_8935 p m ν ℓ t (ec83087_5791_1_8931 p m ν ℓ t (ec83087_5791_1_8925 p m ν ℓ t h_1))))))))

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9112_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9112_q842_oai
