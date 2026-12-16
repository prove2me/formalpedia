-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Pad.wrap_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:31:30.244654+00:00
-- url     : https://prove2.me/submissions/59f565d3-efaf-4ded-9622-b599b76730e7

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Definitions.hex_71.hex_1e.Def_OAIQ842AE010
import Theorems.hex_63.hex_88.Thm_OAI_NumberTheory_ABC_Decoder_central_comm_q842
import Theorems.hex_82.hex_51.Thm_OAI_NumberTheory_ABC_Effective_Fold_Tiny_mono_q842
import Theorems.hex_77.hex_b6.Thm_OAI_NumberTheory_ABC_Effective_Fold_Tiny_mul_q842
import Theorems.hex_52.hex_44.Thm_OAI_NumberTheory_ABC_Effective_Params_X_pos_q842
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_98.hex_c5.Thm_OAI_NumberTheory_ABC_Effective_Params_one_le_X_q842
import Theorems.hex_cd.hex_e8.Thm_OAI_NumberTheory_ABC_Effective_Params_small_mod_q842
import Theorems.hex_e8.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_q842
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
import Theorems.hex_c4.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_q842
import Theorems.hex_b1.hex_5b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_q842
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_4e.hex_eb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_de.hex_35.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842

section
-- module Solutions.OAIQ842AE.ABC_Decoder_Group
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.Slot.central_root
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Root-entry calculations

Multiplication law, elementary transvections and central translations.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.LinearAlgebra

variable {s : ℕ} {R S : Type*} [CommRing R] [CommRing S]

theorem entry_ext {g h : G s R} (hgh : ∀ r, entry g r = entry h r) : g = h :=
  Unitriangular.ext_lt fun i j hij => hgh ⟨i,j,hij⟩

@[simp] theorem ofEntry_entry (g : G s R) : G.ofEntry (entry g) = g :=
  entry_ext fun _ => entry_ofEntry ..

namespace Root

theorem mat_elem (r : Root s) (x : R) :
    (r.elem x).toMatrix = Matrix.transvection r.i r.j x := rfl

theorem entry_elem (r : Root s) (x : R) (t : Root s) :
    entry (r.elem x) t = if r = t then x else 0 := by
  rw [entry, mat_elem, Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply_ne t.lt.ne, zero_add, Matrix.single_apply]
  simp only [Root.ext_iff]

@[simp] theorem elem_zero (r : Root s) : r.elem (0:R) = 1 := by
  apply Unitriangular.toMatrix_injective
  rw [mat_elem, Unitriangular.toMatrix_one, Matrix.transvection_zero]

@[simp] theorem map_elem (f : R →+* S) (r : Root s) (x : R) :
    Unitriangular.map f (r.elem x) = r.elem (f x) :=
  entry_ext fun t => by simp [entry_elem, apply_ite f]

end Root

@[simp] theorem simple_zero (i : Fin s) : simple i (0:R) = 1 := Root.elem_zero ..

@[simp] theorem map_simple (f : R →+* S) (i : Fin s) (x : R) :
    Unitriangular.map f (simple i x) = simple i (f x) :=
  Root.map_elem ..

variable (s) [NeZero s]

@[simp] theorem central_zero : central s (0:R) = 1 := Root.elem_zero ..

@[simp] theorem map_central (f : R →+* S) (x : R) :
    Unitriangular.map f (central s x) = central s (f x) :=
  Root.map_elem ..

end OAI.NumberTheory.ABC.Decoder
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_SmallMasks
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.Slot.central_root
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tiny masks for folding

* Basic facts on reduction of masks.
* Integer residue mod ℓ^s ≤ exp X²
* Bounds on hub-scale boxes and reduced masks.

The notations here help keep the folding construction separate from
the proof of the bridge.
-/

section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open Real (exp log)
open OAI.LinearAlgebra

variable {s : ℕ} {x y : G s ℤ} {W V : ℝ}

@[simp] lemma reduceHom_simple (ℓ : ℕ) (i : Fin s) (z : ℤ) :
    reduceHom s ℓ (simple i z) = simple i (z : ZMod (ℓ ^ s)) :=
  map_simple ..

@[simp] lemma reduceHom_central [NeZero s] (ℓ : ℕ) (z : ℤ) :
    reduceHom s ℓ (central s z) = central s (z : ZMod (ℓ ^ s)) :=
  map_central ..

@[simp] lemma reduceHom_reduce (ℓ : ℕ) (x : G s ℤ) :
    reduceHom s ℓ (reduce ℓ x) = reduceHom s ℓ x := by
  apply entry_ext
  intro r
  change ((Decoder.entry (reduce ℓ x) r : ℤ) : ZMod (ℓ ^ s)) = _
  rw [reduce, entry_ofEntry, ZMod.intCast_mod]
  rfl

lemma Tiny.of_entry (hW : 0 ≤ W) (h : ∀ r, |((Decoder.entry x r : ℤ) : ℝ)| ≤ exp W) :
    Tiny W x := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h ⟨i, j, hij⟩
  · rw [x.diag_one, Int.cast_one, abs_one]
    exact Real.one_le_exp hW
  · rw [x.below_diag_zero hij, Int.cast_zero, abs_zero]
    exact (Real.exp_pos _).le

lemma Tiny.elem (r : Root s) {z : ℤ} (hW : 0 ≤ W) (h : |(z : ℝ)| ≤ exp W) :
    Tiny W (r.elem z) := by
  apply Tiny.of_entry hW
  intro q
  rw [Root.entry_elem]
  split
  · exact h
  · simpa only [Int.cast_zero, abs_zero] using (Real.exp_pos W).le

lemma Tiny.central [NeZero s] {z : ℤ} (hW : 0 ≤ W) (h : |(z : ℝ)| ≤ exp W) :
    Tiny W (central s z) :=
  Tiny.elem _ hW h

end OAI.NumberTheory.ABC.Effective.Fold

namespace OAI.NumberTheory.ABC.Effective.Params
open ABC Decoder Transport Fold Real

variable (p : Params)

lemma tiny_reduce (ℓ : p.primes) (x : G p.s ℤ) :
    Tiny (p.X ^ 2) (reduce ℓ x) := by
  apply Tiny.of_entry (sq_nonneg _)
  intro r
  rw [reduce, entry_ofEntry]
  exact p.small_mod_q842 ℓ _

end OAI.NumberTheory.ABC.Effective.Params
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_Encoding
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding masks along a folded path

At the target we multiply each mask on the left by a buffer mask.
At a replacement prime `ℓ` we first reduce the entries modulo `ℓ^s`.
Matches between lists survive this encoding.

Reduction to chosen representatives need not preserve multiplication.
The additional buffer index lets us pass between small representatives
of a single residue class using `Pad.to_enc` and `Pad.of_enc`.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold
open ABC.Transport ABC.Decoder

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}

lemma fits_rep (x : G p.s ℤ) : FitsLabel (rep x) :=
  fun ℓ => ⟨(p.tiny_reduce ℓ x).mono_q842 (pow_le_pow_right₀ p.one_le_X_q842 (by decide)),
    reduceHom_reduce _ x⟩

namespace Pad

variable (b : Pad p P L)

variable {x y : p.Label → G p.s ℤ}

/-- Pay for a repair, except in the original scenario where identity suffices. -/
private lemma amendment (hx : FitsLabel x) (hy : FitsLabel y) (h : x none = y none) :
    FamilyTrip P Subtype.val (fun i j => b.mask j * x i) (fun i j => b.mask j * y i)
      (labelCost 0 (p.q * p.X ^ 200)) (1 / p.X ^ 50) := by
  classical
  choose R good rid using fun ℓ =>
    b.repair ℓ (hx ℓ).1 (hy ℓ).1 (by rw [(hx ℓ).2, (hy ℓ).2, h])
  refine ⟨fun i => i.elim 1 R, ?_, fun ℓ => (rid ℓ).trans (red_one ℓ.val).symm⟩
  rintro (_ | ℓ)
  · apply Good.one
    have := p.X_pos_q842
    simp [h]
    positivity
  · exact good ℓ

/-- Pass to canonical representatives, with padding. -/
theorem to_enc (hx : FitsLabel x) :
    FamilyTrip P Subtype.val (fun i j => b.mask j * x i) (fun i j => b.enc i (x none) j)
      (labelCost 0 (p.q * p.X ^ 200)) (1 / p.X ^ 50) :=
  b.amendment hx (fits_rep (x none)) rfl

/-- Pass to any tiny representatives, with padding. -/
theorem of_enc (hx : FitsLabel x) :
    FamilyTrip P Subtype.val (fun i j => b.enc i (x none) j) (fun i j => b.mask j * x i)
      (labelCost 0 (p.q * p.X ^ 200)) (1 / p.X ^ 50) :=
  b.amendment (fits_rep (x none)) hx rfl

end Pad
end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_PaddedPath
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From a folded path to a transport on the pad

Match each block of pads to its right translate by a small mask.
A repair modulo `ℓ^s` connects this translate to the encoded list.
Centrality lets us use the same match at the other end of the path,
after repairing the small translation for `ℓ`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}
    (b : Pad p P L)

private theorem Pad.start {x : G p.s ℤ} (hx : Tiny (p.X ^ 10) x) :
    FamilyTrip P Subtype.val (fun _ => b.mask) (fun i => b.enc i x)
      (connectorCost p) (connectorLeak p) := by
  rw [← zero_add (connectorCost p)]
  have hx' : FitsLabel (p := p) (fun _ => x) := fun _ => ⟨hx, rfl⟩
  exact (FamilyTrip.of_match P (b.match_small hx) (fun _ => id)).trans (b.to_enc hx')

variable (y : p.Label → ℤ)

private theorem Pad.stop {x : G p.s ℤ} (hx : Tiny (p.X ^ 10) x)
    (h : FitsLabel (fun i => central p.s (y i) * x)) :
    FamilyTrip P Subtype.val (fun i => b.enc i (central p.s (y none) * x))
      (fun i j => central p.s (y i) * b.mask j) (connectorCost p) (connectorLeak p) := by
  rw [← add_zero (connectorCost p)]
  refine (b.of_enc h).trans (l' := 1 / p.X ^ 50) ?_
  -- Uses centrality to match.
  have comm (i) (u : G p.s ℤ) :
      u * (central p.s (y i) * x) = central p.s (y i) * (u * x) := by
    rw [← mul_assoc, ← central_comm_q842, mul_assoc]
  simp_rw [comm]
  exact FamilyTrip.of_match P (b.match_small hx).symm (fun i u => central p.s (y i) * u)

variable (small : ∀ ℓ, |(y (some ℓ) : ℝ)| ≤ exp (p.X ^ 6))
    (cong : ∀ ℓ : p.primes, (ℓ.val : ℤ) ^ p.s ∣ y none - y (some ℓ))
include small cong

omit small cong in
private theorem ec4237_2497_1_41 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false (nat_lit 0)

omit small cong in
private theorem ec4237_2497_1_101 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec4237_2497_1_74) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4237_2497_1_74 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4237_2497_1_74 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec4237_2497_1_74

omit small cong in
private theorem ec4237_2497_1_104 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec4237_2497_1_74) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4237_2497_1_74 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec4237_2497_1_74 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4237_2497_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec4237_2497_1_74

omit small cong in
private theorem ec4237_2497_1_113 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec4237_2497_1_74), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4237_2497_1_74 s ec4237_2497_1_74 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec4237_2497_1_74

omit small cong in
private theorem ec4237_2497_1_114 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec4237_2497_1_74) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4237_2497_1_74 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec4237_2497_1_74 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4237_2497_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec4237_2497_1_74

omit small cong in
private theorem ec4237_2497_1_121 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec4237_2497_1_74) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec4237_2497_1_74 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec4237_2497_1_74 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec4237_2497_1_74 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec4237_2497_1_74 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec4237_2497_1_74

omit small cong in
private theorem ec4237_2497_1_304 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec4237_2497_1_233 ec4237_2497_1_42) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec4237_2497_1_42) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec4237_2497_1_42) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec4237_2497_1_233 ec4237_2497_1_42 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

omit small cong in
private theorem ec4237_2497_1_388 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec4237_2497_1_70 ec4237_2497_1_324 ec4237_2497_1_70 ec4237_2497_1_324 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec4237_2497_1_70 ec4237_2497_1_324

omit small cong in
private theorem ec4237_2497_1_389 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec4237_2497_1_70 ec4237_2497_1_324 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec4237_2497_1_70 ec4237_2497_1_324) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4237_2497_1_70 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec4237_2497_1_70 ec4237_2497_1_324

omit small cong in
private theorem ec4237_2497_1_390 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec4237_2497_1_70 ec4237_2497_1_324 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec4237_2497_1_70 ec4237_2497_1_324 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec4237_2497_1_70 ec4237_2497_1_324

omit small cong in
private theorem ec4237_2497_1_391 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec4237_2497_1_70 ec4237_2497_1_324 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec4237_2497_1_70 ec4237_2497_1_324) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4237_2497_1_70 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec4237_2497_1_70 ec4237_2497_1_324

omit small cong in
private theorem ec4237_2497_1_397 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_387 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec4237_2497_1_387

omit small cong in
private theorem ec4237_2497_1_402 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec4237_2497_1_387

omit small cong in
private theorem ec4237_2497_1_403 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4237_2497_1_387 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4237_2497_1_387 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec4237_2497_1_387

omit small cong in
private theorem ec4237_2497_1_417 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec4237_2497_1_45 ec4237_2497_1_373 ec4237_2497_1_45 ec4237_2497_1_373 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec4237_2497_1_45 ec4237_2497_1_373

omit small cong in
private theorem ec4237_2497_1_418 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec4237_2497_1_45 ec4237_2497_1_373 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec4237_2497_1_45 ec4237_2497_1_373) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4237_2497_1_45 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec4237_2497_1_45 ec4237_2497_1_373

omit small cong in
private theorem ec4237_2497_1_419 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec4237_2497_1_45 ec4237_2497_1_373 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec4237_2497_1_45 ec4237_2497_1_373) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4237_2497_1_45 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec4237_2497_1_45 ec4237_2497_1_373

omit small cong in
private theorem ec4237_2497_1_424 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_416 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_416 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec4237_2497_1_416

omit small cong in
private theorem ec4237_2497_1_429 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_416 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_416 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec4237_2497_1_416

omit small cong in
private theorem ec4237_2497_1_459 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec4237_2497_1_125 ec4237_2497_1_415 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec4237_2497_1_125 ec4237_2497_1_415 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec4237_2497_1_125 ec4237_2497_1_415

omit small cong in
private theorem ec4237_2497_1_460 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec4237_2497_1_125 ec4237_2497_1_415 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec4237_2497_1_125 ec4237_2497_1_415) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4237_2497_1_125 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec4237_2497_1_125 ec4237_2497_1_415

omit small cong in
private theorem ec4237_2497_1_461 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec4237_2497_1_125 ec4237_2497_1_415 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec4237_2497_1_125 ec4237_2497_1_415) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4237_2497_1_125 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec4237_2497_1_125 ec4237_2497_1_415

omit small cong in
private theorem ec4237_2497_1_465 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec4237_2497_1_125 ec4237_2497_1_415 ec4237_2497_1_125 ec4237_2497_1_415 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec4237_2497_1_125 ec4237_2497_1_415

omit small cong in
private theorem ec4237_2497_1_466 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_464 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_464 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec4237_2497_1_464

omit small cong in
private theorem ec4237_2497_1_467 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4237_2497_1_464 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4237_2497_1_464 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4237_2497_1_464 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec4237_2497_1_464

omit small cong in
private theorem ec4237_2497_1_468 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4237_2497_1_464 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4237_2497_1_464 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec4237_2497_1_464

omit small cong in
private theorem ec4237_2497_1_469 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_464 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_464 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4237_2497_1_464 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec4237_2497_1_464

omit small cong in
private theorem ec4237_2497_1_470 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_464 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_464 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec4237_2497_1_464

omit small cong in
private theorem ec4237_2497_1_472 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec4237_2497_1_64 ec4237_2497_1_440 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec4237_2497_1_64 ec4237_2497_1_440) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4237_2497_1_64 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec4237_2497_1_64 ec4237_2497_1_440

omit small cong in
private theorem ec4237_2497_1_473 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec4237_2497_1_64 ec4237_2497_1_440 ec4237_2497_1_64 ec4237_2497_1_440 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec4237_2497_1_64 ec4237_2497_1_440

omit small cong in
private theorem ec4237_2497_1_474 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec4237_2497_1_65 ec4237_2497_1_439 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec4237_2497_1_65 ec4237_2497_1_439 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec4237_2497_1_65 ec4237_2497_1_439

omit small cong in
private theorem ec4237_2497_1_476 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec4237_2497_1_64 ec4237_2497_1_440 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec4237_2497_1_64 ec4237_2497_1_440 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec4237_2497_1_64 ec4237_2497_1_440

omit small cong in
private theorem ec4237_2497_1_477 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec4237_2497_1_65 ec4237_2497_1_439 ec4237_2497_1_65 ec4237_2497_1_439 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec4237_2497_1_65 ec4237_2497_1_439

omit small cong in
private theorem ec4237_2497_1_478 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec4237_2497_1_65 ec4237_2497_1_439 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec4237_2497_1_65 ec4237_2497_1_439) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4237_2497_1_65 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec4237_2497_1_65 ec4237_2497_1_439

omit small cong in
private theorem ec4237_2497_1_482 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec4237_2497_1_65 ec4237_2497_1_439 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec4237_2497_1_65 ec4237_2497_1_439) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4237_2497_1_65 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec4237_2497_1_65 ec4237_2497_1_439

omit small cong in
private theorem ec4237_2497_1_484 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec4237_2497_1_64 ec4237_2497_1_440 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec4237_2497_1_64 ec4237_2497_1_440) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4237_2497_1_64 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec4237_2497_1_64 ec4237_2497_1_440

omit small cong in
private theorem ec4237_2497_1_485 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_480 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec4237_2497_1_480

omit small cong in
private theorem ec4237_2497_1_486 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_479 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_479 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec4237_2497_1_479

omit small cong in
private theorem ec4237_2497_1_487 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4237_2497_1_480 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4237_2497_1_480 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec4237_2497_1_480

omit small cong in
private theorem ec4237_2497_1_488 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec4237_2497_1_480

omit small cong in
private theorem ec4237_2497_1_489 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_479 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_479 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec4237_2497_1_479

omit small cong in
private theorem ec4237_2497_1_490 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4237_2497_1_49 ec4237_2497_1_453 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec4237_2497_1_49 ec4237_2497_1_453) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4237_2497_1_49 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec4237_2497_1_49 ec4237_2497_1_453

omit small cong in
private theorem ec4237_2497_1_491 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4237_2497_1_49 ec4237_2497_1_453 ec4237_2497_1_49 ec4237_2497_1_453 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec4237_2497_1_49 ec4237_2497_1_453

omit small cong in
private theorem ec4237_2497_1_495 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4237_2497_1_49 ec4237_2497_1_453 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec4237_2497_1_49 ec4237_2497_1_453) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4237_2497_1_49 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec4237_2497_1_49 ec4237_2497_1_453

omit small cong in
private theorem ec4237_2497_1_520 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_464 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4237_2497_1_53) ec4237_2497_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_464 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec4237_2497_1_53)) (Nat.mul n ec4237_2497_1_155) :=
  ec4237_2497_1_466 ec4237_2497_1_53 ec4237_2497_1_155

omit small cong in
private theorem ec4237_2497_1_523 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4237_2497_1_74 ec4237_2497_1_506 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec4237_2497_1_74 ec4237_2497_1_506) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4237_2497_1_74 d) :=
  ec4237_2497_1_114 ec4237_2497_1_506

omit small cong in
private theorem ec4237_2497_1_524 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4237_2497_1_74 ec4237_2497_1_506 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec4237_2497_1_74 ec4237_2497_1_506) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4237_2497_1_74 d) :=
  ec4237_2497_1_104 ec4237_2497_1_506

omit small cong in
private theorem ec4237_2497_1_525 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4237_2497_1_74 ec4237_2497_1_506 ec4237_2497_1_74 ec4237_2497_1_506 :=
  ec4237_2497_1_113 ec4237_2497_1_506

omit small cong in
private theorem ec4237_2497_1_526 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4237_2497_1_74 ec4237_2497_1_506 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4237_2497_1_74 ec4237_2497_1_506 d t :=
  ec4237_2497_1_101 ec4237_2497_1_506

omit small cong in
private theorem ec4237_2497_1_529 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_527 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_527 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec4237_2497_1_527

omit small cong in
private theorem ec4237_2497_1_531 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_527 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4237_2497_1_527 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec4237_2497_1_527

omit small cong in
private theorem ec4237_2497_1_583 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec4237_2497_1_70 ec4237_2497_1_324 ec4237_2497_1_36 ec4237_2497_1_235 :=
  ec4237_2497_1_390 ec4237_2497_1_36 ec4237_2497_1_30 ec4237_2497_1_235 ec4237_2497_1_388

omit small cong in
private theorem ec4237_2497_1_596 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec4237_2497_1_45 ec4237_2497_1_373 ec4237_2497_1_26 ec4237_2497_1_141 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec4237_2497_1_45 ec4237_2497_1_373 ec4237_2497_1_26 ec4237_2497_1_239 ec4237_2497_1_141 ec4237_2497_1_417

omit small cong in
private theorem ec4237_2497_1_607 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec4237_2497_1_125 ec4237_2497_1_415 ec4237_2497_1_76 ec4237_2497_1_317 :=
  ec4237_2497_1_459 ec4237_2497_1_76 ec4237_2497_1_31 ec4237_2497_1_317 ec4237_2497_1_465

omit small cong in
private theorem ec4237_2497_1_609 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec4237_2497_1_64 ec4237_2497_1_440 ec4237_2497_1_38 ec4237_2497_1_370 :=
  ec4237_2497_1_476 ec4237_2497_1_38 ec4237_2497_1_29 ec4237_2497_1_370 ec4237_2497_1_473

omit small cong in
private theorem ec4237_2497_1_610 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec4237_2497_1_65 ec4237_2497_1_439 ec4237_2497_1_46 ec4237_2497_1_362 :=
  ec4237_2497_1_474 ec4237_2497_1_46 ec4237_2497_1_30 ec4237_2497_1_362 ec4237_2497_1_477

omit small cong in
private theorem ec4237_2497_1_615 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec4237_2497_1_70 ec4237_2497_1_324 ec4237_2497_1_20 ec4237_2497_1_161 :=
  ec4237_2497_1_390 ec4237_2497_1_20 ec4237_2497_1_31 ec4237_2497_1_161 ec4237_2497_1_583

omit small cong in
private theorem ec4237_2497_1_616 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4237_2497_1_49 ec4237_2497_1_453 ec4237_2497_1_4 ec4237_2497_1_135 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec4237_2497_1_49 ec4237_2497_1_453 ec4237_2497_1_4 ec4237_2497_1_359 ec4237_2497_1_135 ec4237_2497_1_491

omit small cong in
private theorem ec4237_2497_1_623 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4237_2497_1_74 ec4237_2497_1_506 ec4237_2497_1_39 ec4237_2497_1_234 :=
  ec4237_2497_1_526 ec4237_2497_1_39 ec4237_2497_1_378 ec4237_2497_1_234 ec4237_2497_1_525

omit small cong in
private theorem ec4237_2497_1_629 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec4237_2497_1_125 ec4237_2497_1_415 ec4237_2497_1_35 ec4237_2497_1_236 :=
  ec4237_2497_1_459 ec4237_2497_1_35 ec4237_2497_1_29 ec4237_2497_1_236 ec4237_2497_1_607

omit small cong in
private theorem ec4237_2497_1_633 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec4237_2497_1_65 ec4237_2497_1_439 ec4237_2497_1_22 ec4237_2497_1_151 :=
  ec4237_2497_1_474 ec4237_2497_1_22 ec4237_2497_1_239 ec4237_2497_1_151 ec4237_2497_1_610

omit small cong in
private theorem ec4237_2497_1_634 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec4237_2497_1_64 ec4237_2497_1_440 ec4237_2497_1_13 ec4237_2497_1_130 :=
  ec4237_2497_1_476 ec4237_2497_1_13 ec4237_2497_1_239 ec4237_2497_1_130 ec4237_2497_1_609

omit small cong in
private theorem ec4237_2497_1_642 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4237_2497_1_74 ec4237_2497_1_506 ec4237_2497_1_11 ec4237_2497_1_134 :=
  ec4237_2497_1_526 ec4237_2497_1_11 ec4237_2497_1_33 ec4237_2497_1_134 ec4237_2497_1_623

omit small cong in
private theorem ec4237_2497_1_643 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec4237_2497_1_125 ec4237_2497_1_415 ec4237_2497_1_7 ec4237_2497_1_133 :=
  ec4237_2497_1_459 ec4237_2497_1_7 ec4237_2497_1_33 ec4237_2497_1_133 ec4237_2497_1_629

omit small cong in
private theorem ec4237_2497_1_646 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec4237_2497_1_125 ec4237_2497_1_415) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4237_2497_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4237_2497_1_125 (nat_lit 1)) :=
  ec4237_2497_1_461 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec4237_2497_1_643

omit small cong in
private theorem ec4237_2497_1_656 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4237_2497_1_359 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec4237_2497_1_49 ec4237_2497_1_453 (Nat.add ec4237_2497_1_168 ec4237_2497_1_229) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4237_2497_1_359 (nat_lit 0) (ec4237_2497_1_62 ec4237_2497_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec4237_2497_1_493) (ec4237_2497_1_490 ec4237_2497_1_4 ec4237_2497_1_359 ec4237_2497_1_135 ec4237_2497_1_491) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec4237_2497_1_493 ec4237_2497_1_168 ec4237_2497_1_229 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec4237_2497_1_493 ec4237_2497_1_116 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec4237_2497_1_493 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4237_2497_1_53 (nat_lit 0) ec4237_2497_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec4237_2497_1_493) (ec4237_2497_1_495 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec4237_2497_1_616) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec4237_2497_1_493 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec4237_2497_1_53) ec4237_2497_1_359 ec4237_2497_1_107 ec4237_2497_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec4237_2497_1_493 ec4237_2497_1_53 ec4237_2497_1_63 (nat_lit 10000000000) (ec4237_2497_1_490 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec4237_2497_1_616)) (ec4237_2497_1_495 ec4237_2497_1_4 ec4237_2497_1_359 ec4237_2497_1_135 ec4237_2497_1_491) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec4237_2497_1_359 ec4237_2497_1_53 Bool.false (nat_lit 10000000000) (nat_lit 0) ec4237_2497_1_304)))

set_option maxRecDepth 4000000 in
private lemma fits_central {x : G p.s ℤ} (hx : Tiny p.X x) :
    FitsLabel (fun i => central p.s (y i) * x) := by
  intro ℓ
  refine ⟨((Tiny.central (pow_nonneg p.X_pos_q842.le _) (small ℓ)).mul_q842 hx).mono_q842
    (by 
          exact (let cse_0 := ec4237_2497_1_12 (OAI.NumberTheory.ABC.Effective.Params.s p);
let cse_1 := ec4237_2497_1_12 (OAI.NumberTheory.ABC.Effective.Params.k p);
let cse_2 := (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2.1;
let cse_3 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p);
let cse_4 := ec4237_2497_1_169 (OAI.NumberTheory.ABC.Effective.Params.X p) ec4237_2497_1_42;
let cse_5 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p);
let cse_6 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_0;
let cse_7 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) cse_0;
let cse_8 := ec4237_2497_1_169 cse_0 ec4237_2497_1_50;
let cse_9 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_4;
let cse_10 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_1;
let cse_11 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 cse_4;
let cse_12 := ec4237_2497_1_169 cse_1 ec4237_2497_1_47;
let cse_13 := ec4237_2497_1_41 (nat_lit 2) cse_4;
let cse_14 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) cse_3;
let cse_15 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_4;
let cse_16 := Real.exp cse_8;
let cse_17 := Real.exp cse_12;
let cse_18 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) cse_3;
let cse_19 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 cse_8;
let cse_20 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 cse_12;
let cse_21 := cse_19.2;
let cse_22 := cse_20.1;
let cse_23 := cse_20.2;
let cse_24 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_6 ec4237_2497_1_245;
let cse_25 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_8;
let cse_26 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) cse_6;
let cse_27 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_12;
let cse_28 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) cse_10;
let cse_29 := ec4237_2497_1_37 cse_6 ec4237_2497_1_134;
let cse_30 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_12 ec4237_2497_1_79;
let cse_31 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) cse_6;
let cse_32 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_19 cse_0 ec4237_2497_1_158;
let cse_33 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_16;
let cse_34 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_17;
let cse_35 := ec4237_2497_1_425 cse_29;
let cse_36 := (cse_5 ec4237_2497_1_42 ((by decide +kernel))).2;
let cse_37 := ec4237_2497_1_113 cse_35;
let cse_38 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) cse_27;
let cse_39 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) cse_25;
let cse_40 := ec4237_2497_1_104 cse_35;
let cse_41 := ec4237_2497_1_114 cse_35;
let cse_42 := ec4237_2497_1_112 cse_35;
let cse_43 := ec4237_2497_1_101 cse_35;
let cse_44 := (cse_5 ec4237_2497_1_44 ((by decide +kernel))).2.2.1;
let cse_45 := cse_36.2.1;
let cse_46 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false cse_0 ec4237_2497_1_50 ((by decide +kernel))).2;
let cse_47 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 cse_42;
let cse_48 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664753063325148250229971000) ec4237_2497_1_43 cse_15 ec4237_2497_1_364;
let cse_49 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 cse_42;
let cse_50 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_52 cse_15 ec4237_2497_1_360;
let cse_51 := cse_46.2.1;
let cse_52 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false cse_1 ec4237_2497_1_47 ((by decide +kernel))).2.2.1;
let cse_53 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec4237_2497_1_72 cse_25 ec4237_2497_1_451;
let cse_54 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec4237_2497_1_9 cse_25 ec4237_2497_1_160;
let cse_55 := @ec4237_2497_1_32 (@ec4237_2497_1_21 (@NPow.toPow Real (@Monoid.toNPow Real (@MonoidWithZero.toMonoid Real Real.instMonoidWithZero)))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec4237_2497_1_44;
let cse_56 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17763960) ec4237_2497_1_105 cse_53;
let cse_57 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17763960) ec4237_2497_1_105 cse_53;
let cse_58 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec4237_2497_1_105 cse_53;
let cse_59 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17763960) ec4237_2497_1_105 cse_53;
let cse_60 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) cse_55;
let cse_61 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_55;
let cse_62 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17763960) ec4237_2497_1_105 cse_53;
let cse_63 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 cse_58;
let cse_64 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 cse_58;
let cse_65 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 cse_58;
let cse_66 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 cse_58;
let cse_67 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 cse_58;
let cse_68 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false cse_12).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 cse_1 ec4237_2497_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1;
let cse_69 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_61 ec4237_2497_1_245;
let cse_70 := ec4237_2497_1_67 cse_0 cse_55;
let cse_71 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033399222324433200) ec4237_2497_1_48 cse_61 ec4237_2497_1_376;
let cse_72 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec4237_2497_1_40 cse_6 cse_54;
let cse_73 := ec4237_2497_1_67 cse_70 (OAI.NumberTheory.ABC.Effective.Params.X p);
let cse_74 := OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false cse_17 (OAI.NumberTheory.ABC.Effective.Params.X p) cse_2 cse_22;
let cse_75 := OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false cse_16 cse_1 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1 cse_19.1;
let cse_76 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_77 cse_33 cse_50;
let cse_77 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664753063325148250229971000) ec4237_2497_1_78 cse_33 cse_48;
let cse_78 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec4237_2497_1_71 cse_72;
let cse_79 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec4237_2497_1_71 cse_72;
let cse_80 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec4237_2497_1_71 cse_72;
let cse_81 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec4237_2497_1_71 cse_72;
let cse_82 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec4237_2497_1_71 cse_72;
let cse_83 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 cse_80;
let cse_84 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 cse_80;
let cse_85 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 cse_80;
let cse_86 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_51 cse_70 cse_32;
let cse_87 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033399222324433200) ec4237_2497_1_75 cse_15 cse_71;
let cse_88 := cse_43 ec4237_2497_1_39 ec4237_2497_1_378 cse_29 cse_37;
let cse_89 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664753063325148250229971000) ec4237_2497_1_119 cse_8 cse_77;
let cse_90 := cse_36.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_17 (OAI.NumberTheory.ABC.Effective.Params.X p) cse_22 cse_2);
let cse_91 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_68 (OAI.NumberTheory.ABC.Effective.Params.X p) cse_86;
let cse_92 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_118 cse_25 cse_76;
let cse_93 := cse_62 ec4237_2497_1_72 cse_25 ec4237_2497_1_451 cse_59;
let cse_94 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033399222324433200) ec4237_2497_1_123 cse_33 cse_87;
let cse_95 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_140 cse_8 cse_92;
let cse_96 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664753063325148250229971000) ec4237_2497_1_145 cse_34 cse_89;
let cse_97 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_117 cse_27 cse_91;
let cse_98 := cse_43 ec4237_2497_1_11 cse_6 ec4237_2497_1_134 cse_88;
let cse_99 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033399222324433200) ec4237_2497_1_164 cse_8 cse_94;
let cse_100 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_197 cse_6 cse_95;
let cse_101 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_138 cse_10 cse_97;
let cse_102 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664753063325148250229971000) ec4237_2497_1_173 cse_27 cse_96;
let cse_103 := cse_62 ec4237_2497_1_34 ec4237_2497_1_239 ec4237_2497_1_253 cse_93;
let cse_104 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033399222324433200) ec4237_2497_1_194 cse_34 cse_99;
let cse_105 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_200 cse_34 cse_100;
let cse_106 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664753063325148250229971000) ec4237_2497_1_210 cse_12 cse_102;
let cse_107 := cse_78 ec4237_2497_1_40 cse_6 cse_54 cse_81;
let cse_108 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_176 cse_55 cse_101;
let cse_109 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664753063325148250229971000) ec4237_2497_1_222 cse_10 cse_106;
let cse_110 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033399222324433200) ec4237_2497_1_211 cse_27 cse_104;
let cse_111 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_215 cse_27 cse_105;
let cse_112 := cse_62 ec4237_2497_1_23 ec4237_2497_1_87 ec4237_2497_1_150 cse_103;
let cse_113 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664753063325148250229971000) ec4237_2497_1_228 cse_3 cse_109;
let cse_114 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033399222324433200) ec4237_2497_1_224 cse_12 cse_110;
let cse_115 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 21760664753063325148250229971000) ec4237_2497_1_241 cse_113;
let cse_116 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 21760664753063325148250229971000) ec4237_2497_1_241 cse_113;
let cse_117 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 21760664753063325148250229971000) ec4237_2497_1_241 cse_113;
let cse_118 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_231 cse_12 cse_111;
let cse_119 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 21760664753063325148250229971000) ec4237_2497_1_241 cse_113;
let cse_120 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664753063325148250229971000) ec4237_2497_1_241 cse_113;
let cse_121 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 cse_120;
let cse_122 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 cse_120;
let cse_123 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 cse_120;
let cse_124 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 cse_120;
let cse_125 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 cse_120;
let cse_126 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 cse_120;
let cse_127 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 cse_120;
let cse_128 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 cse_120;
let cse_129 := cse_126 ec4237_2497_1_53 ec4237_2497_1_244;
let cse_130 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_198 cse_61 cse_108;
let cse_131 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033399222324433200) ec4237_2497_1_230 cse_10 cse_114;
let cse_132 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_238 cse_10 cse_118;
let cse_133 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_216 cse_4 cse_130;
let cse_134 := cse_56 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) cse_112;
let cse_135 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033399222324433200) ec4237_2497_1_240 cse_3 cse_131;
let cse_136 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_252 cse_3 cse_132;
let cse_137 := cse_78 ec4237_2497_1_9 cse_25 ec4237_2497_1_160 cse_107;
let cse_138 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 9671406556917033399222324433200) ec4237_2497_1_251 cse_135;
let cse_139 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 9671406556917033399222324433200) ec4237_2497_1_251 cse_135;
let cse_140 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 9671406556917033399222324433200) ec4237_2497_1_251 cse_135;
let cse_141 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 9671406556917033399222324433200) ec4237_2497_1_251 cse_135;
let cse_142 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671406556917033399222324433200) ec4237_2497_1_251 cse_135;
let cse_143 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 cse_142;
let cse_144 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_262 cse_136;
let cse_145 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_262 cse_136;
let cse_146 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_262 cse_136;
let cse_147 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 cse_142;
let cse_148 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_262 cse_136;
let cse_149 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 cse_142;
let cse_150 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 cse_142;
let cse_151 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 cse_142;
let cse_152 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 cse_142;
let cse_153 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 cse_142;
let cse_154 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_262 cse_136;
let cse_155 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 cse_142;
let cse_156 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 cse_146;
let cse_157 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 cse_146;
let cse_158 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 cse_146;
let cse_159 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 cse_146;
let cse_160 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 cse_146;
let cse_161 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 cse_146;
let cse_162 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 cse_146;
let cse_163 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 cse_146;
let cse_164 := cse_147 ec4237_2497_1_53 ec4237_2497_1_269;
let cse_165 := cse_163 ec4237_2497_1_53 ec4237_2497_1_283;
let cse_166 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_227 cse_73 cse_133;
let cse_167 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_237 cse_33 cse_166;
let cse_168 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_247 cse_8 cse_167;
let cse_169 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_259 cse_34 cse_168;
let cse_170 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_291 cse_12 cse_169;
let cse_171 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_305 cse_3 cse_170;
let cse_172 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_322 cse_171;
let cse_173 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_322 cse_171;
let cse_174 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_322 cse_171;
let cse_175 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_322 cse_171;
let cse_176 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_322 cse_171;
let cse_177 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 cse_172;
let cse_178 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 cse_172;
let cse_179 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 cse_172;
let cse_180 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 cse_172;
let cse_181 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 cse_172;
let cse_182 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 cse_172;
let cse_183 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 cse_172;
let cse_184 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 cse_172;
let cse_185 := cse_119 ec4237_2497_1_228 cse_3 cse_109 cse_116;
let cse_186 := cse_115 ec4237_2497_1_228 cse_3 cse_109 cse_116;
let cse_187 := cse_140 ec4237_2497_1_240 cse_3 cse_131 cse_139;
let cse_188 := cse_138 ec4237_2497_1_240 cse_3 cse_131 cse_139;
let cse_189 := cse_144 ec4237_2497_1_252 cse_3 cse_132 cse_154;
let cse_190 := cse_115 ec4237_2497_1_222 cse_10 cse_106 cse_186;
let cse_191 := cse_140 ec4237_2497_1_230 cse_10 cse_114 cse_187;
let cse_192 := cse_144 ec4237_2497_1_238 cse_10 cse_118 cse_189;
let cse_193 := cse_175 ec4237_2497_1_305 cse_3 cse_170 cse_176;
let cse_194 := cse_115 ec4237_2497_1_210 cse_12 cse_102 cse_190;
let cse_195 := cse_140 ec4237_2497_1_224 cse_12 cse_110 cse_191;
let cse_196 := cse_115 ec4237_2497_1_173 cse_27 cse_96 cse_194;
let cse_197 := cse_144 ec4237_2497_1_231 cse_12 cse_111 cse_192;
let cse_198 := cse_115 ec4237_2497_1_145 cse_34 cse_89 cse_196;
let cse_199 := cse_140 ec4237_2497_1_211 cse_27 cse_104 cse_195;
let cse_200 := cse_175 ec4237_2497_1_291 cse_12 cse_169 cse_193;
let cse_201 := cse_144 ec4237_2497_1_215 cse_27 cse_105 cse_197;
let cse_202 := cse_115 ec4237_2497_1_119 cse_8 cse_77 cse_198;
let cse_203 := cse_140 ec4237_2497_1_194 cse_34 cse_99 cse_199;
let cse_204 := cse_115 ec4237_2497_1_78 cse_33 cse_48 cse_202;
let cse_205 := cse_144 ec4237_2497_1_200 cse_34 cse_100 cse_201;
let cse_206 := cse_115 ec4237_2497_1_43 cse_15 ec4237_2497_1_364 cse_204;
let cse_207 := cse_140 ec4237_2497_1_164 cse_8 cse_94 cse_203;
let cse_208 := cse_175 ec4237_2497_1_259 cse_34 cse_168 cse_200;
let cse_209 := cse_144 ec4237_2497_1_197 cse_6 cse_95 cse_205;
let cse_210 := cse_115 ec4237_2497_1_14 ec4237_2497_1_239 ec4237_2497_1_165 cse_206;
let cse_211 := cse_119 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21760664753063325148250229971000)) cse_210;
let cse_212 := cse_140 ec4237_2497_1_123 cse_33 cse_87 cse_207;
let cse_213 := cse_145 ec4237_2497_1_140 cse_8 cse_92 cse_209;
let cse_214 := cse_144 ec4237_2497_1_140 cse_8 cse_92 cse_209;
let cse_215 := cse_140 ec4237_2497_1_75 cse_15 cse_71 cse_212;
let cse_216 := cse_144 ec4237_2497_1_118 cse_25 cse_76 cse_214;
let cse_217 := cse_175 ec4237_2497_1_247 cse_8 cse_167 cse_208;
let cse_218 := cse_140 ec4237_2497_1_48 cse_61 ec4237_2497_1_376 cse_215;
let cse_219 := cse_144 ec4237_2497_1_77 cse_33 cse_50 cse_216;
let cse_220 := cse_140 ec4237_2497_1_18 ec4237_2497_1_239 ec4237_2497_1_143 cse_218;
let cse_221 := cse_144 ec4237_2497_1_52 cse_15 ec4237_2497_1_360 cse_219;
let cse_222 := cse_138 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9671406556917033399222324433200)) cse_220;
let cse_223 := cse_175 ec4237_2497_1_237 cse_33 cse_166 cse_217;
let cse_224 := cse_144 ec4237_2497_1_0 ec4237_2497_1_239 ec4237_2497_1_147 cse_221;
let cse_225 := cse_145 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9507379501711720438984537514323476480)) cse_224;
let cse_226 := cse_165 (nat_lit 1048576) cse_225;
let cse_227 := cse_175 ec4237_2497_1_227 cse_73 cse_133 cse_223;
let cse_228 := cse_175 ec4237_2497_1_216 cse_4 cse_130 cse_227;
let cse_229 := cse_174 ec4237_2497_1_216 cse_4 cse_130 cse_227;
let cse_230 := cse_175 ec4237_2497_1_198 cse_61 cse_108 cse_228;
let cse_231 := cse_174 ec4237_2497_1_176 cse_55 cse_101 cse_230;
let cse_232 := cse_175 ec4237_2497_1_176 cse_55 cse_101 cse_230;
let cse_233 := cse_175 ec4237_2497_1_138 cse_10 cse_97 cse_232;
let cse_234 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 cse_8 ec4237_2497_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_8 ec4237_2497_1_88) cse_25 ec4237_2497_1_331 (ec4237_2497_1_41 (nat_lit 64) cse_8 ec4237_2497_1_53 (cse_46.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4237_2497_1_359 cse_0 ec4237_2497_1_656 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec4237_2497_1_105 cse_53 (Nat.add ec4237_2497_1_458 ec4237_2497_1_454) ec4237_2497_1_331 cse_25 (Nat.add ec4237_2497_1_191 ec4237_2497_1_218) (ec4237_2497_1_128 ec4237_2497_1_72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 cse_58 ec4237_2497_1_87 ec4237_2497_1_249 ec4237_2497_1_191 ec4237_2497_1_218 (cse_56 ec4237_2497_1_23 ec4237_2497_1_87 ec4237_2497_1_150 cse_103) (cse_66 ec4237_2497_1_239 ec4237_2497_1_206 (nat_lit 64) (cse_56 ec4237_2497_1_34 ec4237_2497_1_239 ec4237_2497_1_253 cse_93))) (cse_57 ec4237_2497_1_72 cse_25 ec4237_2497_1_451 cse_59) (nat_lit 639) ((by decide +kernel)) (cse_67 ec4237_2497_1_458 ec4237_2497_1_454 Bool.true Bool.true (cse_67 ec4237_2497_1_225 ec4237_2497_1_344 Bool.false Bool.true (cse_65 ec4237_2497_1_205 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 cse_58 ec4237_2497_1_87 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4237_2497_1_185 (nat_lit 0) (cse_57 ec4237_2497_1_23 ec4237_2497_1_87 ec4237_2497_1_150 cse_103) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 cse_58) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec4237_2497_1_87 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)))) (cse_65 ec4237_2497_1_327 Bool.true (nat_lit 4095) (cse_64 ec4237_2497_1_248 ec4237_2497_1_81 ec4237_2497_1_217 ec4237_2497_1_183 (cse_63 ec4237_2497_1_239 ec4237_2497_1_201 (nat_lit 10) (cse_57 ec4237_2497_1_34 ec4237_2497_1_239 ec4237_2497_1_253 cse_93)) (cse_66 ec4237_2497_1_53 ec4237_2497_1_167 (nat_lit 7) cse_134) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec4237_2497_1_45 ec4237_2497_1_373 (Nat.add ec4237_2497_1_156 ec4237_2497_1_102) ec4237_2497_1_248 ec4237_2497_1_81 (Nat.mul (nat_lit 10) ec4237_2497_1_120) (Nat.mul (nat_lit 7) ec4237_2497_1_69) (ec4237_2497_1_424 ec4237_2497_1_239 ec4237_2497_1_120 (nat_lit 10) (ec4237_2497_1_418 ec4237_2497_1_26 ec4237_2497_1_239 ec4237_2497_1_141 ec4237_2497_1_417)) (ec4237_2497_1_429 ec4237_2497_1_53 ec4237_2497_1_69 (nat_lit 7) (ec4237_2497_1_419 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec4237_2497_1_596)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec4237_2497_1_416 ec4237_2497_1_250 ec4237_2497_1_83 ec4237_2497_1_156 ec4237_2497_1_102 (ec4237_2497_1_429 ec4237_2497_1_239 ec4237_2497_1_115 (nat_lit 100) (ec4237_2497_1_419 ec4237_2497_1_26 ec4237_2497_1_239 ec4237_2497_1_141 ec4237_2497_1_417)) (ec4237_2497_1_424 ec4237_2497_1_53 ec4237_2497_1_73 (nat_lit 70) (ec4237_2497_1_418 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec4237_2497_1_596)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2))))) (cse_67 ec4237_2497_1_358 ec4237_2497_1_213 Bool.true Bool.true (cse_65 ec4237_2497_1_342 Bool.true (nat_lit 9) (cse_64 ec4237_2497_1_94 cse_39 ec4237_2497_1_196 ec4237_2497_1_226 (cse_63 ec4237_2497_1_53 ec4237_2497_1_136 (nat_lit 439875) (cse_57 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) cse_112)) (cse_66 cse_25 ec4237_2497_1_214 (nat_lit 64) (cse_56 ec4237_2497_1_72 cse_25 ec4237_2497_1_451 cse_59)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec4237_2497_1_71 cse_72 (Nat.add ec4237_2497_1_314 ec4237_2497_1_313) ec4237_2497_1_94 cse_39 (Nat.mul (nat_lit 439875) ec4237_2497_1_106) (Nat.mul (nat_lit 64) ec4237_2497_1_132) (cse_84 ec4237_2497_1_53 ec4237_2497_1_106 (nat_lit 439875) (cse_79 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) cse_137)) (cse_83 cse_25 ec4237_2497_1_132 (nat_lit 64) (cse_82 ec4237_2497_1_9 cse_25 ec4237_2497_1_160 cse_107)) (nat_lit 3) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 cse_80 ec4237_2497_1_314 ec4237_2497_1_313 Bool.true Bool.false (cse_85 ec4237_2497_1_278 Bool.true (nat_lit 299) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 cse_80 ec4237_2497_1_90 cse_31 ec4237_2497_1_148 ec4237_2497_1_204 (cse_83 ec4237_2497_1_53 ec4237_2497_1_109 (nat_lit 5865) (cse_82 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) cse_137)) (cse_84 cse_6 ec4237_2497_1_184 (nat_lit 256) (cse_79 ec4237_2497_1_40 cse_6 cse_54 cse_81)) (ec4237_2497_1_121 cse_35 (Nat.add ec4237_2497_1_284 ec4237_2497_1_292) ec4237_2497_1_90 cse_31 ec4237_2497_1_149 (Nat.mul (nat_lit 256) ec4237_2497_1_142) (cse_47 ec4237_2497_1_53 ec4237_2497_1_99 (nat_lit 5865) (cse_40 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) cse_98)) (cse_49 cse_6 ec4237_2497_1_142 (nat_lit 256) (cse_41 ec4237_2497_1_11 cse_6 ec4237_2497_1_134 cse_88)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 cse_42 ec4237_2497_1_284 ec4237_2497_1_292 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 cse_42 ec4237_2497_1_90 ec4237_2497_1_392 ec4237_2497_1_139 ec4237_2497_1_212 (cse_49 ec4237_2497_1_53 ec4237_2497_1_100 (nat_lit 5865) (cse_41 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) cse_98)) (cse_47 ec4237_2497_1_378 ec4237_2497_1_180 (nat_lit 256) (cse_40 ec4237_2497_1_39 ec4237_2497_1_378 cse_29 cse_37)) (ec4237_2497_1_121 ec4237_2497_1_506 (Nat.add ec4237_2497_1_263 ec4237_2497_1_294) ec4237_2497_1_90 ec4237_2497_1_392 ec4237_2497_1_149 (Nat.mul (nat_lit 256) ec4237_2497_1_174) (ec4237_2497_1_531 ec4237_2497_1_53 ec4237_2497_1_99 (nat_lit 5865) (ec4237_2497_1_524 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec4237_2497_1_642)) (ec4237_2497_1_529 ec4237_2497_1_378 ec4237_2497_1_174 (nat_lit 256) (ec4237_2497_1_523 ec4237_2497_1_39 ec4237_2497_1_378 ec4237_2497_1_234 ec4237_2497_1_525)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec4237_2497_1_527 ec4237_2497_1_263 ec4237_2497_1_294 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec4237_2497_1_527 ec4237_2497_1_90 ec4237_2497_1_54 ec4237_2497_1_139 ec4237_2497_1_193 (ec4237_2497_1_529 ec4237_2497_1_53 ec4237_2497_1_100 (nat_lit 5865) (ec4237_2497_1_523 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec4237_2497_1_642)) (ec4237_2497_1_531 ec4237_2497_1_33 ec4237_2497_1_163 (nat_lit 256) (ec4237_2497_1_524 ec4237_2497_1_11 ec4237_2497_1_33 ec4237_2497_1_134 ec4237_2497_1_623)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec4237_2497_1_125 ec4237_2497_1_415 (Nat.add ec4237_2497_1_343 ec4237_2497_1_561) ec4237_2497_1_90 ec4237_2497_1_54 (Nat.mul (nat_lit 5865) ec4237_2497_1_159) (Nat.mul (nat_lit 256) ec4237_2497_1_175) (ec4237_2497_1_470 ec4237_2497_1_53 ec4237_2497_1_159 (nat_lit 5865) (ec4237_2497_1_460 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec4237_2497_1_643)) (ec4237_2497_1_466 ec4237_2497_1_33 ec4237_2497_1_175 (nat_lit 256) (ec4237_2497_1_461 ec4237_2497_1_7 ec4237_2497_1_33 ec4237_2497_1_133 ec4237_2497_1_629)) (nat_lit 499) ((by decide +kernel)) (ec4237_2497_1_467 ec4237_2497_1_343 ec4237_2497_1_561 Bool.true Bool.true (ec4237_2497_1_468 ec4237_2497_1_321 Bool.true (nat_lit 12799) (ec4237_2497_1_469 ec4237_2497_1_84 ec4237_2497_1_59 ec4237_2497_1_172 ec4237_2497_1_223 (ec4237_2497_1_520 (nat_lit 69) ec4237_2497_1_646) (ec4237_2497_1_470 ec4237_2497_1_29 ec4237_2497_1_209 (nat_lit 100) (ec4237_2497_1_460 ec4237_2497_1_35 ec4237_2497_1_29 ec4237_2497_1_236 ec4237_2497_1_607)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec4237_2497_1_64 ec4237_2497_1_440 (Nat.add ec4237_2497_1_261 ec4237_2497_1_293) ec4237_2497_1_84 ec4237_2497_1_59 (Nat.mul (nat_lit 69) ec4237_2497_1_108) (Nat.mul (nat_lit 100) ec4237_2497_1_171) (ec4237_2497_1_486 ec4237_2497_1_53 ec4237_2497_1_108 (nat_lit 69) (ec4237_2497_1_472 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec4237_2497_1_634)) (ec4237_2497_1_489 ec4237_2497_1_29 ec4237_2497_1_171 (nat_lit 100) (ec4237_2497_1_484 ec4237_2497_1_38 ec4237_2497_1_29 ec4237_2497_1_370 ec4237_2497_1_473)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec4237_2497_1_479 ec4237_2497_1_261 ec4237_2497_1_293 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec4237_2497_1_479 ec4237_2497_1_84 ec4237_2497_1_250 ec4237_2497_1_152 ec4237_2497_1_182 (ec4237_2497_1_489 ec4237_2497_1_53 ec4237_2497_1_122 (nat_lit 69) (ec4237_2497_1_484 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec4237_2497_1_634)) (ec4237_2497_1_486 ec4237_2497_1_239 ec4237_2497_1_146 (nat_lit 100) (ec4237_2497_1_472 ec4237_2497_1_13 ec4237_2497_1_239 ec4237_2497_1_130 ec4237_2497_1_609)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec4237_2497_1_479 ec4237_2497_1_267 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec4237_2497_1_479 ec4237_2497_1_239 ec4237_2497_1_29 ec4237_2497_1_154 ec4237_2497_1_187 (ec4237_2497_1_484 ec4237_2497_1_13 ec4237_2497_1_239 ec4237_2497_1_130 ec4237_2497_1_609) (ec4237_2497_1_472 ec4237_2497_1_38 ec4237_2497_1_29 ec4237_2497_1_370 ec4237_2497_1_473) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec4237_2497_1_467 ec4237_2497_1_357 ec4237_2497_1_452 Bool.true Bool.false (ec4237_2497_1_468 ec4237_2497_1_340 Bool.true (nat_lit 99) (ec4237_2497_1_469 ec4237_2497_1_89 ec4237_2497_1_55 ec4237_2497_1_195 ec4237_2497_1_232 (ec4237_2497_1_520 (nat_lit 20493) ec4237_2497_1_646) (ec4237_2497_1_470 ec4237_2497_1_31 ec4237_2497_1_220 (nat_lit 1280) (ec4237_2497_1_460 ec4237_2497_1_76 ec4237_2497_1_31 ec4237_2497_1_317 ec4237_2497_1_465)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec4237_2497_1_70 ec4237_2497_1_324 (Nat.add ec4237_2497_1_312 ec4237_2497_1_315) ec4237_2497_1_89 ec4237_2497_1_55 (Nat.mul (nat_lit 20493) ec4237_2497_1_110) (Nat.mul (nat_lit 1280) ec4237_2497_1_166) (ec4237_2497_1_397 ec4237_2497_1_53 ec4237_2497_1_110 (nat_lit 20493) (ec4237_2497_1_389 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec4237_2497_1_615)) (ec4237_2497_1_402 ec4237_2497_1_31 ec4237_2497_1_166 (nat_lit 1280) (ec4237_2497_1_391 ec4237_2497_1_20 ec4237_2497_1_31 ec4237_2497_1_161 ec4237_2497_1_583)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec4237_2497_1_387 ec4237_2497_1_312 ec4237_2497_1_315 Bool.true Bool.false (ec4237_2497_1_403 ec4237_2497_1_274 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec4237_2497_1_387 ec4237_2497_1_89 ec4237_2497_1_60 ec4237_2497_1_137 ec4237_2497_1_203 (ec4237_2497_1_402 ec4237_2497_1_53 ec4237_2497_1_98 (nat_lit 20493) (ec4237_2497_1_391 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec4237_2497_1_615)) (ec4237_2497_1_397 ec4237_2497_1_30 ec4237_2497_1_192 (nat_lit 12800) (ec4237_2497_1_389 ec4237_2497_1_36 ec4237_2497_1_30 ec4237_2497_1_235 ec4237_2497_1_388)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec4237_2497_1_65 ec4237_2497_1_439 (Nat.add ec4237_2497_1_296 ec4237_2497_1_332) ec4237_2497_1_89 ec4237_2497_1_60 (Nat.mul (nat_lit 20493) ec4237_2497_1_103) (Nat.mul (nat_lit 12800) ec4237_2497_1_186) (ec4237_2497_1_485 ec4237_2497_1_53 ec4237_2497_1_103 (nat_lit 20493) (ec4237_2497_1_478 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec4237_2497_1_633)) (ec4237_2497_1_488 ec4237_2497_1_30 ec4237_2497_1_186 (nat_lit 12800) (ec4237_2497_1_482 ec4237_2497_1_46 ec4237_2497_1_30 ec4237_2497_1_362 ec4237_2497_1_477)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec4237_2497_1_480 ec4237_2497_1_296 ec4237_2497_1_332 Bool.true Bool.false (ec4237_2497_1_487 ec4237_2497_1_264 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec4237_2497_1_480 ec4237_2497_1_84 ec4237_2497_1_250 ec4237_2497_1_157 ec4237_2497_1_178 (ec4237_2497_1_488 ec4237_2497_1_53 ec4237_2497_1_124 (nat_lit 69) (ec4237_2497_1_482 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec4237_2497_1_633)) (ec4237_2497_1_485 ec4237_2497_1_239 ec4237_2497_1_153 (nat_lit 100) (ec4237_2497_1_478 ec4237_2497_1_22 ec4237_2497_1_239 ec4237_2497_1_151 ec4237_2497_1_610)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec4237_2497_1_487 ec4237_2497_1_300 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec4237_2497_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec4237_2497_1_239) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4237_2497_1_30) ec4237_2497_1_189 ec4237_2497_1_199 (ec4237_2497_1_488 ec4237_2497_1_239 ec4237_2497_1_162 (nat_lit 594) (ec4237_2497_1_482 ec4237_2497_1_22 ec4237_2497_1_239 ec4237_2497_1_151 ec4237_2497_1_610)) (ec4237_2497_1_485 ec4237_2497_1_30 ec4237_2497_1_190 (nat_lit 256) (ec4237_2497_1_478 ec4237_2497_1_46 ec4237_2497_1_30 ec4237_2497_1_362 ec4237_2497_1_477)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)))))) (ec4237_2497_1_403 ec4237_2497_1_279 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec4237_2497_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec4237_2497_1_30) ec4237_2497_1_31 ec4237_2497_1_208 ec4237_2497_1_131 (ec4237_2497_1_402 ec4237_2497_1_30 ec4237_2497_1_177 (nat_lit 10) (ec4237_2497_1_391 ec4237_2497_1_36 ec4237_2497_1_30 ec4237_2497_1_235 ec4237_2497_1_388)) (ec4237_2497_1_389 ec4237_2497_1_20 ec4237_2497_1_31 ec4237_2497_1_161 ec4237_2497_1_583) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))))))))) (ec4237_2497_1_468 ec4237_2497_1_447 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec4237_2497_1_464 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4237_2497_1_57 ec4237_2497_1_31) ec4237_2497_1_33 ec4237_2497_1_346 ec4237_2497_1_181 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec4237_2497_1_464 ec4237_2497_1_57 ec4237_2497_1_31 ec4237_2497_1_221 ec4237_2497_1_219 (ec4237_2497_1_466 ec4237_2497_1_29 ec4237_2497_1_202 (nat_lit 10) (ec4237_2497_1_461 ec4237_2497_1_35 ec4237_2497_1_29 ec4237_2497_1_236 ec4237_2497_1_607)) (ec4237_2497_1_461 ec4237_2497_1_76 ec4237_2497_1_31 ec4237_2497_1_317 ec4237_2497_1_465)) (ec4237_2497_1_460 ec4237_2497_1_7 ec4237_2497_1_33 ec4237_2497_1_133 ec4237_2497_1_629) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec4237_2497_1_527 ec4237_2497_1_260 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec4237_2497_1_527 ec4237_2497_1_33 ec4237_2497_1_378 ec4237_2497_1_142 ec4237_2497_1_180 (ec4237_2497_1_523 ec4237_2497_1_11 ec4237_2497_1_33 ec4237_2497_1_134 ec4237_2497_1_623) (ec4237_2497_1_524 ec4237_2497_1_39 ec4237_2497_1_378 ec4237_2497_1_234 ec4237_2497_1_525) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec4237_2497_1_359 Bool.false (nat_lit 10000000000) (nat_lit 1) ec4237_2497_1_304)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 cse_42 ec4237_2497_1_271 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 cse_42 ec4237_2497_1_378 cse_6 ec4237_2497_1_174 ec4237_2497_1_163 (cse_41 ec4237_2497_1_39 ec4237_2497_1_378 cse_29 cse_37) (cse_40 ec4237_2497_1_11 cse_6 ec4237_2497_1_134 cse_88) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec4237_2497_1_359 cse_0 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec4237_2497_1_656))))))) (cse_85 ec4237_2497_1_275 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 cse_80 cse_26 cse_25 ec4237_2497_1_207 ec4237_2497_1_144 (cse_83 cse_6 ec4237_2497_1_188 (nat_lit 300) (cse_82 ec4237_2497_1_40 cse_6 cse_54 cse_81)) (cse_79 ec4237_2497_1_9 cse_25 ec4237_2497_1_160 cse_107) cse_51)))))) (cse_65 ec4237_2497_1_179 Bool.true (nat_lit 4370077) (cse_64 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4237_2497_1_53 (nat_lit 0) ec4237_2497_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 cse_58) cse_134 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))))));
let cse_235 := cse_175 ec4237_2497_1_117 cse_27 cse_91 cse_233;
let cse_236 := cse_175 ec4237_2497_1_68 (OAI.NumberTheory.ABC.Effective.Params.X p) cse_86 cse_235;
let cse_237 := cse_175 ec4237_2497_1_51 cse_70 cse_32 cse_236;
let cse_238 := cse_175 ec4237_2497_1_19 cse_0 ec4237_2497_1_158 cse_237;
let cse_239 := cse_174 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 76059036013693764102172110471823472)) cse_238;
let cse_240 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 cse_172 ec4237_2497_1_53 ec4237_2497_1_333 (nat_lit 1048576) cse_239;
@Classical.byContradiction (@LE.le Real Real.instLE cse_73 cse_4) fun (h : Not (@LE.le Real Real.instLE cse_73 cse_4)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 21760664753063325148250229971000) ec4237_2497_1_241 cse_113 (Nat.add ec4237_2497_1_644 ec4237_2497_1_650) (cse_124 ec4237_2497_1_644 ec4237_2497_1_650 Bool.true Bool.true (cse_124 ec4237_2497_1_598 ec4237_2497_1_621 Bool.true Bool.true (cse_124 ec4237_2497_1_574 ec4237_2497_1_295 Bool.false Bool.true (cse_127 ec4237_2497_1_571 Bool.false (nat_lit 49) (cse_121 cse_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_3 ec4237_2497_1_245) ec4237_2497_1_276 ec4237_2497_1_510 (cse_117 ec4237_2497_1_43 cse_15 ec4237_2497_1_364 cse_204) (cse_123 cse_3 ec4237_2497_1_245 ec4237_2497_1_398 ec4237_2497_1_289 cse_185 (cse_126 ec4237_2497_1_239 ec4237_2497_1_270 (nat_lit 2) (cse_119 ec4237_2497_1_14 ec4237_2497_1_239 ec4237_2497_1_165 cse_206))) (cse_13 (OAI.NumberTheory.ABC.Effective.Params.X p) cse_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 76059036013693764102172110471823472) ec4237_2497_1_322 cse_171 (Nat.add ec4237_2497_1_654 ec4237_2497_1_655) cse_4 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.ABC.Effective.Params.X p)) ec4237_2497_1_443 (Nat.mul (nat_lit 4) ec4237_2497_1_383) cse_229 (cse_179 (OAI.NumberTheory.ABC.Effective.Params.X p) ec4237_2497_1_383 (nat_lit 4) (cse_173 ec4237_2497_1_68 (OAI.NumberTheory.ABC.Effective.Params.X p) cse_86 cse_235))
    (nat_lit 0) ((by decide +kernel)) Bool.true (cse_180 ec4237_2497_1_654 ec4237_2497_1_655 Bool.true Bool.true (cse_180 ec4237_2497_1_636 ec4237_2497_1_649 Bool.true Bool.false (cse_180 ec4237_2497_1_377 ec4237_2497_1_626 Bool.true Bool.true (cse_178 ec4237_2497_1_347 Bool.true (nat_lit 19014759003423441022448898809004031) (cse_181 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4237_2497_1_53 (nat_lit 0) ec4237_2497_1_333 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 cse_172) cse_239 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (cse_180 ec4237_2497_1_579 ec4237_2497_1_586 Bool.true Bool.false (cse_178 ec4237_2497_1_578 Bool.true (nat_lit 3) (cse_181 cse_4 cse_73 ec4237_2497_1_446 ec4237_2497_1_450 (cse_173 ec4237_2497_1_216 cse_4 cse_130 cse_227) (cse_174 ec4237_2497_1_227 cse_73 cse_133 cse_223) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 cse_73 cse_4 h))) (cse_178 ec4237_2497_1_582 Bool.false (nat_lit 1030792151039999) (cse_184 cse_8 cse_33 ec4237_2497_1_462 ec4237_2497_1_456 (cse_173 ec4237_2497_1_247 cse_8 cse_167 cse_208) (cse_174 ec4237_2497_1_237 cse_33 cse_166 cse_217) cse_21)))) (cse_180 ec4237_2497_1_635 ec4237_2497_1_624 Bool.false Bool.false (cse_180 ec4237_2497_1_592 ec4237_2497_1_601 Bool.false Bool.false (cse_178 ec4237_2497_1_589 Bool.false (nat_lit 1572863) (cse_184 cse_12 cse_34 ec4237_2497_1_492 ec4237_2497_1_471 (cse_173 ec4237_2497_1_291 cse_12 cse_169 cse_193) (cse_174 ec4237_2497_1_259 cse_34 cse_168 cse_200) cse_23))
    (cse_178 ec4237_2497_1_599 Bool.false (nat_lit 3) (cse_182 cse_73 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_70 (OAI.NumberTheory.ABC.Effective.Params.X p)) ec4237_2497_1_448 ec4237_2497_1_537 (cse_173 ec4237_2497_1_227 cse_73 cse_133 cse_223) (cse_177 cse_70 (OAI.NumberTheory.ABC.Effective.Params.X p) ec4237_2497_1_369 ec4237_2497_1_386 (cse_174 ec4237_2497_1_51 cse_70 cse_32 cse_236) (cse_174 ec4237_2497_1_68 (OAI.NumberTheory.ABC.Effective.Params.X p) cse_86 cse_235)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 cse_70 (OAI.NumberTheory.ABC.Effective.Params.X p))))) (cse_180 ec4237_2497_1_562 ec4237_2497_1_595 Bool.false Bool.false (cse_178 ec4237_2497_1_556 Bool.false (nat_lit 103079215103) (cse_184 cse_28 cse_27 ec4237_2497_1_431 ec4237_2497_1_405 (cse_179 cse_10 ec4237_2497_1_410 (nat_lit 10000) (cse_173 ec4237_2497_1_138 cse_10 cse_97 cse_232)) (cse_174 ec4237_2497_1_117 cse_27 cse_91 cse_233) cse_52)) (cse_178 ec4237_2497_1_591 Bool.false (nat_lit 3) (cse_182 cse_70 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_0 cse_55) ec4237_2497_1_367 ec4237_2497_1_545 (cse_173 ec4237_2497_1_51 cse_70 cse_32 cse_236) (cse_177 cse_0 cse_55 ec4237_2497_1_349 ec4237_2497_1_430 (cse_174 ec4237_2497_1_19 cse_0 ec4237_2497_1_158 cse_237) cse_231) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 cse_0 cse_55)))))) (cse_180 ec4237_2497_1_651 ec4237_2497_1_647 Bool.true Bool.true (cse_180 ec4237_2497_1_625 ec4237_2497_1_638 Bool.false Bool.true
    (cse_180 ec4237_2497_1_588 ec4237_2497_1_576 Bool.false Bool.false (cse_178 ec4237_2497_1_584 Bool.false (nat_lit 262143) (cse_184 cse_18 cse_61 ec4237_2497_1_503 ec4237_2497_1_433 (cse_179 cse_3 ec4237_2497_1_500 (nat_lit 6) (cse_173 ec4237_2497_1_305 cse_3 cse_170 cse_176)) (cse_174 ec4237_2497_1_198 cse_61 cse_108 cse_228) cse_44)) (cse_178 ec4237_2497_1_572 Bool.false (nat_lit 1030792151039999) (cse_183 cse_33 cse_10 ec4237_2497_1_457 ec4237_2497_1_408 (cse_173 ec4237_2497_1_237 cse_33 cse_166 cse_217) (cse_174 ec4237_2497_1_138 cse_10 cse_97 cse_232) cse_75))) (cse_180 ec4237_2497_1_594 ec4237_2497_1_606 Bool.false Bool.true (cse_178 ec4237_2497_1_590 Bool.false (nat_lit 1572863) (cse_183 cse_34 cse_3 ec4237_2497_1_483 ec4237_2497_1_498 (cse_173 ec4237_2497_1_259 cse_34 cse_168 cse_200) (cse_174 ec4237_2497_1_305 cse_3 cse_170 cse_176) cse_74)) (cse_178 ec4237_2497_1_603 Bool.true (nat_lit 1572863) (cse_181 cse_38 cse_30 ec4237_2497_1_407 ec4237_2497_1_569 (cse_179 cse_27 ec4237_2497_1_406 (nat_lit 65536) (cse_173 ec4237_2497_1_117 cse_27 cse_91 cse_233)) (cse_177 cse_12 ec4237_2497_1_79 ec4237_2497_1_494 ec4237_2497_1_345 (cse_174 ec4237_2497_1_291 cse_12 cse_169 cse_193) cse_240) cse_68)))) (cse_180 ec4237_2497_1_628 ec4237_2497_1_620 Bool.true Bool.true (cse_180 ec4237_2497_1_602 ec4237_2497_1_567 Bool.true Bool.true (cse_178 ec4237_2497_1_600 Bool.true (nat_lit 3) (cse_181 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) cse_61) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_55 ec4237_2497_1_79) ec4237_2497_1_441 ec4237_2497_1_547
    (cse_179 cse_61 ec4237_2497_1_436 (nat_lit 65536) (cse_173 ec4237_2497_1_198 cse_61 cse_108 cse_228)) (cse_177 cse_55 ec4237_2497_1_79 ec4237_2497_1_430 ec4237_2497_1_345 cse_231 cse_240) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false cse_55).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p) ec4237_2497_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 3))).1))) (cse_178 ec4237_2497_1_564 Bool.true (nat_lit 1030792151039999) (cse_181 ec4237_2497_1_88 cse_8 ec4237_2497_1_353 ec4237_2497_1_463 (cse_179 ec4237_2497_1_53 ec4237_2497_1_339 (nat_lit 18446744073709551616) (cse_173 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 76059036013693764102172110471823472)) cse_238)) (cse_174 ec4237_2497_1_247 cse_8 cse_167 cse_208) cse_234))) (cse_180 ec4237_2497_1_575 ec4237_2497_1_558 Bool.true Bool.true (cse_178 ec4237_2497_1_573 Bool.true (nat_lit 1) (cse_181 cse_60 cse_4 ec4237_2497_1_434 ec4237_2497_1_443 (cse_179 cse_55 ec4237_2497_1_420 (nat_lit 4) (cse_173 ec4237_2497_1_176 cse_55 cse_101 cse_230)) cse_229 (cse_11 cse_60 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (cse_9 cse_60) cse_15 cse_69 (cse_13 cse_55 cse_90) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 9671406556917033399222324433200) ec4237_2497_1_251 cse_135 (Nat.add ec4237_2497_1_645 ec4237_2497_1_652) cse_69 cse_15 (Nat.add ec4237_2497_1_299 ec4237_2497_1_303)
    (ec4237_2497_1_254 ec4237_2497_1_75) (cse_155 cse_61 ec4237_2497_1_245 ec4237_2497_1_299 ec4237_2497_1_303 (cse_138 ec4237_2497_1_48 cse_61 ec4237_2497_1_376 cse_215) (cse_147 ec4237_2497_1_239 ec4237_2497_1_282 (nat_lit 2) (cse_138 ec4237_2497_1_18 ec4237_2497_1_239 ec4237_2497_1_143 cse_218))) (cse_141 ec4237_2497_1_75 cse_15 cse_71 cse_212) (nat_lit 49) ((by decide +kernel)) (cse_153 ec4237_2497_1_645 ec4237_2497_1_652 Bool.true Bool.true (cse_153 ec4237_2497_1_559 ec4237_2497_1_630 Bool.true Bool.false (cse_153 ec4237_2497_1_316 ec4237_2497_1_475 Bool.true Bool.true (cse_143 ec4237_2497_1_281 Bool.true (nat_lit 2417851639229258349412142284729) (cse_151 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4237_2497_1_53 (nat_lit 0) ec4237_2497_1_269 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 cse_142) cse_222 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (cse_151 ec4237_2497_1_250 ec4237_2497_1_83 ec4237_2497_1_307 ec4237_2497_1_287 (cse_149 ec4237_2497_1_239 ec4237_2497_1_285 (nat_lit 100) (cse_141 ec4237_2497_1_18 ec4237_2497_1_239 ec4237_2497_1_143 cse_218)) (cse_164 (nat_lit 70) cse_222) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2)) (cse_153 ec4237_2497_1_518 ec4237_2497_1_613 Bool.false Bool.false (cse_143 ec4237_2497_1_513 Bool.false (nat_lit 131071999999) (cse_152 cse_8 cse_33 ec4237_2497_1_350 ec4237_2497_1_338 (cse_141 ec4237_2497_1_164 cse_8 cse_94 cse_203) (cse_138 ec4237_2497_1_123 cse_33 cse_87 cse_207) cse_21))
    (cse_153 ec4237_2497_1_549 ec4237_2497_1_548 Bool.false Bool.false (cse_143 ec4237_2497_1_539 Bool.false (nat_lit 199) (cse_152 cse_12 cse_34 ec4237_2497_1_394 ec4237_2497_1_374 (cse_141 ec4237_2497_1_224 cse_12 cse_110 cse_191) (cse_138 ec4237_2497_1_194 cse_34 cse_99 cse_199) cse_23)) (cse_143 ec4237_2497_1_540 Bool.false (nat_lit 49) (cse_152 cse_14 cse_15 ec4237_2497_1_435 ec4237_2497_1_325 (cse_149 cse_3 ec4237_2497_1_423 (nat_lit 10) (cse_141 ec4237_2497_1_240 cse_3 cse_131 cse_139)) (cse_138 ec4237_2497_1_75 cse_15 cse_71 cse_212) cse_45))))) (cse_153 ec4237_2497_1_632 ec4237_2497_1_639 Bool.false Bool.true (cse_153 ec4237_2497_1_560 ec4237_2497_1_611 Bool.false Bool.false (cse_143 ec4237_2497_1_553 Bool.false (nat_lit 13107199) (cse_152 cse_28 cse_27 ec4237_2497_1_426 ec4237_2497_1_382 (cse_149 cse_10 ec4237_2497_1_409 (nat_lit 10000) (cse_141 ec4237_2497_1_230 cse_10 cse_114 cse_187)) (cse_138 ec4237_2497_1_211 cse_27 cse_104 cse_195) cse_52)) (cse_153 ec4237_2497_1_543 ec4237_2497_1_544 Bool.false Bool.false (cse_143 ec4237_2497_1_535 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 cse_142 cse_61 cse_18 ec4237_2497_1_311 ec4237_2497_1_432 (cse_141 ec4237_2497_1_48 cse_61 ec4237_2497_1_376 cse_215) (cse_147 cse_3 ec4237_2497_1_422 (nat_lit 6) cse_188) cse_44)) (cse_143 ec4237_2497_1_533 Bool.false (nat_lit 131071999999) (cse_150 cse_33 cse_10 ec4237_2497_1_335 ec4237_2497_1_411 (cse_141 ec4237_2497_1_123 cse_33 cse_87 cse_207) (cse_138 ec4237_2497_1_230 cse_10 cse_114 cse_187) cse_75))))
    (cse_153 ec4237_2497_1_554 ec4237_2497_1_619 Bool.false Bool.true (cse_143 ec4237_2497_1_550 Bool.false (nat_lit 199) (cse_150 cse_34 cse_3 ec4237_2497_1_366 ec4237_2497_1_422 (cse_141 ec4237_2497_1_194 cse_34 cse_99 cse_199) cse_188 cse_74)) (cse_153 ec4237_2497_1_587 ec4237_2497_1_507 Bool.true Bool.true (cse_143 ec4237_2497_1_585 Bool.true (nat_lit 199) (cse_151 cse_38 cse_30 ec4237_2497_1_404 ec4237_2497_1_511 (cse_149 cse_27 ec4237_2497_1_381 (nat_lit 65536) (cse_141 ec4237_2497_1_211 cse_27 cse_104 cse_195)) (cse_155 cse_12 ec4237_2497_1_79 ec4237_2497_1_393 ec4237_2497_1_280 (cse_138 ec4237_2497_1_224 cse_12 cse_110 cse_191) (cse_164 (nat_lit 1048576) cse_222)) cse_68)) (cse_143 ec4237_2497_1_502 Bool.true (nat_lit 131071999999) (cse_151 ec4237_2497_1_88 cse_8 ec4237_2497_1_286 ec4237_2497_1_354 (cse_149 ec4237_2497_1_53 ec4237_2497_1_257 (nat_lit 18446744073709551616) (cse_141 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9671406556917033399222324433200)) cse_220)) (cse_138 ec4237_2497_1_164 cse_8 cse_94 cse_203) cse_234))))))))))) (cse_181 cse_7 cse_4 ec4237_2497_1_368 ec4237_2497_1_443 (cse_179 cse_0 ec4237_2497_1_351 (nat_lit 4) (cse_173 ec4237_2497_1_19 cse_0 ec4237_2497_1_158 cse_237)) cse_229 (cse_11 cse_7 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (cse_9 cse_7) cse_15 cse_24 (cse_13 cse_0 cse_90) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 9507379501711720438984537514323476480) ec4237_2497_1_262 cse_136
    (Nat.add ec4237_2497_1_648 ec4237_2497_1_653) cse_24 cse_15 (Nat.add ec4237_2497_1_379 ec4237_2497_1_319) (ec4237_2497_1_272 ec4237_2497_1_52) (cse_160 cse_6 ec4237_2497_1_245 ec4237_2497_1_379 ec4237_2497_1_319 (cse_145 ec4237_2497_1_197 cse_6 cse_95 cse_205) (cse_163 ec4237_2497_1_239 ec4237_2497_1_302 (nat_lit 2) (cse_145 ec4237_2497_1_0 ec4237_2497_1_239 ec4237_2497_1_147 cse_221))) (cse_148 ec4237_2497_1_52 cse_15 ec4237_2497_1_360 cse_219) (nat_lit 19660799) ((by decide +kernel)) (cse_157 ec4237_2497_1_648 ec4237_2497_1_653 Bool.true Bool.true (cse_157 ec4237_2497_1_617 ec4237_2497_1_637 Bool.true Bool.false (cse_157 ec4237_2497_1_329 ec4237_2497_1_604 Bool.true Bool.true (cse_161 ec4237_2497_1_297 Bool.true (nat_lit 2376844875427930109359368277911666687) (cse_162 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4237_2497_1_53 (nat_lit 0) ec4237_2497_1_283 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 cse_146) cse_225 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (cse_157 ec4237_2497_1_504 ec4237_2497_1_521 Bool.true Bool.false (cse_161 ec4237_2497_1_497 Bool.true (nat_lit 393215) (cse_162 ec4237_2497_1_250 ec4237_2497_1_83 ec4237_2497_1_320 ec4237_2497_1_310 (cse_158 ec4237_2497_1_239 ec4237_2497_1_306 (nat_lit 100) (cse_148 ec4237_2497_1_0 ec4237_2497_1_239 ec4237_2497_1_147 cse_221)) (cse_165 (nat_lit 70) cse_225) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2)) (cse_161 ec4237_2497_1_515 Bool.false (nat_lit 128849018879999999)
    (cse_156 cse_8 cse_33 ec4237_2497_1_363 ec4237_2497_1_336 (cse_148 ec4237_2497_1_140 cse_8 cse_92 cse_209) (cse_145 ec4237_2497_1_77 cse_33 cse_50 cse_216) cse_21)))) (cse_157 ec4237_2497_1_563 ec4237_2497_1_614 Bool.false Bool.false (cse_161 ec4237_2497_1_557 Bool.false (nat_lit 196607999) (cse_156 cse_12 cse_34 ec4237_2497_1_428 ec4237_2497_1_400 (cse_148 ec4237_2497_1_231 cse_12 cse_111 cse_192) (cse_145 ec4237_2497_1_200 cse_34 cse_100 cse_201) cse_23)) (cse_157 ec4237_2497_1_555 ec4237_2497_1_542 Bool.false Bool.false (cse_161 ec4237_2497_1_551 Bool.false (nat_lit 19660799) (cse_156 cse_14 cse_15 ec4237_2497_1_449 ec4237_2497_1_318 (cse_158 cse_3 ec4237_2497_1_445 (nat_lit 10) (cse_148 ec4237_2497_1_252 cse_3 cse_132 cse_154)) (cse_145 ec4237_2497_1_52 cse_15 ec4237_2497_1_360 cse_219) cse_45)) (cse_161 ec4237_2497_1_534 Bool.false (nat_lit 65535) (cse_156 cse_26 cse_25 ec4237_2497_1_401 ec4237_2497_1_352 (cse_158 cse_6 ec4237_2497_1_380 (nat_lit 300) (cse_148 ec4237_2497_1_197 cse_6 cse_95 cse_205)) (cse_145 ec4237_2497_1_118 cse_25 cse_76 cse_214) cse_51))))) (cse_157 ec4237_2497_1_640 ec4237_2497_1_641 Bool.false Bool.true (cse_157 ec4237_2497_1_570 ec4237_2497_1_618 Bool.false Bool.false (cse_161 ec4237_2497_1_566 Bool.false (nat_lit 12884901887999) (cse_156 cse_28 cse_27 ec4237_2497_1_442 ec4237_2497_1_412 (cse_158 cse_10 ec4237_2497_1_437 (nat_lit 10000) (cse_148 ec4237_2497_1_238 cse_10 cse_118 cse_189)) (cse_145 ec4237_2497_1_215 cse_27 cse_105 cse_197) cse_52)) (cse_157 ec4237_2497_1_552 ec4237_2497_1_568 Bool.false Bool.false
    (cse_161 ec4237_2497_1_546 Bool.false (nat_lit 128849018879999999) (cse_159 cse_33 cse_10 ec4237_2497_1_334 ec4237_2497_1_438 (cse_148 ec4237_2497_1_77 cse_33 cse_50 cse_216) (cse_145 ec4237_2497_1_238 cse_10 cse_118 cse_189) cse_75)) (cse_161 ec4237_2497_1_565 Bool.false (nat_lit 196607999) (cse_159 cse_34 cse_3 ec4237_2497_1_396 ec4237_2497_1_444 (cse_148 ec4237_2497_1_200 cse_34 cse_100 cse_201) (cse_145 ec4237_2497_1_252 cse_3 cse_132 cse_154) cse_74)))) (cse_157 ec4237_2497_1_581 ec4237_2497_1_622 Bool.true Bool.true (cse_162 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) cse_25) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_8 ec4237_2497_1_79) ec4237_2497_1_361 ec4237_2497_1_508 (cse_158 cse_25 ec4237_2497_1_355 (nat_lit 65536) (cse_148 ec4237_2497_1_118 cse_25 cse_76 cse_214)) (cse_160 cse_8 ec4237_2497_1_79 ec4237_2497_1_375 ec4237_2497_1_298 cse_213 cse_226) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false cse_8).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 cse_0 ec4237_2497_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)) (cse_157 ec4237_2497_1_597 ec4237_2497_1_514 Bool.true Bool.true (cse_161 ec4237_2497_1_593 Bool.true (nat_lit 196607999) (cse_162 cse_38 cse_30 ec4237_2497_1_427 ec4237_2497_1_530 (cse_158 cse_27 ec4237_2497_1_414 (nat_lit 65536) (cse_148 ec4237_2497_1_215 cse_27 cse_105 cse_197)) (cse_160 cse_12 ec4237_2497_1_79 ec4237_2497_1_421 ec4237_2497_1_298
    (cse_145 ec4237_2497_1_231 cse_12 cse_111 cse_192) cse_226) cse_68)) (cse_161 ec4237_2497_1_509 Bool.true (nat_lit 128849018879999998) (cse_162 ec4237_2497_1_88 cse_8 ec4237_2497_1_308 ec4237_2497_1_375 (cse_158 ec4237_2497_1_53 ec4237_2497_1_290 (nat_lit 18446744073709551616) (cse_148 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9507379501711720438984537514323476480)) cse_224)) cse_213 cse_234)))))))))))))))))) (cse_127 ec4237_2497_1_265 Bool.true (nat_lit 5440166188265831286177320140729) (cse_128 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4237_2497_1_53 (nat_lit 0) ec4237_2497_1_244 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 cse_120) cse_211 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))) (cse_124 ec4237_2497_1_455 ec4237_2497_1_605 Bool.true Bool.false (cse_128 ec4237_2497_1_250 ec4237_2497_1_83 ec4237_2497_1_288 ec4237_2497_1_258 (cse_125 ec4237_2497_1_239 ec4237_2497_1_268 (nat_lit 100) (cse_117 ec4237_2497_1_14 ec4237_2497_1_239 ec4237_2497_1_165 cse_206)) (cse_129 (nat_lit 70) cse_211) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2) (cse_124 ec4237_2497_1_505 ec4237_2497_1_528 Bool.false Bool.false (cse_127 ec4237_2497_1_499 Bool.false (nat_lit 294911999999) (cse_122 cse_8 cse_33 ec4237_2497_1_326 ec4237_2497_1_301 (cse_117 ec4237_2497_1_119 cse_8 cse_77 cse_198) (cse_119 ec4237_2497_1_78 cse_33 cse_48 cse_202) cse_21)) (cse_127 ec4237_2497_1_517 Bool.false
    (nat_lit 449) (cse_122 cse_12 cse_34 ec4237_2497_1_372 ec4237_2497_1_337 (cse_117 ec4237_2497_1_210 cse_12 cse_102 cse_190) (cse_119 ec4237_2497_1_145 cse_34 cse_89 cse_196) cse_23))))) (cse_124 ec4237_2497_1_627 ec4237_2497_1_631 Bool.false Bool.true (cse_124 ec4237_2497_1_522 ec4237_2497_1_608 Bool.false Bool.false (cse_127 ec4237_2497_1_516 Bool.false (nat_lit 49) (cse_122 cse_14 cse_15 ec4237_2497_1_413 ec4237_2497_1_277 (cse_125 cse_3 ec4237_2497_1_395 (nat_lit 10) (cse_117 ec4237_2497_1_228 cse_3 cse_109 cse_116)) (cse_119 ec4237_2497_1_43 cse_15 ec4237_2497_1_364 cse_204) cse_45)) (cse_124 ec4237_2497_1_541 ec4237_2497_1_519 Bool.false Bool.false (cse_127 ec4237_2497_1_536 Bool.false (nat_lit 29491199) (cse_122 cse_28 cse_27 ec4237_2497_1_399 ec4237_2497_1_348 (cse_125 cse_10 ec4237_2497_1_385 (nat_lit 10000) (cse_117 ec4237_2497_1_222 cse_10 cse_106 cse_186)) (cse_119 ec4237_2497_1_173 cse_27 cse_96 cse_194) cse_52)) (cse_127 ec4237_2497_1_512 Bool.false (nat_lit 294911999999) (cse_121 cse_33 cse_10 ec4237_2497_1_309 ec4237_2497_1_384 (cse_117 ec4237_2497_1_78 cse_33 cse_48 cse_202) (cse_119 ec4237_2497_1_222 cse_10 cse_106 cse_186) cse_75)))) (cse_124 ec4237_2497_1_538 ec4237_2497_1_612 Bool.false Bool.true (cse_127 ec4237_2497_1_532 Bool.false (nat_lit 449) (cse_121 cse_34 cse_3 ec4237_2497_1_341 ec4237_2497_1_398 (cse_117 ec4237_2497_1_145 cse_34 cse_89 cse_196) cse_185 cse_74)) (cse_124 ec4237_2497_1_580 ec4237_2497_1_496 Bool.true Bool.true (cse_127 ec4237_2497_1_577 Bool.true
    (nat_lit 449) (cse_128 cse_38 cse_30 ec4237_2497_1_371 ec4237_2497_1_501 (cse_125 cse_27 ec4237_2497_1_356 (nat_lit 65536) (cse_117 ec4237_2497_1_173 cse_27 cse_96 cse_194)) (cse_123 cse_12 ec4237_2497_1_79 ec4237_2497_1_365 ec4237_2497_1_256 (cse_119 ec4237_2497_1_210 cse_12 cse_102 cse_190) (cse_129 (nat_lit 1048576) cse_211)) cse_68)) (cse_127 ec4237_2497_1_481 Bool.true (nat_lit 294911999999) (cse_128 ec4237_2497_1_88 cse_8 ec4237_2497_1_266 ec4237_2497_1_323 (cse_125 ec4237_2497_1_53 ec4237_2497_1_246 (nat_lit 18446744073709551616) (cse_117 (nat_lit 1) ec4237_2497_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21760664753063325148250229971000)) cse_210)) (cse_119 ec4237_2497_1_119 cse_8 cse_77 cse_198) cse_234)))))) ((by decide +kernel)))), ?_⟩
  have he : (y none : ZMod (ℓ.val ^ p.s)) = y (some ℓ) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.natCast_pow]
    exact cong ℓ
  simp [he]

/-- Wrap a ride realizing a central translation to transport pads. -/
theorem Pad.wrap_q842_oai {J : Type} [Fintype J] {x : J → G p.s ℤ} (hx : ∀ j, Tiny p.X (x j))
    {h : p.Label → ℝ} {l : ℝ}
    (t : b.routing.ride x (fun j => central p.s (y none) * x j) h l) :
    FamilyTrip P Subtype.val (fun _ (j : J × b.I) => b.mask j.2)
      (fun i j => central p.s (y i) * b.mask j.2)
      (connectorCost p + h + connectorCost p) (connectorLeak p + l + connectorLeak p) := by
  have hx' j : Tiny (p.X ^ 10) (x j) := (hx j).mono_q842 (le_self_pow₀ p.one_le_X_q842 (by decide))
  have path := FoldRide.forward t 1
  unfold encode at path
  simp only [one_mul] at path
  refine (FamilyTrip.trans ?_ path).trans ?_
  · exact FamilyTrip.batch fun j => b.start (x := x j) (hx' j)
  · exact FamilyTrip.batch fun j =>
      b.stop y (x := x j) (hx' j) (fits_central y small cong (x := x j) (hx j))

end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Pad.wrap_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Pad.wrap_q842_oai
