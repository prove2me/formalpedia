-- Prove2me | solution 1 for OAI.Computability.BorderVNP.Diagonal.stretch_of_native_columns
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T16:16:59.457021+00:00
-- url     : https://prove2.me/submissions/1f87f990-287e-4f17-9376-56e3905c19a8

import Mathlib
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Theorems.hex_eb.hex_f3.Thm_OAI_Computability_BorderVNP_Diagonal_eventually_reader_inputs
import Theorems.hex_11.hex_55.Thm_OAI_Computability_BorderVNP_Diagonal_geometric_branch_excludes_unit_evaluator
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
-- OAI.Computability.VPVNP.RAMSerialization
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSerialization

open BurstRAM RAMMemory

variable {w k : ℕ}

theorem arrayBits_at (a : Fin k → Word w) (i : Fin k) (j : Fin w) :
    arrayBits k w a (finProdFinEquiv (i, j)) = wordBits w (a i) j := by
  simp [arrayBits, Equiv.curry]

variable {α : Type*}

variable {cap : ℕ}

end RAMSerialization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWord
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

theorem value_ofFn (w : ℕ) (d : Fin w → Bool) :
    value (List.ofFn d) = ∑ i, (d i).toNat * 2 ^ i.val := by
  induction w with
  | zero => simp [value]
  | succ w ih =>
    rw [List.ofFn_succ, value, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← Nat.mul_assoc,
      ← Finset.sum_mul]
    rw [Nat.mul_comm]

theorem value_wordBits {w : ℕ} (a : BurstRAM.Word w) : value (BurstRAM.wordBits a) = a.val := by
  let d := RAMSerialization.wordBits w a
  have he : ((RAMSerialization.wordBits w).symm d).val =
      ∑ i, (finTwoEquiv.symm (d i)).val * 2 ^ i.val := finFunctionFinEquiv_apply _
  have hd (i : Fin w) : (finTwoEquiv.symm (d i)).val = (d i).toNat := by cases d i <;> rfl
  rw [show (RAMSerialization.wordBits w).symm d = a from Equiv.symm_apply_apply _ _] at he
  simpa only [BurstRAM.wordBits, value_ofFn, hd] using he.symm

end TapeWord

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ParseGrammar
section

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

namespace ParseGrammar

variable {R V H : Type*} {n : ℕ}

theorem split_degrees (d : Fin n) (b : Fin d.val) :
    ((leftDegree d b).val + 1) + ((rightDegree d b).val + 1) = d.val + 1 := by
  change b.val + 1 + (d.val - 1 - b.val + 1) = d.val + 1
  have := b.isLt
  omega

variable [Fintype V] [Fintype H] [CommSemiring R]

theorem eval_terminal (G : ParseGrammar R V H n) {d : Fin n} (hd : d.val = 0) (h : H) :
    G.eval d h = ∑ v, C (G.terminal h v) * X v := by
  rw [eval]; simp [hd]

theorem eval_binary (G : ParseGrammar R V H n) {d : Fin n} (hd : d.val ≠ 0) (h : H) :
    G.eval d h = ∑ b, ∑ i, ∑ j,
      C (G.binary d h b i j) * G.eval (leftDegree d b) i * G.eval (rightDegree d b) j := by
  rw [eval]; simp [hd]

/-- The recursive evaluation agrees with every state table that satisfies the grammar
equations, simultaneously for all states and positive degrees through `n`. -/
theorem eval_eq_of_recurrence (G : ParseGrammar R V H n) (f : Fin n → H → MvPolynomial V R)
    (hterminal : ∀ d h, d.val = 0 → f d h = ∑ v, C (G.terminal h v) * X v)
    (hbinary : ∀ d h, d.val ≠ 0 → f d h = ∑ b, ∑ i, ∑ j,
      C (G.binary d h b i j) * f (leftDegree d b) i * f (rightDegree d b) j)
    (d : Fin n) (h : H) : G.eval d h = f d h := by
  induction d using (measure (fun d : Fin n ↦ d.val)).wf.induction generalizing h with
  | h d ih =>
    by_cases hd : d.val = 0
    · rw [eval_terminal _ hd, hterminal _ _ hd]
    · rw [eval_binary _ hd, hbinary _ _ hd]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ih _ (leftDegree_lt d b) i, ih _ (rightDegree_lt d b) j]

/-- Every state polynomial is homogeneous in the input variables of its declared degree. -/
theorem eval_isHomogeneous (G : ParseGrammar R V H n) (d : Fin n) (h : H) :
    (G.eval d h).IsHomogeneous (d.val + 1) := by
  induction d using (measure (fun d : Fin n ↦ d.val)).wf.induction generalizing h with
  | h d ih =>
    by_cases hd : d.val = 0
    · rw [eval_terminal _ hd, hd]
      refine IsHomogeneous.sum _ _ _ fun v _ ↦ ?_
      simpa using (isHomogeneous_C V (G.terminal h v)).mul (isHomogeneous_X R v)
    · rw [eval_binary _ hd]
      refine IsHomogeneous.sum _ _ _ fun b _ ↦ IsHomogeneous.sum _ _ _ fun i _ ↦
        IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
      simpa [split_degrees] using
        ((isHomogeneous_C V (G.binary d h b i j)).mul (ih _ (leftDegree_lt d b) i)).mul
          (ih _ (rightDegree_lt d b) j)

variable (G : ParseGrammar R V H n)

end ParseGrammar

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.QuantumFactoring.BooleanFold
section

namespace OAI

section
open scoped BigOperators

namespace ExactQuantumFactoring.BooleanNetwork
open scoped BigOperators

lemma any_eval {n : ℕ} (cs : List (BooleanNetwork n 1)) (x : Fin n → Bool) :
    (any cs).eval x 0=true ↔ ∃ c ∈ cs, c.eval x 0=true := by
  induction cs with
  | nil => simp [any]
  | cons c cs ih => simp [any,ih]

lemma any_count {n c : ℕ} (cs : List (BooleanNetwork n 1))
    (h : ∀ a ∈ cs, a.net.count ≤ c) : (any cs).net.count ≤ cs.length*(c+4)+1 := by
  induction cs with
  | nil => simp [any]
  | cons a cs ih =>
    have ha := h a (by simp)
    have hc := ih (fun b hb => h b (by simp [hb]))
    simp only [any,count_bor,List.length_cons]
    nlinarith

lemma all_eval {n : ℕ} (cs : List (BooleanNetwork n 1)) (x : Fin n → Bool) :
    (all cs).eval x 0=true ↔ ∀ c ∈ cs, c.eval x 0=true := by
  induction cs with
  | nil => simp [all]
  | cons c cs ih => simp [all,ih]

lemma all_count {n c : ℕ} (cs : List (BooleanNetwork n 1))
    (h : ∀ a ∈ cs, a.net.count ≤ c) : (all cs).net.count ≤ cs.length*(c+1)+1 := by
  induction cs with
  | nil => simp [all]
  | cons a cs ih =>
    have ha := h a (by simp)
    have hc := ih (fun b hb => h b (by simp [hb]))
    simp only [all,count_band,List.length_cons]
    nlinarith

end ExactQuantumFactoring.BooleanNetwork

end

end OAI

end

-- OAI.Computability.QuantumFactoring.ModularMultiply
section

namespace OAI

section
open scoped BigOperators

namespace ExactQuantumFactoring.BitArithmetic
open BooleanNetwork

lemma wordMux_eval {n w : ℕ} (c : BooleanNetwork n 1) (a b : BooleanNetwork n w)
    (x : Basis n) :
    (wordMux c a b).eval x = if c.eval x 0 then a.eval x else b.eval x := by
  funext i
  simp only [wordMux, eval_comp, eval_vector, eval_mux, eval_bit, eval_pair]
  have h₀ : (⟨0,by omega⟩ : Fin (1+w+w)) = (Fin.castAdd w ((0 : Fin 1).castAdd w)) := rfl
  have h₁ : (⟨1+i.val,by omega⟩ : Fin (1+w+w)) = (Fin.natAdd 1 i).castAdd w := rfl
  have h₂ : (⟨1+w+i.val,by omega⟩ : Fin (1+w+w)) = Fin.natAdd (1+w) i := rfl
  simp only [h₀,h₁,h₂,Fin.append_left,Fin.append_right]
  split <;> rfl

lemma wordMux_count {n w : ℕ} (c : BooleanNetwork n 1) (a b : BooleanNetwork n w) :
    (wordMux c a b).net.count = c.net.count+a.net.count+b.net.count+7*w := by
  simp [wordMux, count_comp, count_pair, Nat.mul_comm]

end ExactQuantumFactoring.BitArithmetic

end

end OAI

end

-- OAI.Computability.QuantumFactoring.ArithmeticPredicates
section

namespace OAI

section
open scoped BigOperators

namespace ExactQuantumFactoring.BitArithmetic
open Std.Sat Std.Tactic.BVDecide
open AIGCompiler BooleanNetwork

lemma ult_correct (w : ℕ) (a b : Basis w) :
    (ult w).eval (Fin.append a b) 0 =
      decide ((bitsValue a).toNat < (bitsValue b).toNat) := by
  rw [ult,compile_correct]
  have h := BVPred.mkUlt_denote_eq (inputs (w+w)).1
    (leftWord (Fin.append a b)) (rightWord (Fin.append a b))
    (binaryInputs w) (Fin.append a b) (binaryInputs_left w _) (binaryInputs_right w _)
  simpa only [leftWord_append,rightWord_append,BitVec.ult] using h

lemma ult_count (w : ℕ) : (ult w).net.count ≤ 48*w+8 := by
  have h := compile_count (BVPred.mkUlt (inputs (w+w)).1 (binaryInputs w)).aig
    (m := 1) (fun _ => (BVPred.mkUlt (inputs (w+w)).1 (binaryInputs w)).ref)
  have hs := AIGBounds.ult_size (inputs (w+w)).1 (binaryInputs w)
  rw [inputs_size] at hs
  dsimp only [ult]
  omega

lemma wordLt_eval {n w : ℕ} (a b : BooleanNetwork n w) (x : Basis n) :
    (wordLt a b).eval x 0 = decide ((bitsValue (a.eval x)).toNat < (bitsValue (b.eval x)).toNat) := by
  rw [wordLt,eval_comp,eval_pair,ult_correct]

lemma wordLt_count {n w : ℕ} (a b : BooleanNetwork n w) :
    (wordLt a b).net.count ≤ a.net.count+b.net.count+48*w+8 := by
  simp only [wordLt,count_comp,count_pair]
  have := ult_count w
  omega

lemma wordLe_eval {n w : ℕ} (a b : BooleanNetwork n w) (x : Basis n) :
    (wordLe a b).eval x 0 = decide ((bitsValue (a.eval x)).toNat ≤ (bitsValue (b.eval x)).toNat) := by
  rw [wordLe,eval_bnot,wordLt_eval]
  by_cases h : (bitsValue (a.eval x)).toNat ≤ (bitsValue (b.eval x)).toNat
  · simp [h,Nat.not_lt.mpr h]
  · simp [h,Nat.lt_of_not_ge h]

lemma wordLe_count {n w : ℕ} (a b : BooleanNetwork n w) :
    (wordLe a b).net.count ≤ a.net.count+b.net.count+48*w+9 := by
  simp only [wordLe,count_bnot]
  have := wordLt_count b a
  omega

lemma wordEq_eval (w : ℕ) (a b : Basis w) :
    (wordEq w).eval (Fin.append a b) 0 = decide (bitsValue a = bitsValue b) := by
  have he : (select (Fin.addCases (Fin.natAdd w) (Fin.castAdd w))).eval (Fin.append a b) =
      Fin.append b a := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [eval_select,Function.comp_apply,Fin.addCases_left,Fin.addCases_right,
        Fin.append_left,Fin.append_right]
  rw [wordEq,eval_bnot,eval_bor,eval_comp,he,ult_correct,ult_correct]
  have hh : bitsValue a = bitsValue b ↔ (bitsValue a).toNat=(bitsValue b).toNat := by
    constructor
    · exact congrArg BitVec.toNat
    · exact BitVec.eq_of_toNat_eq
  simp only [hh]
  cases h₁ : decide ((bitsValue a).toNat < (bitsValue b).toNat) <;>
    cases h₂ : decide ((bitsValue b).toNat < (bitsValue a).toNat) <;>
    simp_all <;> omega

lemma wordEq_count (w : ℕ) : (wordEq w).net.count ≤ 96*w+21 := by
  simp only [wordEq,count_bnot,count_bor,count_comp,count_select,zero_add]
  have := ult_count w
  omega

end ExactQuantumFactoring.BitArithmetic

end

end OAI

end

-- OAI.Computability.QuantumFactoring.WordResize
section

namespace OAI

section
open scoped BigOperators

namespace ExactQuantumFactoring.BitArithmetic
open BooleanNetwork

lemma resizeWord_value (u w : ℕ) (x : Basis u) :
    bitsValue ((resizeWord u w).eval x)=(bitsValue x).setWidth w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (bitsValue ((resizeWord u w).eval x)).getLsbD i =
    (resizeWord u w).eval x ⟨i,hi⟩ from bitsValue_bit _ ⟨i,hi⟩,
    BitVec.getLsbD_setWidth]
  simp only [hi,decide_true,Bool.true_and,resizeWord,eval_vector]
  by_cases hu : i<u
  · rw [dite_eq_left hu,eval_bit]
    exact (bitsValue_bit x ⟨i,hu⟩).symm
  · rw [dite_eq_right hu]
    simpa only [eval_constant] using (BitVec.getLsbD_of_ge (bitsValue x) i (by omega)).symm

lemma resizeWord_count (u w : ℕ) : (resizeWord u w).net.count≤w := by
  have hh := count_vector_le (c:=1)
    (fun i : Fin w => if h : i.val<u then bit ⟨i.val,h⟩ else constant false) (by
      intro i
      by_cases h : i.val<u
      · have he : (if h : i.val<u then bit (n:=u) ⟨i.val,h⟩ else constant false)=bit ⟨i.val,h⟩ := dite_eq_left h
        exact (congrArg (fun c : BooleanNetwork u 1 => c.net.count) he).trans_le (by simp)
      · have he : (if h : i.val<u then bit (n:=u) ⟨i.val,h⟩ else constant false)=constant false := dite_eq_right h
        exact (congrArg (fun c : BooleanNetwork u 1 => c.net.count) he).trans_le (by simp))
  simpa only [resizeWord,mul_one] using hh

lemma resizeWord_toNat {u w : ℕ} (h : u≤w) (x : Basis u) :
    (bitsValue ((resizeWord u w).eval x)).toNat=(bitsValue x).toNat := by
  rw [resizeWord_value,setWidth_toNat_of_le h]

end ExactQuantumFactoring.BitArithmetic

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitNumbers
section

namespace OAI

section
open scoped BigOperators

namespace ExactQuantumFactoring
open scoped BigOperators

lemma bitsValue_ofFn {b : ℕ} (v : Fin (2^b)) :
    (bitsValue (fun i : Fin b => v.val.testBit i.val)).toNat = v.val := by
  have he : (fun i : Fin b => v.val.testBit i.val) =
      (fun i : Fin b => (BitVec.ofNat b v.val).getLsbD i.val) := by simp
  rw [he, bitsValue_bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt]

end ExactQuantumFactoring

end

end OAI

end

-- OAI.Computability.BorderVNP.ResidueBox
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueBox

open scoped BigOperators Pointwise

variable {σ ι E : Type*} [CommSemiring E]

/-- Each coordinate of an embedded polynomial monomial is between zero and the total degree. -/
theorem polynomial_coordinate_bounds (g : MvPolynomial (Option σ) E)
    {e : Exponent σ} (he : e ∈ (toLaurent g).coeff.support) (i : Option σ) :
    0 ≤ e i ∧ e i ≤ g.totalDegree := by
  classical
  change e ∈ ((AddMonoidAlgebra.coeff g).mapDomain (polynomialExponents _)).support at he
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support he)
  change 0 ≤ (m i : ℤ) ∧ (m i : ℤ) ≤ g.totalDegree
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast
    (MvPolynomial.le_degreeOf_of_mem_support i hm).trans (g.degreeOf_le_totalDegree i)⟩

/-- The interval of possible shifts of a test exponent, including possible cancellations. -/
theorem equationProduct_coordinate_bounds [Fintype ι] (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) {e : Exponent σ}
    (he : e ∈ (equationProduct q g).coeff.support) (i : Option σ) :
    0 ≤ e i ∧ e i ≤ ((q - 1) * ∑ j, (g j).totalDegree : ℕ) := by
  obtain ⟨hl, hu⟩ := polynomial_coordinate_bounds _ he i
  refine ⟨hl, hu.trans ?_⟩
  exact_mod_cast calc
    (∏ j, g j ^ (q - 1)).totalDegree ≤ ∑ j, (g j ^ (q - 1)).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ j, (q - 1) * (g j).totalDegree := Finset.sum_le_sum fun j _ =>
      MvPolynomial.totalDegree_pow _ _
    _ = _ := (Finset.mul_sum ..).symm

/-- Each exponent before extraction is the sum of an exponent of the test and a
nonnegative shift whose coordinates are bounded by `(q − 1) S`. -/
theorem before_extraction_bounds [Fintype ι] (q : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (f : Laurent σ E) {j : Exponent σ} (hj : j ∈ (f * equationProduct q g).coeff.support) :
    ∃ e ∈ f.coeff.support, ∀ i, e i ≤ j i ∧
      j i ≤ e i + ((q - 1) * ∑ k, (g k).totalDegree : ℕ) := by
  classical
  obtain ⟨e, he, a, ha, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hj)
  refine ⟨e, he, fun i => ?_⟩
  obtain ⟨hl, hu⟩ := equationProduct_coordinate_bounds q g ha i
  change e i ≤ e i + a i ∧ e i + a i ≤ _
  omega

/-- In an interval shorter than the multiplicative group order, no distinct Laurent exponents
are congruent. The interval may start at a negative exponent. -/
theorem eq_of_modEq_of_mem_interval {lo W N a b : ℤ} (hW : W < N)
    (ha : lo ≤ a ∧ a ≤ lo + W) (hb : lo ≤ b ∧ b ≤ lo + W) (hab : a ≡ b [ZMOD N]) :
    a = b := by
  have h := (hab.sub_right lo).eq
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

end ResidueBox

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueFourier
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open scoped BigOperators Classical

variable {ι E K : Type*} [Fintype ι] [Field E] [Field K]

/-- The product of a monomial and an inverse monomial has their exponent difference. -/
theorem monomialValue_mul_neg (x : ι → Kˣ) (a j : ι → ℤ) :
    monomialValue x a * monomialValue x (-j) = monomialValue x (a - j) := by
  unfold monomialValue
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact (zpow_add₀ (x i).ne_zero (a i) (-j i)).symm

variable [Fintype K]

/-- An integer power sums to zero on the nonzero field elements unless its exponent is
divisible by the group order. This includes inverse powers. -/
theorem sum_units_zpow (k : ℤ) :
    ∑ x : Kˣ, (x : K) ^ k =
      if (Fintype.card Kˣ : ℤ) ∣ k then (Fintype.card Kˣ : K) else 0 := by
  classical
  let χ : Kˣ →* K :=
    { toFun := fun x => (x : K) ^ k
      map_one' := by simp
      map_mul' := by intro x y; simp [mul_zpow] }
  have trivial : χ = 1 ↔ (Fintype.card Kˣ : ℤ) ∣ k := by
    constructor
    · intro h
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
      have horder : orderOf g = Fintype.card Kˣ :=
        (orderOf_eq_card_of_forall_mem_zpowers hg).trans Nat.card_eq_fintype_card
      rw [← horder, orderOf_dvd_iff_zpow_eq_one]
      apply Units.ext
      rw [Units.val_zpow_eq_zpow_val]
      exact DFunLike.congr_fun h g
    · intro h
      ext x
      have hd : (orderOf x : ℤ) ∣ k :=
        (Int.natCast_dvd_natCast.mpr orderOf_dvd_card).trans h
      simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply,
        ← Units.val_zpow_eq_zpow_val, orderOf_dvd_iff_zpow_eq_one.mp hd, Units.val_one]
  change ∑ x : Kˣ, χ x = _
  simp only [sum_hom_units, trivial]
  split_ifs <;> simp

/-- Character orthogonality on the product grid. -/
theorem sum_monomialValue (a : ι → ℤ) :
    ∑ x : ι → Kˣ, monomialValue x a =
      if ∀ i, (Fintype.card Kˣ : ℤ) ∣ a i
      then (Fintype.card Kˣ : K) ^ Fintype.card ι else 0 := by
  classical
  change (∑ x : ι → Kˣ, ∏ i, (x i : K) ^ (a i)) = _
  rw [← Fintype.prod_sum (fun (i : ι) (u : Kˣ) => (u : K) ^ a i)]
  simp_rw [sum_units_zpow]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The order of the multiplicative grid is invertible in its field, including in
characteristic two. -/
theorem card_units_ne_zero : (Fintype.card Kˣ : K) ≠ 0 := by
  have h : 1 ≤ Fintype.card K := Fintype.card_pos
  rw [Fintype.card_units, Nat.cast_sub h, FiniteField.cast_card_eq_zero, Nat.cast_one,
    zero_sub]
  exact neg_ne_zero.mpr one_ne_zero

/-- Extract a Laurent coefficient from grid values when its exponent is the unique
representative of its residue class in the support. The exponent being queried may
lie outside the support, in which case both sides vanish. -/
theorem coefficient_of_unique_residue (φ : E →+* K) (v : (ι → ℤ) →₀ E) (j : ι → ℤ)
    (unique : ∀ a ∈ v.support, (∀ i, (Fintype.card Kˣ : ℤ) ∣ a i - j i) → a = j) :
    φ (v j) = ((Fintype.card Kˣ : K) ^ Fintype.card ι)⁻¹ *
      ∑ x : ι → Kˣ, gridValue φ v x * monomialValue x (-j) := by
  classical
  let c : K := (Fintype.card Kˣ : K) ^ Fintype.card ι
  have hc : c ≠ 0 := pow_ne_zero _ card_units_ne_zero
  have sum_eq : (∑ x : ι → Kˣ, gridValue φ v x * monomialValue x (-j)) =
      c * φ (v j) := by
    simp only [gridValue, Finset.sum_mul, mul_assoc, monomialValue_mul_neg]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_monomialValue]
    rw [Finset.sum_eq_single j]
    · simp [c, mul_comm]
    · intro a ha hne
      have h : ¬∀ i, (Fintype.card Kˣ : ℤ) ∣ (a - j) i :=
        fun hdiv => hne (unique a ha hdiv)
      simp only [ite_eq_right_iff.mpr (fun h' => (h h').elim), mul_zero]
    · intro hj
      simp [Finsupp.notMem_support_iff.mp hj]
  rw [sum_eq]
  change φ (v j) = c⁻¹ * (c * φ (v j))
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Page 38's multiplicative interpolation formula for a box of coordinate width less
than the number of nonzero field elements, allowing arbitrary signed translations. -/
theorem coefficient_on_box (φ : E →+* K) (v : (ι → ℤ) →₀ E) (j lo : ι → ℤ) (width : ℕ)
    (hwidth : width < Fintype.card Kˣ)
    (hj : ∀ i, lo i ≤ j i ∧ j i ≤ lo i + width)
    (hv : ∀ a ∈ v.support, ∀ i, lo i ≤ a i ∧ a i ≤ lo i + width) :
    φ (v j) = ((Fintype.card Kˣ : K) ^ Fintype.card ι)⁻¹ *
      ∑ x : ι → Kˣ, gridValue φ v x * monomialValue x (-j) := by
  apply coefficient_of_unique_residue
  intro a ha hdiv
  funext i
  exact ResidueBox.eq_of_modEq_of_mem_interval (by exact_mod_cast hwidth) (hv a ha i) (hj i)
    (Int.modEq_of_dvd (hdiv i)).symm

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchGridExtension
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

variable (E₀ K : Type*) [Field E₀] [Fintype E₀] [Field K] [Algebra E₀ K]

/-- Membership in the grid extension is tested by a single Frobenius equation. -/
theorem mem_gridExtension {m : ℕ} (x : K) :
    x ∈ gridExtension E₀ K m ↔ x ^ (Fintype.card E₀ ^ m) = x := by
  change (FiniteField.frobeniusAlgHom E₀ K ^ m) x = x ↔ _
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

/-- There are exactly `|E₀|^m` elements in the fixed field for `m > 0`. -/
theorem card_gridExtension [IsAlgClosed K] {m : ℕ} (hm : m ≠ 0) :
    Nat.card (gridExtension E₀ K m) = Fintype.card E₀ ^ m := by
  classical
  let g := (Polynomial.X ^ (Fintype.card E₀ ^ m) - Polynomial.X : Polynomial E₀)
  have hne : g ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero E₀ hm Fintype.one_lt_card
  obtain ⟨p, hp, k, _, hcard⟩ := FiniteField.card' E₀
  let := hp
  have hdiv : p ∣ Fintype.card E₀ ^ m := by
    rw [hcard, ← pow_mul]
    exact dvd_pow_self _ (Nat.mul_ne_zero k.pos.ne' hm)
  have hroots : Fintype.card (g.rootSet K) = Fintype.card E₀ ^ m := by
    rw [Polynomial.card_rootSet_eq_natDegree (galois_poly_separable p _ hdiv)
      (IsAlgClosed.splits _)]
    exact FiniteField.X_pow_card_pow_sub_X_natDegree_eq E₀ hm Fintype.one_lt_card
  have hset : (↑(gridExtension E₀ K m) : Set K) = g.rootSet K := by
    ext x
    rw [SetLike.mem_coe, mem_gridExtension, Polynomial.mem_rootSet_of_ne hne]
    simp [g, sub_eq_zero]
  calc
    Nat.card (gridExtension E₀ K m) = Nat.card (g.rootSet K) := by
      change Nat.card (↑(gridExtension E₀ K m) : Set K) = _
      rw [hset]
    _ = _ := (Nat.card_eq_fintype_card).trans hroots

/-- A finite extension inside the ambient closure whose size exceeds the degree budget.
Its size increases by at most one factor of `|E₀|` beyond that budget. -/
theorem exists_gridExtension [IsAlgClosed K] (D : ℕ) :
    ∃ E : IntermediateField E₀ K, Finite E ∧
      D < Nat.card E ∧ Nat.card E ≤ Fintype.card E₀ * max D 1 := by
  let q := Fintype.card E₀
  let m := Nat.log q D + 1
  let E := gridExtension E₀ K m
  have hc : Nat.card E = q ^ m := card_gridExtension E₀ K (Nat.succ_ne_zero _)
  have hd : D < q ^ m := Nat.lt_pow_succ_log_self Fintype.one_lt_card D
  refine ⟨E, (Nat.card_pos_iff.mp (hc ▸ Nat.zero_lt_of_lt hd)).2, hc ▸ hd, ?_⟩
  rw [hc, show m = Nat.log q D + 1 from rfl, pow_succ', ← show Fintype.card E₀ = q from rfl]
  gcongr
  rcases D with _ | d
  · simp
  · exact (Nat.pow_log_le_self q (Nat.succ_ne_zero _)).trans (le_max_left ..)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueFourierEntry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open ResidueBox
open scoped BigOperators Classical

variable {σ ι E K : Type*} [Fintype σ] [Fintype ι] [Field E] [Field K]

private theorem gridHom_toLaurent (φ : E →+* K) (x : Option σ → Kˣ) :
    (gridHom φ x).comp toLaurent = MvPolynomial.eval₂Hom φ (fun i => (x i : K)) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [MvPolynomial.eval₂Hom_C]
    change gridHom φ x (AddMonoidAlgebra.mapDomain (polynomialExponents _) (.single 0 c)) = φ c
    simp [gridHom, gridCharacter, monomialValue]
  · intro k
    rw [MvPolynomial.eval₂Hom_X']
    change gridHom φ x (AddMonoidAlgebra.mapDomain (polynomialExponents _)
      (.single (Finsupp.single k 1) 1)) = (x k : K)
    simp only [AddMonoidAlgebra.mapDomain_single, gridHom, AddMonoidAlgebra.liftNCRingHom_single,
      map_one, one_mul, gridCharacter, MonoidHom.coe_mk, OneHom.coe_mk, monomialValue,
      polynomialExponents, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toAdd_ofAdd]
    rw [Finset.prod_eq_single k]
    · simp
    · intro j _ hj
      simp [Finsupp.single_eq_of_ne hj]
    · simp

/-- Evaluation of the source product by evaluating its chart factors separately. -/
theorem gridValue_source_product (φ : E →+* K) (x : Option σ → Kˣ) (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (e : Exponent σ) (b : E) :
    gridValue φ (AddMonoidAlgebra.single e b * equationProduct q g).coeff x =
      (φ b * monomialValue x e) * ∏ k, (MvPolynomial.eval₂ φ (fun i => (x i : K)) (g k)) ^
        (q - 1) := by
  change gridHom φ x (AddMonoidAlgebra.single e b * toLaurent (∏ k, g k ^ (q - 1))) = _
  rw [map_mul, ← RingHom.comp_apply, gridHom_toLaurent, map_prod]
  simp only [map_pow, gridHom, AddMonoidAlgebra.liftNCRingHom_single, gridCharacter,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rfl

variable [Fintype K]

/-- The actual §10.2 coefficient reader. The tests use the identity as inverse Frobenius
when the extraction power is a power of the coefficient-field cardinality. -/
theorem entry_on_grid (φ : E →+* K) (q : ℕ) (hq : 0 < q) (g : ι → MvPolynomial (Option σ) E)
    (a b : E) (e μ k : Exponent σ)
    (hwidth : (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ) :
    let j := sourceIndex q (k - μ)
    let width := (q - 1) * ∑ t, (g t).totalDegree
    φ ((rowPolynomial q hq g (RingHom.id E) a b e μ).coeff k) =
      if inShiftedBox e j width then
        φ a * (((Fintype.card Kˣ : K) ^ Fintype.card (Option σ))⁻¹ *
          ∑ x : Option σ → Kˣ, ((φ b * monomialValue x e) *
            ∏ t, (MvPolynomial.eval₂ φ (fun i => (x i : K)) (g t)) ^ (q - 1)) *
            monomialValue x (-j))
      else 0 := by
  classical
  dsimp only
  let V := AddMonoidAlgebra.single e b * equationProduct q g
  let j := sourceIndex q (k - μ)
  let w := (q - 1) * ∑ t, (g t).totalDegree
  have bounds (s : Exponent σ) (hs : s ∈ V.coeff.support) : inShiftedBox e s w := by
    obtain ⟨f, hf, h⟩ := before_extraction_bounds q g (.single e b) hs
    have : f = e := Finset.mem_singleton.mp (Finsupp.support_single_subset hf)
    rw [this] at h
    exact h
  rw [rowPolynomial_coeff, RingHom.id_apply, map_mul]
  change φ a * φ (V.coeff j) = if inShiftedBox e j w then _ else 0
  by_cases hj : inShiftedBox e j w
  · rw [ite_eq_left hj, coefficient_on_box φ V.coeff j e w hwidth hj bounds]
    simp_rw [V, gridValue_source_product]
    congr 2
    apply Finset.sum_congr (Finset.ext fun _ => by simp)
    intro x _
    rfl
  · have hzero : V.coeff j = 0 :=
      Finsupp.notMem_support_iff.mp fun h => hj (bounds j h)
    rw [ite_eq_right hj, hzero, map_zero, mul_zero]

/-- A single interpolation field inside the algebraic closure works for all translated boxes
of width at most the requested width. Its cardinality has a multiplicative upper bound. -/
theorem exists_interpolation_field (E : Type*) [Field E] [Fintype E] (width : ℕ) :
    ∃ K : IntermediateField E (AlgebraicClosure E), Finite K ∧
      width < Nat.card Kˣ ∧ Nat.card K ≤ Fintype.card E * (width + 1) := by
  obtain ⟨K, hfinite, hlarge, hsmall⟩ :=
    Branch.exists_gridExtension E (AlgebraicClosure E) (width + 1)
  refine ⟨K, hfinite, ?_, ?_⟩
  · rw [Nat.card_units]
    omega
  · simpa only [max_eq_left (Nat.le_add_left 1 width)] using hsmall

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueFourierCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open ResidueBox
open scoped BigOperators Classical

variable {ι σ E K : Type*} [Fintype ι] [Fintype σ] [Field E] [Field K] [Fintype K]

/-- The sum of the local field expressions is the embedded row coefficient. -/
theorem entry_eq_pathSum (φ : E →+* K) (q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (a b : E) (e μ k : Exponent σ)
    (hwidth : (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ) :
    φ ((rowPolynomial q hq g (RingHom.id E) a b e μ).coeff k) =
      ∑ x : Option σ → Kˣ, pathSummand φ q g a b e μ k x := by
  rw [entry_on_grid φ q hq g a b e μ k hwidth]
  by_cases h : inShiftedBox e (sourceIndex q (k - μ)) ((q - 1) * ∑ t, (g t).totalDegree)
  · simp only [pathSummand, h, ite_true, ← Finset.mul_sum, mul_assoc]
  · simp [pathSummand, h]

/-- The final word guess realizes an arbitrary prime-field element by Boolean outputs. -/
theorem count_prime_weight (p : ℕ) [Fact p.Prime] (v : ZMod p) :
    (∑ y : Fin (2 ^ Nat.clog 2 p), if y.val < v.val then (1 : ZMod p) else 0) = v := by
  rw [Finset.sum_boole, ← Fintype.card_subtype (fun y : Fin (2 ^ Nat.clog 2 p) => y.val < v.val),
    Fintype.card_fin_lt_of_le ((ZMod.val_lt v).le.trans (Nat.le_pow_clog (by decide) _)),
    ZMod.natCast_zmod_val]

omit [Fintype K] in
/-- Each base-field coordinate extends to a prime-field linear map on the grid field. -/
theorem exists_coordinate_extension (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) E] [Algebra (ZMod p) K] (φ : E →ₐ[ZMod p] K)
    (π : E →ₗ[ZMod p] ZMod p) :
    ∃ π' : K →ₗ[ZMod p] ZMod p, π'.comp φ.toLinearMap = π := by
  obtain ⟨r, hr⟩ := φ.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr φ.injective)
  refine ⟨π.comp r, ?_⟩
  rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResiduePackedGuess
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open Module ResidueBox
open scoped BigOperators Classical

variable {p d w : ℕ} [Fact p.Prime] {K E ι σ : Type*} [Field K] [Algebra (ZMod p) K]

private theorem unpack_pack (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w) (a : K) :
    unpackScalar B (packScalar B hw a) = a := by
  apply B.equivFun.injective
  simp [unpackScalar, packScalar]

private theorem pack_unpack (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w)
    (a : LimbWords d w) (h : ∀ j, (a j).val < p) :
    packScalar B hw (unpackScalar B a) = a := by
  funext j
  apply Fin.ext
  simp only [packScalar, unpackScalar, LinearEquiv.apply_symm_apply]
  exact ZMod.val_natCast_of_lt (h j)

private theorem valid_pack (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w) (a : Kˣ) :
    validLimbs p (packScalar B hw a.val) := by
  refine ⟨fun j => ZMod.val_lt _, ?_⟩
  by_contra! h
  apply a.ne_zero
  apply B.equivFun.injective
  funext j
  have := h j
  change (B.equivFun a.val j).val = 0 at this
  simpa using ((ZMod.val_eq_zero _).mp this)

/-- Summing over all packed word guesses is equivalent to summing over the multiplicative
grid. No bound or table indexed by the number of grid elements is involved. -/
theorem sum_packedValue [Fintype ι] [Fintype K] {R : Type*} [AddCommMonoid R]
    (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w) (f : (ι → Kˣ) → R) :
    ∑ a : ι → LimbWords d w, packedValue B f a = ∑ x : ι → Kˣ, f x := by
  let c : (ι → Kˣ) ↪ (ι → LimbWords d w) :=
    ⟨fun x i => packScalar B hw (x i), fun x y h => funext fun i => Units.ext <| by
      simpa only [unpack_pack] using congrArg (unpackScalar B) (congrFun h i)⟩
  have henc (x : ι → Kˣ) : packedValue B f (c x) = f x := by
    have h (i : ι) : validLimbs p (c x i) := valid_pack B hw (x i)
    rw [packedValue, dite_eq_left h]
    congr 1
    funext i
    apply Units.ext
    exact unpack_pack B hw (x i)
  calc
    _ = ∑ a ∈ Finset.univ.map c, packedValue B f a := by
      apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro a _ ha
      have hn : ¬∀ i, validLimbs p (a i) := by
        intro h
        apply ha
        refine Finset.mem_map.mpr ⟨fun i => Units.mk0 _ (unpack_ne_zero B _ (h i)), Finset.mem_univ _, ?_⟩
        funext i
        exact pack_unpack B hw (a i) (h i).1
      simp [packedValue, hn]
    _ = _ := by simp only [Finset.sum_map, henc]

/-- A concrete prime-field coordinate of a residue row is the count of successful
power-basis limb guesses and final threshold guesses. -/
theorem packed_entry_count [Fintype σ] [Fintype ι] [Field E] [Algebra (ZMod p) E] [Fintype K]
    (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w) (φ : E →ₐ[ZMod p] K)
    (π : E →ₗ[ZMod p] ZMod p) (π' : K →ₗ[ZMod p] ZMod p) (hπ : π'.comp φ.toLinearMap = π)
    (q : ℕ) (hq : 0 < q) (g : ι → MvPolynomial (Option σ) E)
    (a b : E) (e μ k : Exponent σ) (hwidth : (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ) :
    π ((rowPolynomial q hq g (RingHom.id E) a b e μ).coeff k) =
      ∑ u : Option σ → LimbWords d w, ∑ y : Fin (2 ^ Nat.clog 2 p),
        if y.val < (packedValue B (fun x => π' (pathSummand φ q g a b e μ k x)) u).val then 1 else 0 := by
  simp_rw [count_prime_weight]
  have hm := entry_eq_pathSum φ.toRingHom q hq g a b e μ k hwidth
  rw [← hπ, LinearMap.comp_apply]
  change π' (φ.toRingHom _) = _
  rw [hm, map_sum]
  convert! (sum_packedValue B hw (fun x => π' (pathSummand φ q g a b e μ k x))).symm using 1 <;>
    apply Finset.sum_congr (Finset.ext fun _ => by simp) <;> intros <;> rfl

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.Circuits
section

namespace OAI
namespace Computability
namespace VPVNP

variable {R S σ τ A B : Type*} {n : ℕ}

/-- Projecting a formal polynomial computed with `n` gates gives an `n`-gate circuit. -/
theorem Circuit.project_polynomial [CommRing R] (c : Circuit R σ n) (φ : Projection R σ τ) :
    (c.subst φ id).polynomial = φ.hom c.polynomial := by
  rw [Circuit.polynomial, Circuit.eval_subst, Circuit.polynomial, Circuit.eval_hom]
  congr 1 <;> funext i <;> simp [Projection.hom]

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.CircuitSize
section

namespace OAI
namespace Computability
namespace VPVNP

variable {R σ τ : Type*} [CommRing R]

theorem circuitSize_binOp_le (op : BinOp) (p q : MvPolynomial σ R) :
    circuitSize (op.apply p q) ≤ circuitSize p + circuitSize q + 1 := by
  obtain ⟨c, hc⟩ := circuitSize_spec p
  obtain ⟨d, hd⟩ := circuitSize_spec q
  simpa only [Circuit.polynomial_combine, hc, hd] using
    circuitSize_le_of_circuit (Circuit.combine op c d)

/-- Replacing variables by variables or constants preserves an upper bound
on the number of binary gates, regardless of the field constants used. -/
theorem circuitSize_projection_le (φ : Projection R σ τ) (p : MvPolynomial σ R) :
    circuitSize (φ.hom p) ≤ circuitSize p := by
  obtain ⟨c, hc⟩ := circuitSize_spec p
  simpa only [Circuit.project_polynomial, hc] using circuitSize_le_of_circuit (c.subst φ id)

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ModelInterpretedGate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Interpreted

open VPVNP

variable {R σ A : Type*} [Ring A] {n m : ℕ} (s : R → A) (x : σ → A)

/-- Scalars are free circuit inputs. -/
theorem hasWire_const (p : Program R σ n) (a : R) : HasWire s x p (s a) :=
  ⟨.const a, rfl⟩

/-- Appending a binary operation retains all old operands and produces its result. -/
theorem append_binary (p : Program R σ n) (op : BinOp) {a b : A}
    (ha : HasWire s x p a) (hb : HasWire s x p b) :
    ∃ q : Program R σ (n+1), Preserves s x p q ∧ HasWire s x q (op.apply a b) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  refine ⟨p.snoc op u v, ?_, .gate (Fin.last _), ?_⟩
  · rintro _ ⟨r, rfl⟩
    refine ⟨r.reindex Fin.castSucc, ?_⟩
    cases r <;> simp [Ref.reindex, Ref.read, Program.run]
  · simp [Ref.read, Program.run]

/-- Produce a finite sequence of operands at bounded cost per operand. Every operand is
available for all subsequent steps. -/
theorem extend_fin (p : Program R σ n) (k t : ℕ) (f : ℕ → A)
    (step : ∀ {m} (q : Program R σ m), Preserves s x p q → ∀ i < k,
      ∃ l ≤ m+t, ∃ r : Program R σ l, Preserves s x q r ∧ HasWire s x r (f i)) :
    ∃ l ≤ n+k*t, ∃ r : Program R σ l, Preserves s x p r ∧ ∀ i < k, HasWire s x r (f i) := by
  induction k with
  | zero => exact ⟨n, by simp, p, fun _ h => h, by simp⟩
  | succ k ih =>
    obtain ⟨l, hl, q, hpq, hq⟩ := ih (fun r h i hi => step r h i (by omega))
    obtain ⟨l', hl', r, hqr, hr⟩ := step q hpq k (by omega)
    refine ⟨l', ?_, r, fun g h => hqr g (hpq g h), ?_⟩
    · rw [Nat.succ_mul]
      omega
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact hqr _ (hq i h)
      · exact hr

/-- Accumulating a sum of products costs two gates per term and retains the input wires. -/
theorem append_sum_products {ι : Type*} (p : Program R σ n) (T : Finset ι)
    (hz : HasWire s x p 0) (a b : ι → A) (ha : ∀ i ∈ T, HasWire s x p (a i))
    (hb : ∀ i ∈ T, HasWire s x p (b i)) :
    ∃ l ≤ n + 2 * T.card, ∃ q : Program R σ l, Preserves s x p q ∧
      HasWire s x q (∑ i ∈ T, a i * b i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨n, by simp, p, fun _ h => h, by simpa using hz⟩
  | @insert i T hi ih =>
    obtain ⟨l, hl, q, hpq, hsum⟩ := ih
      (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    obtain ⟨r, hqr, hmul⟩ := append_binary s x q .mul
      (hpq _ (ha i (Finset.mem_insert_self ..))) (hpq _ (hb i (Finset.mem_insert_self ..)))
    obtain ⟨r', hrr', hplus⟩ := append_binary s x r .add hmul (hqr _ hsum)
    refine ⟨l + 1 + 1, ?_, r', fun f hf => hrr' f (hqr f (hpq f hf)), ?_⟩
    · rw [Finset.card_insert_of_notMem hi]
      omega
    · rw [Finset.sum_insert hi]
      exact hplus

end Interpreted

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchSlice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Finset

/-- The digit encoding is the exponent produced by Kronecker substitution. -/
theorem digitExponent_eq_sum {k b : ℕ} (ν : Fin k → ℕ) :
    digitExponent b ν = ∑ i, b ^ i.val * ν i := by
  induction k with
  | zero => simp [digitExponent]
  | succ k ih =>
    rw [digitExponent, List.ofFn_succ, Nat.ofDigits_cons, Fin.sum_univ_succ]
    rw [← digitExponent, ih, Finset.mul_sum]
    simp [pow_succ', mul_assoc]

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.GrammarLabels
section

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial ParseGrammar

variable {V H R : Type*} {n m : ℕ}

variable [Fintype V] [Fintype H]

/-- Substituting the scalar labels commutes with evaluation at each state. -/
theorem ParseGrammar.specialize_universalGrammar [CommRing R] (G : ParseGrammar R V H n)
    (d : Fin n) (h : H) :
    MvPolynomial.map G.specializeLabels ((universalGrammar V H n).eval d h) = G.eval d h := by
  symm
  apply G.eval_eq_of_recurrence
    (fun d h ↦ MvPolynomial.map G.specializeLabels ((universalGrammar V H n).eval d h))
  · intro d h hd
    rw [eval_terminal _ hd]
    simp [universalGrammar, specializeLabels, labelValue]
  · intro d h hd
    rw [eval_binary _ hd]
    simp [universalGrammar, specializeLabels, labelValue]

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.Model
section

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

/-- A gate bound on the minimum is equivalent to the full image-closure condition. -/
theorem borderSize_le_iff {σ F : Type*} [Field F] {d s : ℕ} {p : MvPolynomial σ F} :
    borderSize d p ≤ s ↔ BorderApprox d s p := by
  classical
  rw [borderSize, Nat.find_le_iff]
  exact ⟨fun ⟨_, hm, h⟩ => geometricApprox_mono h hm, fun h => ⟨s, le_rfl, h⟩⟩

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.PolynomialBounds
section

namespace OAI
namespace Computability
namespace VPVNP

namespace PolynomiallyBounded

variable {f g : ℕ → ℕ}

/-- An eventual upper estimate by a polynomially bounded function suffices. -/
theorem of_eventually_le (hg : PolynomiallyBounded g) (N : ℕ)
    (h : ∀ n ≥ N, f n ≤ g n) : PolynomiallyBounded f := by
  obtain ⟨A, d, M, hM⟩ := hg
  refine ⟨A, d, max N M, fun n hn => ?_⟩
  exact (h n ((le_max_left ..).trans hn)).trans (hM n ((le_max_right ..).trans hn))

theorem of_le (hg : PolynomiallyBounded g) (h : ∀ n, f n ≤ g n) : PolynomiallyBounded f :=
  hg.of_eventually_le 0 fun n _ => h n

theorem const (c : ℕ) : PolynomiallyBounded (fun _ => c) :=
  ⟨c, 0, 0, fun _ _ => by simp⟩

theorem id : PolynomiallyBounded (fun n => n) :=
  ⟨1, 1, 0, fun _ _ => by simp⟩

theorem add (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f n + g n) := by
  obtain ⟨A, a, N, hA⟩ := hf
  obtain ⟨B, b, M, hB⟩ := hg
  refine ⟨A + B, max a b, max 1 (max N M), fun n hn => ?_⟩
  have hn₁ : 1 ≤ n := (le_max_left ..).trans hn
  have hN : N ≤ n := (le_max_left ..).trans ((le_max_right ..).trans hn)
  have hM : M ≤ n := (le_max_right ..).trans ((le_max_right ..).trans hn)
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · exact (hA n hN).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn₁ (le_max_left ..)))
  · exact (hB n hM).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn₁ (le_max_right ..)))

theorem mul (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f n * g n) := by
  obtain ⟨A, a, N, hA⟩ := hf
  obtain ⟨B, b, M, hB⟩ := hg
  refine ⟨A * B, a + b, max N M, fun n hn => ?_⟩
  calc
    f n * g n ≤ (A * n ^ a) * (B * n ^ b) :=
      Nat.mul_le_mul (hA n ((le_max_left ..).trans hn)) (hB n ((le_max_right ..).trans hn))
    _ = (A * B) * n ^ (a + b) := by rw [pow_add]; ac_rfl

theorem pow (hf : PolynomiallyBounded f) (b : ℕ) :
    PolynomiallyBounded (fun n => f n ^ b) := by
  obtain ⟨A, a, N, hA⟩ := hf
  exact ⟨A ^ b, a * b, N, fun n hn =>
    by simpa only [mul_pow, pow_mul] using Nat.pow_le_pow_left (hA n hn) b⟩

/-- Absorb the finite initial segment of a bounded function into its leading constant. -/
theorem exists_global_bound (hf : PolynomiallyBounded f) :
    ∃ A d : ℕ, ∀ n, f n ≤ A * (n + 1) ^ d := by
  obtain ⟨A, d, N, hA⟩ := hf
  let B := ∑ i ∈ Finset.range N, f i
  refine ⟨A + B, d, fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact (hA n hn).trans (Nat.mul_le_mul (Nat.le_add_right ..)
      (Nat.pow_le_pow_left (Nat.le_succ _) d))
  · have hB : f n ≤ B := Finset.single_le_sum (fun i _ => Nat.zero_le (f i))
      (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))
    exact hB.trans ((Nat.le_add_left B A).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))))

end PolynomiallyBounded

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ModelGateExtension
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Homogenize

open VPVNP MvPolynomial

variable {R σ : Type*} [CommRing R] {n m : ℕ}

/-- Scalars are free circuit inputs. -/
theorem hasWire_const (p : Program R σ n) (a : R) : HasWire p (C a) :=
  ⟨.const a, rfl⟩

/-- Variables are free circuit inputs. -/
theorem hasWire_var (p : Program R σ n) (x : σ) : HasWire p (X x) :=
  ⟨.var x, rfl⟩

/-- Appending a binary operation retains all old operands and produces its result. -/
theorem append_binary (p : Program R σ n) (op : BinOp) {a b : MvPolynomial σ R}
    (ha : HasWire p a) (hb : HasWire p b) :
    ∃ q : Program R σ (n+1), Preserves p q ∧ HasWire q (op.apply a b) :=
  Interpreted.append_binary C X p op ha hb

/-- Produce a finite sequence of operands at bounded cost per operand. Every operand is
available for all subsequent steps. -/
theorem extend_fin (p : Program R σ n) (k t : ℕ) (f : ℕ → MvPolynomial σ R)
    (step : ∀ {m} (q : Program R σ m), Preserves p q → ∀ i < k,
      ∃ l ≤ m+t, ∃ r : Program R σ l, Preserves q r ∧ HasWire r (f i)) :
    ∃ l ≤ n+k*t, ∃ r : Program R σ l, Preserves p r ∧ ∀ i < k, HasWire r (f i) :=
  Interpreted.extend_fin C X p k t f step

end Homogenize

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryCircuitPower
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open VPVNP Homogenize MvPolynomial

/-- Evaluating the powering polynomial at the bits of an integer gives the specified power. -/
theorem binaryPower_testBit {R : Type*} [Ring R] (x : R) (w n : ℕ) (hn : n < 2 ^ w) :
    binaryPower x w (fun j => if n.testBit j.val then 1 else 0) = x ^ n := by
  induction w generalizing n with
  | zero =>
    have h : n = 0 := by simpa using hn
    simp [binaryPower, h]
  | succ w ih =>
    let m := n >>> 1
    have hm : m < 2^w := by
      rw [pow_succ] at hn
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hn
    have hbits : (fun (j : Fin (w+1)) => if n.testBit j.val then (1:R) else 0) ∘ Fin.succ =
        fun j => if m.testBit j.val then 1 else 0 := by
      funext j
      simp [m, Nat.testBit_shiftRight, Nat.add_comm]
    have h := n.bit_testBit_zero_shiftRight_one
    change Nat.bit (n.testBit 0) m = n at h
    rw [binaryPower, hbits, ih _ hm, ← pow_mul]
    cases hb : n.testBit 0 <;> simp [hb, Nat.bit, Nat.mul_comm] at h ⊢
    · rw [h]
    · rw [← pow_succ, h]

/-- Binary powering commutes with evaluating all input wires. -/
theorem map_binaryPower {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    (x : R) (w : ℕ) (b : Fin w → R) :
    φ (binaryPower x w b) = binaryPower (φ x) w (φ ∘ b) := by
  induction w with
  | zero => simp [binaryPower]
  | succ w ih => simp [binaryPower, ih, Function.comp_assoc]

variable {R σ : Type*} [CommRing R]

/-- The shared binary powering circuit needs five additional gates per exponent bit,
regardless of the cost of the original base and bit operands. -/
theorem binaryPower_wires {n : ℕ} (p : Program R σ n) (x : MvPolynomial σ R)
    (hx : HasWire p x) (w : ℕ) (b : Fin w → MvPolynomial σ R) (hb : ∀ i, HasWire p (b i)) :
    ∃ q : Program R σ (n+5*w), Preserves p q ∧ HasWire q (binaryPower x w b) := by
  induction w with
  | zero =>
    exact ⟨p, fun _ h => h, by simpa [binaryPower] using hasWire_const p 1⟩
  | succ w ih =>
    obtain ⟨q, hpq, hacc⟩ := ih (b ∘ Fin.succ) (fun i => hb _)
    obtain ⟨q₁, h₁, hs⟩ := append_binary q .mul hacc hacc
    obtain ⟨q₂, h₂, hd⟩ := append_binary q₁ .sub (h₁ _ (hpq _ hx)) (hasWire_const q₁ 1)
    obtain ⟨q₃, h₃, hm⟩ := append_binary q₂ .mul (h₂ _ (h₁ _ (hpq _ (hb 0)))) hd
    obtain ⟨q₄, h₄, ht⟩ := append_binary q₃ .add (hasWire_const q₃ 1) hm
    obtain ⟨q₅, h₅, hr⟩ := append_binary q₄ .mul (h₄ _ (h₃ _ (h₂ _ hs))) ht
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ⟨q₅, fun f hf => h₅ f (h₄ f (h₃ f (h₂ f (h₁ f (hpq f hf))))),
      by simpa [binaryPower, BinOp.apply, pow_two] using hr⟩

/-- A fixed exponent uses the bit constants in the same bounded circuit. -/
theorem circuitSize_power_le (x : MvPolynomial σ R) (n : ℕ) :
    circuitSize (x ^ n) ≤ circuitSize x + 5*n.size := by
  obtain ⟨c, hc⟩ := circuitSize_spec x
  have hx : HasWire c.program x := ⟨c.output, hc⟩
  let b (j : Fin n.size) : MvPolynomial σ R := if n.testBit j.val then 1 else 0
  obtain ⟨q, _, v, hv⟩ := binaryPower_wires c.program x hx n.size b (by
    intro i
    dsimp [b]
    split
    · simpa only [map_one] using hasWire_const c.program (1 : R)
    · simpa only [map_zero] using hasWire_const c.program (0 : R))
  refine circuitSize_le_iff.mpr ⟨_, le_rfl, ⟨q,v⟩, hv.trans ?_⟩
  exact binaryPower_testBit x n.size n (Nat.lt_size_self n)

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open VPVNP Homogenize ResidueBox MvPolynomial
open scoped BigOperators Classical

variable {σ ι E K : Type*} [Field E] [Field K] [Fintype K] [Fintype ι] [Fintype σ]

private theorem unit_inverse_power (x : Kˣ) : (x : K) ^ (Fintype.card Kˣ - 1) = (x : K)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, Nat.sub_add_cancel (Fintype.card_pos (α := Kˣ))]
  exact congrArg Units.val (pow_card_eq_one (x := x))

/-- One fixed polynomial gives the actual summand for every row, column, weight,
and grid tuple. Only valid query words need to encode the difference exponent. -/
theorem eval_entryPolynomial (φ : E →+* K) (q w : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (a b : E) (e μ k : Exponent σ) (x : Option σ → Kˣ) (bits : Option σ → Fin w → Bool)
    (valid : Bool) (hv : valid = true ↔
      inShiftedBox e (sourceIndex q (k-μ)) ((q-1) * ∑ t, (g t).totalDegree))
    (hbits : valid = true → ∀ i j, bits i j = ((sourceIndex q (k-μ) i - e i).toNat).testBit j.val)
    (hwidth : (q-1) * ∑ t, (g t).totalDegree < 2^w) :
    eval (entryAssignment x bits valid (φ a) (φ b)) (entryPolynomial φ q w g) =
      pathSummand φ q g a b e μ k x := by
  let j := sourceIndex q (k-μ)
  let z := entryAssignment x bits valid (φ a) (φ b)
  have hx : z ∘ Sum.inl = fun i => (x i : K) := rfl
  have bit_eval (i : Option σ) : (eval z ∘ (fun r : Fin w => X (Sum.inr (Sum.inl (i,r))))) =
      fun r => if bits i r then 1 else 0 := by
    funext r
    rw [Function.comp_apply, eval_X]
    rfl
  change eval z _ = _
  simp only [entryPolynomial, map_mul, map_prod, map_pow, eval_C, eval_X, eval_rename,
    ← eval₂_eq_eval_map, map_binaryPower, bit_eval]
  change _ * (if valid then 1 else 0) * φ a * φ b *
    (∏ t, eval₂ φ (z ∘ Sum.inl) (g t) ^ (q-1)) *
    (∏ i, binaryPower ((x i : K)^(Fintype.card Kˣ-1)) w (fun r => if bits i r then 1 else 0)) = _
  rw [hx]
  by_cases h : valid = true
  · have he := hv.mp h
    have hpow (i : Option σ) :
        binaryPower ((x i : K)^(Fintype.card Kˣ-1)) w (fun r => if bits i r then 1 else 0) =
        (x i : K) ^ ((e - j) i) := by
      let d := (j i - e i).toNat
      have hd : (d : ℤ) = j i - e i := Int.toNat_of_nonneg (sub_nonneg.mpr (he i).1)
      have hbound : d < 2^w := by
        have hh := (he i).2
        change j i ≤ _ at hh
        omega
      rw [unit_inverse_power, show (fun r : Fin w => if bits i r then (1 : K) else 0) =
        fun r => if d.testBit r.val then 1 else 0 from by simp only [d, j, hbits h],
        binaryPower_testBit _ _ d hbound, inv_pow, ← zpow_natCast, hd, ← zpow_neg]
      congr 1
      change -(j i - e i) = e i - j i
      omega
    simp only [hpow, h, ite_true, mul_one, pathSummand, he]
    have hm := monomialValue_mul_neg x e j
    change _ * _ * _ * _ * monomialValue x (e-j) =
      _ * (_ * monomialValue x e * _ * monomialValue x (-j))
    rw [← hm]
    ring
  · simp [h, pathSummand, mt hv.mpr h]

omit [Fintype K] in
private theorem size_product {τ J : Type*} (s : Finset J) (p : J → MvPolynomial τ K) (t : ℕ)
    (h : ∀ i ∈ s, circuitSize (p i) ≤ t) :
    circuitSize (∏ i ∈ s, p i) ≤ s.card*(t+1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (circuitSize_C (σ := τ) (1 : K)).le
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    have hs := ih fun j hj => h j (by simp [hj])
    have hh := h i (Finset.mem_insert_self ..)
    exact (circuitSize_binOp_le .mul ..).trans (by omega)

/-- Gate count for one circuit with all exponents, both scalar factors, and the
grid point as variable inputs. -/
theorem circuitSize_entryPolynomial (φ : E →+* K) (q w s : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (hg : ∀ t, circuitSize (g t) ≤ s) :
    circuitSize (entryPolynomial φ q w g) ≤ entryGateBudget
      (Fintype.card ι) (Fintype.card (Option σ)) s (q-1).size (Fintype.card Kˣ-1).size w := by
  let A := EntryInput σ w
  have gc (t : ι) : circuitSize ((rename (Sum.inl : Option σ → A) (map φ (g t)))^(q-1)) ≤
      s+5*(q-1).size := by
    apply (circuitSize_power_le ..).trans
    apply Nat.add_le_add_right
    rw [rename_eq_aeval]
    exact (circuitSize_projection_le (fun i => Sum.inl (Sum.inl i)) _).trans
      ((circuitSize_map_le φ _).trans (hg t))
  let gprod : MvPolynomial A K := ∏ t, (rename Sum.inl (map φ (g t))) ^ (q-1)
  have hgp : circuitSize gprod ≤ Fintype.card ι * (s+5*(q-1).size+1) :=
    size_product Finset.univ _ _ (fun i _ => gc i)
  let term (i : Option σ) : MvPolynomial A K := binaryPower (X (.inl i)^(Fintype.card Kˣ-1)) w
    fun r => X (.inr (.inl (i,r)))
  have tc (i : Option σ) : circuitSize (term i) ≤ 5*(Fintype.card Kˣ-1).size+5*w := by
    let y : MvPolynomial A K := X (.inl i)^(Fintype.card Kˣ-1)
    obtain ⟨c,hc⟩ := circuitSize_spec y
    have hy : HasWire c.program y := ⟨c.output,hc⟩
    obtain ⟨u, _, v, h⟩ := binaryPower_wires c.program y hy w
      (fun r => X (.inr (.inl (i,r)))) (fun _ => hasWire_var c.program _)
    have := circuitSize_le_iff.mpr ⟨_, le_rfl, ⟨u,v⟩, h⟩
    refine this.trans (Nat.add_le_add_right ?_ _)
    simpa only [circuitSize_X, Nat.zero_add] using
      circuitSize_power_le (X (.inl i) : MvPolynomial A K) (Fintype.card Kˣ-1)
  have htp : circuitSize (∏ i, term i) ≤
      Fintype.card (Option σ) * (5*(Fintype.card Kˣ-1).size+5*w+1) :=
    size_product Finset.univ term _ (fun i _ => tc i)
  have hm (f g : MvPolynomial A K) : circuitSize (f*g) ≤ circuitSize f+circuitSize g+1 :=
    circuitSize_binOp_le .mul _ _
  change circuitSize (C _ * X _ * X _ * X _ * gprod * ∏ i, term i) ≤ _
  calc
    _ ≤ circuitSize (C _ * X _ * X _ * X _) + circuitSize gprod + 1 +
        circuitSize (∏ i, term i) + 1 := (hm ..).trans (by gcongr; exact hm ..)
    _ ≤ 3 + circuitSize gprod + 1 + circuitSize (∏ i, term i) + 1 := by
      gcongr
      apply (hm ..).trans
      simp only [circuitSize_X, Nat.add_zero]
      have h₂ := hm (C (((Fintype.card Kˣ : K)^Fintype.card (Option σ))⁻¹) * X (.inr (.inr 0)))
          (X (.inr (.inr 1)))
      have h₁ := hm (C (((Fintype.card Kˣ : K)^Fintype.card (Option σ))⁻¹)) (X (.inr (.inr 0)))
      simp only [circuitSize_C, circuitSize_X, Nat.add_zero] at h₁ h₂
      omega
    _ ≤ _ := by unfold entryGateBudget; omega

/-- The circuit selected before the row, column, or grid tuple is known computes all
their summands within the same gate bound. -/
theorem exists_entryCircuit (φ : E →+* K) (q w s : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (hg : ∀ t, circuitSize (g t) ≤ s)
    (hwidth : (q-1) * ∑ t, (g t).totalDegree < 2^w) :
    ∃ n ≤ entryGateBudget (Fintype.card ι) (Fintype.card (Option σ)) s
        (q-1).size (Fintype.card Kˣ-1).size w, ∃ c : Circuit K (EntryInput σ w) n,
      ∀ (a b : E) (e μ k : Exponent σ) (x : Option σ → Kˣ) (bits : Option σ → Fin w → Bool)
        (valid : Bool),
        (valid = true ↔ inShiftedBox e (sourceIndex q (k-μ)) ((q-1)*∑ t, (g t).totalDegree)) →
        (valid = true → ∀ i j, bits i j = ((sourceIndex q (k-μ) i - e i).toNat).testBit j.val) →
        c.eval id (entryAssignment x bits valid (φ a) (φ b)) =
          pathSummand φ q g a b e μ k x := by
  obtain ⟨c, hc⟩ := circuitSize_spec (entryPolynomial φ q w g)
  refine ⟨_, circuitSize_entryPolynomial φ q w s g hg, c, ?_⟩
  intro a b e μ k x bits valid hv hb
  let z := entryAssignment x bits valid (φ a) (φ b)
  have he : eval z c.polynomial = c.eval id z := by
    rw [Circuit.polynomial, Circuit.eval_hom]
    congr 1 <;> funext i <;> simp
  rw [← he, hc]
  exact eval_entryPolynomial φ q w g a b e μ k x bits valid hv hb hwidth

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.LogBounds
section

namespace OAI
namespace Computability
namespace VPVNP

namespace PolynomiallyBounded

variable {f g : ℕ → ℕ}

theorem clog (hf : PolynomiallyBounded f) :
    PolynomiallyBounded (fun n => Nat.clog 2 (f n)) :=
  hf.of_le fun _ => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem clog_mul (hf : PolynomiallyBounded (fun n => Nat.clog 2 (f n)))
    (hg : PolynomiallyBounded (fun n => Nat.clog 2 (g n))) :
    PolynomiallyBounded (fun n => Nat.clog 2 (f n * g n)) := by
  refine (hf.add hg).of_le fun n => Nat.clog_le_of_le_pow ?_
  change f n * g n ≤ 2 ^ (Nat.clog 2 (f n) + Nat.clog 2 (g n))
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

theorem clog_add (hf : PolynomiallyBounded (fun n => Nat.clog 2 (f n)))
    (hg : PolynomiallyBounded (fun n => Nat.clog 2 (g n))) :
    PolynomiallyBounded (fun n => Nat.clog 2 (f n + g n)) := by
  refine ((hf.add hg).add (PolynomiallyBounded.const 1)).of_le fun n => Nat.clog_le_of_le_pow ?_
  let e := Nat.clog 2 (f n) + Nat.clog 2 (g n)
  have h₁ : f n ≤ 2 ^ e := (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have h₂ : g n ≤ 2 ^ e := (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  change f n + g n ≤ 2 ^ (e + 1)
  rw [pow_succ, Nat.mul_two]
  exact Nat.add_le_add h₁ h₂

end PolynomiallyBounded

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchSliceTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R : Type*} [CommRing R] {k h n : ℕ}

/-- Every stored scalar is exactly the formal-polynomial evaluation of the indicated state. -/
theorem tableRows_correct (G : ParseGrammar R (Fin k) (Fin h) n) (z : Fin k → R)
    (m : ℕ) (hm : m ≤ n) (l : Fin m) (i : Fin h) :
    (tableRows G z m hm)[l.val][i.val] =
      eval z (G.eval ⟨l.val, l.isLt.trans_le hm⟩ i) := by
  induction m generalizing i with
  | zero => exact l.elim0
  | succ m ih =>
    by_cases hl : l.val < m
    · rw [tableRows, Vector.getElem_push_lt hl]
      exact ih (by omega) ⟨l.val, hl⟩ i
    · obtain ⟨l, hlt⟩ := l
      have hval : l = m := Nat.eq_of_lt_succ_of_not_lt hlt hl
      subst l
      simp only [tableRows, Vector.getElem_push_eq, tableRow, Vector.getElem_ofFn]
      split
      next hz =>
        rw [G.eval_terminal hz]
        simp
      next hz =>
        rw [G.eval_binary hz]
        simp only [Fintype.sum_prod_type, map_sum, map_mul, eval_C]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u _ ↦
          Finset.sum_congr rfl fun v _ ↦ ?_
        exact congrArg₂ (· * ·) (congrArg (G.binary ⟨m, hm⟩ i j u v * ·)
          (ih (by omega) j u)) (ih (by omega) ⟨m - 1 - j.val, by omega⟩ v)

/-- Computing the weighted output through stored layers agrees with the coefficient sum
of the universal table specialized to the supplied grammar entries. -/
theorem tableRows_weighted (G : ParseGrammar R (Fin k) (Fin h) n)
    (b : ℕ) (a : R) (d : Fin n) (i : Fin h) :
    (tableRows G (fun j ↦ a ^ (b ^ j.val)) n le_rfl)[d.val][i.val] =
      ∑ ν ∈ ((universalGrammar (Fin k) (Fin h) n).eval d i).support,
        G.specializeLabels (((universalGrammar (Fin k) (Fin h) n).eval d i).coeff ν) *
        a ^ digitExponent b ν := by
  rw [tableRows_correct, ← G.specialize_universalGrammar, ← eval₂_eq_eval_map, eval₂_eq']
  simp only [digitExponent_eq_sum, ← pow_mul, Finset.prod_pow_eq_pow_sum]

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ModelHomogenizeGate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Homogenize

open VPVNP MvPolynomial

variable {R σ : Type*} [CommRing R] {n : ℕ}

/-- Accumulating a sum of products costs two gates per term and retains the input wires. -/
theorem append_sum_products {ι : Type*} (p : Program R σ n) (s : Finset ι)
    (a b : ι → MvPolynomial σ R) (ha : ∀ i ∈ s, HasWire p (a i))
    (hb : ∀ i ∈ s, HasWire p (b i)) :
    ∃ l ≤ n + 2 * s.card, ∃ q : Program R σ l, Preserves p q ∧
      HasWire q (∑ i ∈ s, a i * b i) :=
  Interpreted.append_sum_products C X p s (by simpa only [map_zero] using Interpreted.hasWire_const C X p 0) a b ha hb

end Homogenize

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryCircuitTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP Homogenize MvPolynomial
open scoped Classical

variable {K τ : Type*} [CommRing K] {k h n : ℕ}

private theorem append_triples {m : ℕ} {ι : Type*} (p : Program K τ m) (s : Finset ι)
    (a b c : ι → MvPolynomial τ K) (ha : ∀ i ∈ s, HasWire p (a i))
    (hb : ∀ i ∈ s, HasWire p (b i)) (hc : ∀ i ∈ s, HasWire p (c i)) :
    ∃ l ≤ m+3*s.card, ∃ r : Program K τ l, Preserves p r ∧
      HasWire r (∑ i ∈ s, a i*b i*c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨m, by simp, p, fun _ x => x, by simpa using hasWire_const p (0 : K)⟩
  | insert i s hi ih =>
    obtain ⟨l, hl, r, hr, hs⟩ := ih (fun j hj => ha j (by simp [hj]))
      (fun j hj => hb j (by simp [hj])) (fun j hj => hc j (by simp [hj]))
    obtain ⟨u, hu, hab⟩ := append_binary r .mul (hr _ (ha i (by simp))) (hr _ (hb i (by simp)))
    obtain ⟨v, hv, habc⟩ := append_binary u .mul hab (hu _ (hr _ (hc i (by simp))))
    obtain ⟨z, hz, hsum⟩ := append_binary v .add habc (hv _ (hu _ hs))
    refine ⟨l+1+1+1, ?_, z, fun f hf => hz f (hv f (hu f (hr f hf))), ?_⟩
    · rw [Finset.card_insert_of_notMem hi, Nat.mul_succ]
      omega
    · simpa [Finset.sum_insert hi, BinOp.apply] using hsum

/-- A joint circuit produces every weighted state at every degree, starting with
already available terminals, production weights and variable substitutions. -/
theorem weightedTable_wires {m : ℕ} (p : Program K τ m)
    (G : ParseGrammar (MvPolynomial τ K) (Fin k) (Fin h) n) (z : Fin k → MvPolynomial τ K)
    (hter : ∀ s i, HasWire p (G.terminal s i))
    (hbin : ∀ d s j u v, HasWire p (G.binary d s j u v)) (hz : ∀ i, HasWire p (z i)) :
    ∃ l ≤ m+tableGateBudget k h n, ∃ r : Program K τ l, Preserves p r ∧
      ∀ d s, HasWire r (eval z (G.eval d s)) := by
  let B := 2*k+3*(n*h*h)
  let value := fun d s => eval z (G.eval d s)
  have layers (v : ℕ) (hv : v ≤ n) : ∃ l ≤ m+v*h*B, ∃ r : Program K τ l, Preserves p r ∧
      ∀ (d : Fin n), d.val < v → ∀ s, HasWire r (value d s) := by
    induction v with
    | zero => exact ⟨m, by simp, p, fun _ hf => hf, fun _ hlt => (Nat.not_lt_zero _ hlt).elim⟩
    | succ v ih =>
      obtain ⟨l,hl,r,hr,hprev⟩ := ih (by omega)
      let d : Fin n := ⟨v,hv⟩
      let states (j : ℕ) : MvPolynomial τ K := if hj : j < h then value d ⟨j,hj⟩ else 0
      have one {t : ℕ} (u : Program K τ t) (hu : Preserves r u) (i : Fin h) :
          ∃ l' ≤ t+B, ∃ u' : Program K τ l', Preserves u u' ∧ HasWire u' (value d i) := by
        by_cases hd : d.val = 0
        · obtain ⟨l',hh,u',hu',hs⟩ := append_sum_products u Finset.univ (G.terminal i) z
            (fun j _ => hu _ (hr _ (hter i j))) (fun j _ => hu _ (hr _ (hz j)))
          refine ⟨l', ?_, u', hu', ?_⟩
          · simp only [Finset.card_univ, Fintype.card_fin] at hh
            dsimp [B]
            omega
          · simpa only [value, G.eval_terminal hd, map_sum, map_mul, eval_C, eval_X] using hs
        · let I := Fin d.val × Fin h × Fin h
          obtain ⟨l',hh,u',hu',hs⟩ := append_triples u (Finset.univ : Finset I)
            (fun (j,a,b) => G.binary d i j a b)
            (fun (j,a,_) => value (ParseGrammar.leftDegree d j) a)
            (fun (j,_,b) => value (ParseGrammar.rightDegree d j) b)
            (fun (j,a,b) _ => hu _ (hr _ (hbin d i j a b)))
            (fun (j,a,_) _ => hu _ (hprev _ (ParseGrammar.leftDegree_lt d j) a))
            (fun (j,_,b) _ => hu _ (hprev _ (ParseGrammar.rightDegree_lt d j) b))
          refine ⟨l', ?_, u', hu', ?_⟩
          · simp only [I, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hh
            dsimp [B]
            have hle : d.val*(h*h) ≤ n*h*h := by rw [Nat.mul_assoc]; gcongr; exact d.isLt.le
            omega
          · simpa only [I, value, G.eval_binary hd, map_sum, map_mul, eval_C,
              Fintype.sum_prod_type] using hs
      obtain ⟨t, ht, u, hu, hs⟩ := extend_fin r h B states (by
        intro t u hu j hj
        simpa [states, hj] using one u hu ⟨j,hj⟩)
      refine ⟨t, ?_, u, fun f hf => hu f (hr f hf), ?_⟩
      · rw [Nat.succ_mul, Nat.add_mul]
        omega
      · intro d' hd' s
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd') with hx | hx
        · exact hu _ (hprev d' hx s)
        · have heq : d' = d := Fin.ext hx
          subst d'
          simpa [states, s.isLt] using hs s.val s.isLt
  obtain ⟨l,hl,r,hr,hs⟩ := layers n le_rfl
  exact ⟨l,hl,r,hr,fun d => hs d d.isLt⟩

/-- Scalar input weights can be precomputed in the chart advice; an ordinary
straight-line circuit evaluates the whole table at polynomial gate cost. -/
theorem circuitSize_weightedTable (label : GrammarLabel (Fin k) (Fin h) n → τ)
    (z : Fin k → K) (d : Fin n) (s : Fin h) :
    circuitSize (weightedTable k h n label z d s) ≤ tableGateBudget k h n := by
  let p := (Program.nil : Program K τ 0)
  let G : ParseGrammar (MvPolynomial τ K) (Fin k) (Fin h) n :=
    ⟨fun a i => X (label (.inl (a,i))), fun j a b u v => X (label (.inr ⟨j,a,b,u,v⟩))⟩
  obtain ⟨l, hl, r, _, hs⟩ := weightedTable_wires p G (C ∘ z)
    (fun _ _ => hasWire_var p _) (fun _ _ _ _ _ => hasWire_var p _) (fun _ => hasWire_const p _)
  obtain ⟨v, hv⟩ := hs d s
  exact circuitSize_le_iff.mpr ⟨l, by simpa using hl, ⟨r,v⟩, hv⟩

/-- The same shared table is the weighted sum of the original integral coordinate
polynomials, after renumbering the parameter variables and changing scalars. -/
theorem weightedTable_eq_coordinateSum (label : GrammarLabel (Fin k) (Fin h) n → τ)
    (base : ℕ) (a : K) (d : Fin n) (s : Fin h) :
    let P := (universalGrammar (Fin k) (Fin h) n).eval d s
    weightedTable k h n label (fun i => a^(base^i.val)) d s =
      ∑ ν ∈ P.support, rename label (map (Int.castRingHom K) (P.coeff ν)) *
        C (a^(digitExponent base ν)) := by
  let G : ParseGrammar (MvPolynomial τ K) (Fin k) (Fin h) n :=
    ⟨fun i j => X (label (.inl (i,j))), fun j i b u v => X (label (.inr ⟨j,i,b,u,v⟩))⟩
  have hs : G.specializeLabels =
      (rename label).toRingHom.comp (map (Int.castRingHom K)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ParseGrammar.specializeLabels]
    · intro i
      rcases i with ⟨i,j⟩ | ⟨d,i,j,u,v⟩ <;> simp [ParseGrammar.specializeLabels,
        ParseGrammar.labelValue, G]
  have htable := tableRows_weighted G base (C a) d s
  rw [tableRows_correct] at htable
  simpa only [weightedTable, Function.comp_def, map_pow,
    hs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using htable

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchRationalSubstitution
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {I σ K : Type*} [Field K]

/-- The cleared numerator evaluates to the original expression multiplied by the
specified denominator power. This identity needs no division. -/
theorem eval_clearedSubstitution {L : Type*} [CommRing L] [Algebra K L]
    (x : σ → L) (g : I → L) (den : MvPolynomial σ K) (num : I → MvPolynomial σ K)
    (hg : ∀ i, g i * aeval x den = aeval x (num i)) {e : ℕ}
    (p : MvPolynomial I K) (hp : p.totalDegree ≤ e) :
    aeval x (clearedSubstitution den num e p) = aeval g p * (aeval x den)^e := by
  classical
  conv_rhs => lhs; rw [p.as_sum, map_sum]
  simp only [clearedSubstitution, map_sum, map_mul, map_pow, aeval_C, aeval_monomial, Finsupp.prod,
    map_prod, ← hg, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  change _ * (_ * (aeval x den)^a.degree) * (aeval x den)^(e-a.degree) = _ * _ * (aeval x den)^e
  have he : a.degree ≤ e := (le_totalDegree ha).trans hp
  rw [mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_of_le he, mul_assoc]

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.HittingSetHasseCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace HittingSet

open MvPolynomial VPVNP
open scoped Classical

variable {K σ : Type*} [Field K]

/-- Summing finitely many circuit outputs costs at most one addition per summand. -/
theorem circuitSize_finsetSum_le {ι : Type*} (S : Finset ι) (f : ι → MvPolynomial σ K)
    (T : ℕ) (h : ∀ i ∈ S, circuitSize (f i) ≤ T) :
    circuitSize (∑ i ∈ S, f i) ≤ S.card * (T+1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (circuitSize_C (σ := σ) (0 : K)).le
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    exact (circuitSize_binOp_le .add (f i) _).trans (by
      have h1 := h i (Finset.mem_insert_self ..)
      have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      omega)

end HittingSet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open ResiduePins ResidueBox VPVNP.RAMSerialization VPVNP.BurstRAM
open scoped Classical

variable {h β H w : ℕ}

/-- The box codec accepts exactly when its decoded words pass the component range checks. -/
theorem boxPinCodec_decode_isSome_iff (hβ : β ≤ 2^w) (hH : 2*H < 2^w)
    (b : Fin ((h+2)*w) → Bool) :
    ((boxPinCodec h hβ hH).decode b).isSome = true ↔ within β H ((arrayBits (h+2) w).symm b) := by
  simp only [boxPinCodec]
  split_ifs <;> simp_all

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchGraphBadLocus
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {I K : Type*} [Field K] {m d e : ℕ}

/-- Evaluation at the generic parameters is the fraction-field inclusion. -/
theorem eval_affineParameter (p : MvPolynomial (Fin m) K) :
    aeval (affineParameter m K) p = algebraMap _ (ParameterField (Fin m) K) p := by
  let inc := IsScalarTower.toAlgHom K (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  have h : aeval (affineParameter m K) = inc := by ext j; simp [inc, affineParameter]
  exact AlgHom.congr_fun h p

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryFieldTranscript
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryField

open ExactQuantumFactoring VPVNP
namespace Transcript

/-- The designated output bit agrees on every assignment. -/
theorem circuit_eval {n m : ℕ} (N : BooleanNetwork n m) (i : Fin m) (x : Fin n → Bool) :
    (circuit N i).eval x = N.eval x i := (translate N.net).correct x _

end Transcript
end ResidueEntryField

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveBoxPole
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Residue ResidueBox ResiduePins Residue.JetRing Module

/-- The first extraction power used by the residue matrices takes at most the
sum of the bit bounds for the field, the parameter degree and all coordinate degrees. -/
theorem pin_power_bit_bound {q k D C h a b c : ℕ} (hk : k ≤ 2 ^ a) (hD : D ≤ 2 ^ b)
    (hC : C ≤ 2 ^ c) (hq : q ≤ k * max (D * C ^ h) 1) :
    Nat.clog 2 q ≤ a + b + c * h := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.add_assoc, pow_add, pow_add, pow_mul]
  refine hq.trans (Nat.mul_le_mul hk (max_le ?_ ?_))
  · exact Nat.mul_le_mul hD (Nat.pow_le_pow_left hC _)
  · exact Nat.one_le_iff_ne_zero.mpr (by positivity)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchPoleRatioEliminant
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- A polynomial exponent bounds the value-degree cutoff when the input degree has
at most `b+1` bits. The extra variable is the inverse of the denominator. -/
theorem ratioEliminant_width_le {h d b : ℕ} (hd : d ≤ 2 ^ b) :
    eliminantWidth (h+1) (d+1) ≤ 2 ^ (((b+2) * (4*(h+3)) + 2) * (h+1)) := by
  let k := 4 * (h+3)
  have h₁ : d+1 ≤ 2 ^ (b+1) := by rw [pow_succ]; have := Nat.two_pow_pos b; omega
  have h₂ : 2*(d+1) ≤ 2 ^ (b+2) := by rw [pow_succ' 2 (b+1)]; omega
  have hm : (2*(d+1))^k ≤ 2 ^ ((b+2)*k) := by
    rw [pow_mul 2 (b+2) k]
    exact Nat.pow_le_pow_left h₂ _
  have hn : d+1 ≤ 2 ^ ((b+2)*k) := by
    have hpos : 1 ≤ k := by dsimp [k]; omega
    exact h₁.trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hpos]))
  have hbase : (2*(d+1))^k + (d+1) + 1 ≤ 2 ^ ((b+2)*k + 2) := by
    rw [pow_add]
    have := Nat.two_pow_pos ((b+2)*k)
    omega
  rw [pow_mul]
  exact Nat.pow_le_pow_left hbase _

/-- The parameter-degree cutoff also has polynomial bit length, including the input
parameter degree factor in the Macaulay determinant. -/
theorem ratioEliminant_parameterDegree_le {h d e b : ℕ} (hd : d ≤ 2 ^ b) (he : e ≤ 2 ^ b) :
    eliminantWidth (h+1) (d+1) * e ≤ 2 ^ ((((b+2) * (4*(h+3)) + 2) * (h+1)) + b) := by
  rw [pow_add]
  exact Nat.mul_le_mul (ratioEliminant_width_le hd) he

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchWeightedGraph
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I J K : Type*} [Field K] [Fintype J]

variable {ι : Type*} {h : ℕ} [Fintype ι]

omit [Fintype ι] in
/-- All fiber residuals are affine-linear, so no output degree is incurred in the
incidence algebra before composing with the parametrization. -/
theorem fiberResiduals_degree (c : ι → K) (s : Finset (Fin (h+1))) (a : Fin (h+1) → K)
    (j : ι ⊕ s) : (fiberResiduals c s a j).totalDegree ≤ 1 := by
  cases j with
  | inl j => exact (totalDegree_sub_C_le ..).trans (totalDegree_X _).le
  | inr i => exact (totalDegree_sub_C_le ..).trans (totalDegree_X _).le

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchFiniteCuts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.SliceGeometry

variable {E₀ K I : Type*} [Field E₀] [Fintype E₀] [Field K] [IsAlgClosed K] [Algebra E₀ K]
  [Fintype I] {h : ℕ}

/-- Every actual weighted row is affine in the graph coordinates. -/
theorem graphSliceRow_degree {E : Type*} [Field E] (c : I → E) (s : Finset (Fin (h+1)))
    (p : Fin (h+1) → E) (e : I → ℕ) (B : ℕ) (a : E) :
    (graphSliceRow c s p e B a).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro j _
  simpa only [totalDegree_C, add_zero] using
    (totalDegree_mul (fiberResiduals c s p j) (C (a ^ residualExponent e B s j))).trans
      (Nat.add_le_add_right (fiberResiduals_degree c s p j) _)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchParseFamily
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP ParseTable BranchSpecialization

/-- A nonempty variable set supplies a terminal label and a nonempty parameter chart. -/
theorem parameterCount_pos {v : ℕ} (hv : 0 < v) (k s : ℕ) : 0 < parameterCount v k s := by
  let : Nonempty (GrammarLabel (Fin v) (State (Fin v) s) (k+1)) := ⟨Sum.inl (0,⟨0,hv⟩)⟩
  exact Fintype.card_pos

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchWeightedAffineEquation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I E R : Type*} [Field E] [Field R] [Fintype I] {m : ℕ}

omit [Fintype I] in
private theorem affineSlice_generic (Y : I → MvPolynomial (Fin m) E) (k : Option (Fin m))
    (r : MvPolynomial (Option (Fin m) ⊕ I) E) (hd : r.totalDegree ≤ 1) :
    algebraMap _ (ParameterField (Fin m) E) (affineSlice Y k r) =
      aeval (graphValues Y k) r * algebraMap _ _ (affineChartDen (K := E) k) := by
  let inc := algebraMap (MvPolynomial (Fin m) E) (ParameterField (Fin m) E)
  have hu (j : Option (Fin m)) : inc (affineChartDen j) = homogeneousParameters (Fin m) E j := by
    cases j <;> simp [inc, affineChartDen, homogeneousParameters]
  have hn : inc (affineChartDen k) ≠ 0 := by
    apply (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr
    cases k <;> simp [affineChartDen]
  have he (j) : graphValues Y k j * inc (affineChartDen k) = inc (affineGraphNums Y k j) := by
    cases j with
    | inl l =>
      change _ / _ * inc (affineChartDen k) = inc (affineChartDen l)
      rw [← hu, ← hu, div_mul_cancel₀ _ hn]
    | inr i =>
      change inc (eval₂Hom C Y (X i)) * _ = inc (Y i * _)
      rw [eval₂Hom_X', map_mul]
  rw [← eval_affineParameter, affineSlice, eval_clearedSubstitution _ (graphValues Y k) _ _
    (fun i => by simpa only [eval_affineParameter] using he i) _ hd, pow_one, eval_affineParameter]

/-- An equality of formal polynomials gives the compact affine numerator of the actual
weighted graph slice. In particular it holds at all points off and on the chart boundary. -/
theorem affineSlice_weighted (Y : I → MvPolynomial (Fin m) E) (k : Option (Fin m))
    (c : I → E) (s : Finset (Fin (m+1))) (p : Fin (m+1) → E)
    (e : I → ℕ) (B : ℕ) (a : E) :
    affineSlice Y k (graphSliceRow c s p e B a) =
      affineChartDen k * ((∑ i, Y i * C (a^e i)) - C (weightedOffset c s p e B a)) +
      ∑ j : s, affineChartDen ((_root_.finSuccEquiv m) j.val) * C (a^(residualExponent e B s (.inr j))) := by
  classical
  let inc := algebraMap (MvPolynomial (Fin m) E) (ParameterField (Fin m) E)
  let emb := algebraMap E (ParameterField (Fin m) E)
  let den := affineChartDen (K := E) k
  have hconst (u) : inc (C u) = emb u := (IsScalarTower.algebraMap_apply E (MvPolynomial (Fin m) E) _ u).symm
  have ho (i : I) : graphValues Y k (.inr i) = inc (Y i) := by
    change inc (eval₂Hom C Y (X i)) = _
    rw [eval₂Hom_X']
  have hu (j : Option (Fin m)) : inc (affineChartDen j) = homogeneousParameters (Fin m) E j := by
    cases j <;> simp [inc, affineChartDen, homogeneousParameters]
  have hn : inc den ≠ 0 := by
    apply (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr
    cases k <;> simp [den, affineChartDen]
  have hp (l : Option (Fin m)) : graphValues Y k (.inl l) * inc den = inc (affineChartDen l) := by
    change _ / _ * inc den = _
    rw [← hu, ← hu, div_mul_cancel₀ _ hn]
  apply IsFractionRing.injective (MvPolynomial (Fin m) E) (ParameterField (Fin m) E)
  change inc _ = inc _
  rw [show inc (affineSlice Y k (graphSliceRow c s p e B a)) =
    aeval (graphValues Y k) (graphSliceRow c s p e B a) * inc den from
      affineSlice_generic Y k _ (graphSliceRow_degree ..)]
  simp only [graphSliceRow, map_sum, map_mul, aeval_C, Fintype.sum_sum_type, fiberResiduals, Sum.elim_inl,
    Sum.elim_inr, map_sub, aeval_X, ho, weightedOffset, hconst, map_add, add_mul, Finset.sum_mul,
    mul_sub, Finset.mul_sum, residualExponent, mul_add]
  have hrow (j : s) (u : ParameterField (Fin m) E) :
      graphValues Y k (.inl ((_root_.finSuccEquiv m) j.val)) * u * inc den =
        inc (affineChartDen ((_root_.finSuccEquiv m) j.val)) * u := by
    rw [mul_right_comm, hp]
  simp only [sub_mul, Finset.sum_sub_distrib, hrow]
  dsimp only [den, emb]
  ring_nf
  have ht (i : I) : inc (Y i) * algebraMap E (ParameterField (Fin m) E) (a^e i) * inc (affineChartDen k) =
      inc (affineChartDen k) * inc (Y i) * algebraMap E (ParameterField (Fin m) E) (a^e i) := by ring
  simp_rw [ht]
  ring

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveBoxOrder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Residue ResidueBox ResiduePins Residue.JetRing Module

/-- The first admissible cardinality power has a polynomial binary-length bound
in the field-cardinality bits, input-degree bits, and number of coordinates. -/
theorem chart_box_pin_power_bits {q k h H S a b : ℕ} (hk : k ≤ 2 ^ a)
    (hd : boxEliminantInputDegree h H S ≤ 2 ^ b)
    (hq : q ≤ k * max (chartBoxPoleBudget h H S) 1) :
    let c := ((b+2) * (4*(h+3)) + 2) * (h+1)
    Nat.clog 2 q ≤ a + (c+b) + c*h := by
  let d := boxEliminantInputDegree h H S
  exact pin_power_bit_bound hk (ratioEliminant_parameterDegree_le (h := h) (d := d) hd hd)
    (ratioEliminant_width_le (h := h) hd) hq

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryField
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryField

open ExactQuantumFactoring BooleanNetwork BitArithmetic
open scoped BigOperators

variable {n d w p : ℕ}

variable [Fact p.Prime]

variable {K : Type*} [Field K] [Algebra (ZMod p) K]

/-- The projection circuit computes the true prime-field coordinate. -/
theorem linearLimb_value (hp : p < 2^w) (B : Module.Basis (Fin d) (ZMod p) K)
    (π : K →ₗ[ZMod p] ZMod p) (a : K) (x : Fin (d*w) → Bool) (hx : Represents B x a) :
    value ((linearLimb B π).eval x) = (π a).val := by
  have h : (∑ i, B.coord i a * π (B i)) = π a := by
    conv_rhs => rw [← B.sum_repr a]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  rw [← h]
  apply sumLimbs_value hp
  intro i
  exact times_value hp _ _ _ _ _ (hx i) (literal_value _ _ ((ZMod.val_lt _).trans hp))

/-- Gate count of a supplied linear projection. -/
theorem linearLimb_count (B : Module.Basis (Fin d) (ZMod p) K) (π : K →ₗ[ZMod p] ZMod p) :
    (linearLimb (w := w) B π).net.count ≤ w + d*(w + limbCost w + limbCost w) := by
  apply sumLimbs_count
  intro i
  simpa only [blockNet_count, zero_add, literal_count] using
    times_count (p := p) (blockNet d w i) (literal (d*w) w (π (B i)).val)

end ResidueEntryField

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryFieldProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryField

open ExactQuantumFactoring BooleanNetwork BitArithmetic VPVNP

variable {p s d w k : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]

/-- The simulation produces the canonical binary limbs of the evaluated field expression. -/
theorem compile_value (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K (Fin s) k) (x : Fin (s*(d*w)) → Bool) (f : Fin s → K)
    (h : ∀ i, Represents B (block x i) (f i)) :
    Represents B ((compile B hp C).eval x) (C.eval id f) := by
  rw [compile, eval_comp]
  exact readNet_value _ hp _ _ _ h

/-- The arithmetic DAG may reuse gates without increasing the linear factor in its size. -/
theorem compile_count (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K (Fin s) k) :
    (compile B hp C).net.count ≤ k*stepCost d w + d*w*w := by
  rw [compile, count_comp]
  exact Nat.add_le_add (bank B hp C.program).cost (readNet_count _ _)

end ResidueEntryField

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryFieldGuess
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryField

open ExactQuantumFactoring BitArithmetic BooleanNetwork
open ResidueFourier

variable {d w n p b : ℕ}

/-- The numerical value of the specified limb in the binary guess. -/
theorem limbWords_val (x : Fin (d*w) → Bool) (i : Fin d) :
    (limbWords d w x i).val = value (block x i) := rfl

/-- Acceptance by the Boolean range check is exactly the paper's multiplicative-grid condition. -/
theorem validGuess_eval (hp : p < 2^w) (x : Fin (d*w) → Bool) :
    (validGuess d w p).eval x 0 = true ↔ validLimbs p (limbWords d w x) := by
  simp only [validGuess, eval_band, Bool.and_eq_true, all_eval, any_eval,
    List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, exists_exists_eq_and,
    wordLt_eval, decide_eq_true_eq, literal, wordConstant_eval, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hp, Nat.zero_mod, blockNet_eval, validLimbs, limbWords_val, value,
    Nat.pos_iff_ne_zero]

/-- Bit complexity of the validity test, linear in the limb count and the limb width. -/
theorem validGuess_count (d w p : ℕ) :
    (validGuess d w p).net.count ≤ d*(49*w+9) + d*(49*w+12) + 3 := by
  let f := fun i => wordLt (blockNet d w i) (literal _ _ p)
  let g := fun i => wordLt (literal _ _ 0) (blockNet d w i)
  have h (i : Fin d) : (f i).net.count ≤ 49*w+8 := by
    have h := wordLt_count (blockNet d w i) (literal _ _ p)
    rw [blockNet_count, literal, wordConstant_count] at h
    exact h.trans (by omega)
  have h' (i : Fin d) : (g i).net.count ≤ 49*w+8 := by
    have h := wordLt_count (literal _ _ 0) (blockNet d w i)
    rw [blockNet_count, literal, wordConstant_count] at h
    exact h.trans (by omega)
  have ha := all_count (List.ofFn f) (c := 49*w+8) (by
    intro c hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact h i)
  have hb := any_count (List.ofFn g) (c := 49*w+8) (by
    intro c hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact h' i)
  rw [List.length_ofFn] at ha hb
  change ((all (List.ofFn f)).band (any (List.ofFn g))).net.count ≤ _
  rw [count_band]
  norm_num [Nat.add_assoc] at ha hb
  omega

/-- A guess accepted by the range check is the canonical encoding of the unpacked field element. -/
theorem represents_unpack [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
    (B : Module.Basis (Fin d) (ZMod p) K) (x : Fin (d*w) → Bool)
    (h : validLimbs p (limbWords d w x)) :
    Represents B x (unpackScalar B (limbWords d w x)) := by
  intro i
  rw [← limbWords_val]
  change _ = (B.equivFun (B.equivFun.symm _) i).val
  rw [LinearEquiv.apply_symm_apply, ZMod.val_natCast_of_lt (h.1 i)]

/-- The threshold circuit returns one exactly on guesses strictly below the representative. -/
theorem threshold_eval (hb : b ≤ w) (y : BooleanNetwork n b) (coord : BooleanNetwork n w)
    (x : Fin n → Bool) (v : ZMod p) (h : value (coord.eval x) = v.val) :
    (threshold y coord).eval x 0 = true ↔ value (y.eval x) < v.val := by
  rw [threshold, wordLt_eval, decide_eq_true_eq, eval_comp, resizeWord_toNat hb, ← h]
  rfl

/-- Cost of the threshold test above the two supplied input circuits. -/
theorem threshold_count (y : BooleanNetwork n b) (coord : BooleanNetwork n w) :
    (threshold y coord).net.count ≤ y.net.count + coord.net.count + 49*w + 8 := by
  have h := wordLt_count (y.comp (resizeWord b w)) coord
  rw [count_comp] at h
  exact h.trans (by have := resizeWord_count b w; omega)

end ResidueEntryField

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.LiveHeaderBits
section

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveHeader

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {w : ℕ}

theorem testBit_wordBits (x : Word w) (i : Fin w) :
    x.val.testBit i.val = RAMSerialization.wordBits w x i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change decide (x.val / 2 ^ i.val % 2 = 1) = (finFunctionFinEquiv.symm x i == 1)
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, Fin.ext_iff, finFunctionFinEquiv_symm_apply_val]
  rfl

end LiveHeader

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMPins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM.Pins

open Diagonal ResiduePins ResidueEntryField ExactQuantumFactoring ExactQuantumFactoring.BooleanNetwork
open ExactQuantumFactoring.BitArithmetic VPVNP.RAMSerialization

variable {h w β H : ℕ}

/-- The little-endian Boolean word value is exactly the word decoded by the pin codec. -/
theorem field_value (i : Fin (h+2)) (b : Fin ((h+2)*w) → Bool) :
    value ((field i).eval b) = ((arrayBits (h+2) w).symm b i).val := by
  let a := (arrayBits (h+2) w).symm b
  have hbits : (field i).eval b = fun j => (a i).val.testBit j.val := by
    funext j
    rw [VPVNP.LiveHeader.testBit_wordBits]
    change b (finProdFinEquiv (i,j)) = wordBits w (a i) j
    rw [← arrayBits_at a i j]
    exact (congrFun ((arrayBits (h+2) w).apply_symm_apply b) _).symm
  exact hbits ▸ bitsValue_ofFn (a i)

private theorem literal_value {n a w : ℕ} (ha : a < 2^w) (b : Basis n) :
    (bitsValue ((literal n w a).eval b)).toNat = a := by
  rw [literal,wordConstant_eval,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha]

/-- The actual bit guard accepts exactly the words that decode to box indices,
including the zero padding outside the allowed matrix dimension. -/
theorem guard_correct (hβ : β ≤ 2^w) (hH : 2*H < 2^w) (b : Fin ((h+2)*w) → Bool) :
    (guard h w β H).eval b 0 = true ↔ ((boxPinCodec h hβ hH).decode b).isSome = true := by
  rw [boxPinCodec_decode_isSome_iff]
  let a := (arrayBits (h+2) w).symm b
  have vb (i : Fin (h+2)) : (bitsValue ((field i).eval b)).toNat = (a i).val := field_value i b
  have hb : (basisCheck h w β).eval b 0 = true ↔ (a 0).val < β := by
    by_cases zero : β = 0
    · simp [basisCheck,zero]
    · simp [basisCheck,zero,wordLe_eval,vb,literal_value (show β-1<2^w by omega)]
      omega
  simp only [guard,eval_band,Bool.and_eq_true,hb,wordLe_eval,vb,literal_value hH,
    decide_eq_true_eq, all_eval, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    coordinate, literal_value (show H<2^w by omega), within, a]

/-- The Boolean node count is linear in the number of coordinates and in the pin word width. -/
theorem guard_count (h w β H : ℕ) : (guard h w β H).net.count ≤ (h+3)*(100*w+25) := by
  have lit (a) : (literal ((h+2)*w) w a).net.count = w := wordConstant_count _
  have fld (i : Fin (h+2)) : (field (w := w) i).net.count = 0 := rfl
  have hb : (basisCheck h w β).net.count ≤ 49*w+9 := by
    by_cases hz : β=0
    · unfold basisCheck
      rw [ite_eq_left hz]
      simp
    · unfold basisCheck
      rw [ite_eq_right hz]
      have bound := wordLe_count (field (h := h) (w := w) 0) (literal _ w (β-1))
      simp only [lit,fld] at bound
      omega
  have hwc (j : Fin h) : (coordinate w H j).net.count ≤ 98*w+19 := by
    have ha := wordLe_count (literal ((h+2)*w) w H) (field j.succ.succ)
    have hb := wordLe_count (field j.succ.succ) (literal ((h+2)*w) w (2*H))
    simp only [coordinate,count_band,lit,fld] at ha hb ⊢
    omega
  have ht := wordLe_count (field (h := h) (w := w) 1) (literal _ w (2*H))
  have hall := all_count (List.ofFn (coordinate w H : Fin h → _)) (c := 98*w+19)
    (by intro c hc; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc; exact hwc j)
  simp only [guard,count_band,lit,fld,List.length_ofFn] at ht hall ⊢
  nlinarith

end DiagonalResidueRAM.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryFieldBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryField

variable {p m s k d w : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
  [Algebra (ZMod p) K]

/-- The characteristic and the number of basis limbs are both controlled by the field's
binary size. The extra bit accommodates the literal modulus also at characteristic two. -/
theorem dimensions_le (B : Module.Basis (Fin d) (ZMod p) K)
    (hcard : Fintype.card K ≤ 2^m) :
    d ≤ m ∧ Nat.clog 2 p + 1 ≤ m + 1 ∧ p < 2^(Nat.clog 2 p + 1) := by
  have hc : p^d = Fintype.card K := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := K), ZMod.card,
      Module.finrank_eq_card_basis B, Fintype.card_fin]
  have htwo := (Fact.out : Nat.Prime p).two_le
  have hd : 2^d ≤ 2^m := ((Nat.pow_le_pow_left htwo d).trans_eq hc).trans hcard
  have hp : p ≤ 2^m := by
    have h := Fintype.card_le_of_injective _ (algebraMap (ZMod p) K).injective
    rw [ZMod.card] at h
    exact h.trans hcard
  refine ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hd,
    Nat.succ_le_succ (Nat.clog_le_of_le_pow hp), ?_⟩
  have h := Nat.le_pow_clog (by decide : 1 < 2) p
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

omit [Fact p.Prime] in
/-- The cost of an extension-field gate, including two advised constants, grows at most
as the sixth power of the binary size parameter. -/
theorem stepCost_le (hd : d ≤ m) (hw : w ≤ m+1) :
    stepCost d w ≤ 20000 * (m+2)^6 := by
  calc
    _ ≤ stepCost m (m+1) := by
      unfold stepCost fieldGateCost productLimbCost limbCost
      gcongr
    _ ≤ _ := by
      unfold stepCost fieldGateCost productLimbCost limbCost
      ring_nf
      omega

end ResidueEntryField

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryBasis
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryBasis

open ExactQuantumFactoring BooleanNetwork BitArithmetic BorderVNP.ResidueEntryField

variable {n r m D d w p : ℕ}

private theorem matches_eval (hr : D ≤ 2^r) (addr : Fin r → Fin n) (x : Fin n → Bool) (i : Fin D) :
    (addressMatch addr i).eval x 0 = true ↔ value (x ∘ addr) = i.val := by
  rw [addressMatch,eval_comp,eval_pair,wordEq_eval,decide_eq_true_eq,eval_select]
  change bitsValue (x ∘ addr) = bitsValue ((wordConstant (.ofNat r i.val)).eval x) ↔ _
  rw [wordConstant_eval]
  change bitsValue (x ∘ addr) = BitVec.ofNat r i.val ↔ (bitsValue (x ∘ addr)).toNat = i.val
  have hi := i.isLt.trans_le hr
  constructor
  · intro e; rw [e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]
  · intro e; exact BitVec.eq_of_toNat_eq (by rw [e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi])

private theorem matches_count (addr : Fin r → Fin n) (i : Fin D) :
    (addressMatch addr i).net.count ≤ 97*r+21 := by
  have h := wordEq_count r
  simp only [addressMatch,count_comp,count_pair,count_select,literal,wordConstant_count]
  omega

/-- Precise bitwise semantics, valid even on an out-of-range row. -/
theorem indexed_eval (hr : D ≤ 2^r) (addr : Fin r → Fin n) (rows : Fin D → BooleanNetwork n m)
    (x : Fin n → Bool) (b : Fin m) :
    (indexed addr rows).eval x b = true ↔ ∃ i : Fin D, value (x ∘ addr) = i.val ∧
      (rows i).eval x b = true := by
  simp only [indexed,eval_vector,any_eval,List.mem_ofFn,exists_exists_eq_and,eval_band,
    Bool.and_eq_true,matches_eval hr,eval_rewire,Function.comp_apply]

/-- At a given in-range index the whole selected word equals the corresponding row. -/
theorem indexed_at (hr : D ≤ 2^r) (addr : Fin r → Fin n) (rows : Fin D → BooleanNetwork n m)
    (x : Fin n → Bool) (i : Fin D) (hi : value (x ∘ addr) = i.val) :
    (indexed addr rows).eval x = (rows i).eval x := by
  funext b
  apply Bool.eq_iff_iff.mpr
  rw [indexed_eval hr,hi]
  constructor
  · rintro ⟨j,h,hb⟩
    exact Fin.ext h ▸ hb
  · intro h; exact ⟨i,rfl,h⟩

/-- Polynomially many rows of polynomial width and cost give polynomial lookup size. -/
theorem polynomiallyBounded_lookupBudget {D m r s : ℕ → ℕ}
    (hD : VPVNP.PolynomiallyBounded D) (hm : VPVNP.PolynomiallyBounded m)
    (hr : VPVNP.PolynomiallyBounded r) (hs : VPVNP.PolynomiallyBounded s) :
    VPVNP.PolynomiallyBounded fun n => lookupBudget (D n) (m n) (r n) (s n) :=
  let c := VPVNP.PolynomiallyBounded.const
  hm.mul ((hD.mul ((((c 97).mul hr).add hs).add (c 26))).add (c 1))

/-- The gate count of the complete word selector. -/
theorem indexed_count (addr : Fin r → Fin n) (rows : Fin D → BooleanNetwork n m) (s : ℕ)
    (hs : ∀ i, (rows i).net.count ≤ s) : (indexed addr rows).net.count ≤ lookupBudget D m r s := by
  apply count_vector_le
  intro b
  let cs := List.ofFn fun i => (addressMatch addr i).band ((rows i).rewire fun _ : Fin 1 => b)
  have h := any_count (c := 97*r+s+22) cs (by
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    simp only [count_band,count_rewire]
    have := matches_count addr i
    have := hs i
    omega)
  simpa only [cs,List.length_ofFn,Nat.add_assoc] using h

/-- The advised lookup returns exactly the addressed row. -/
theorem adviceLookup_at (tab : Fin D → Fin m → Bool) (x : Fin (Nat.clog 2 D) → Bool)
    (i : Fin D) (hi : value x = i.val) : (adviceLookup tab).eval x = tab i := by
  unfold adviceLookup
  rw [indexed_at (Nat.le_pow_clog Nat.one_lt_two D) _ _ _ i (by simpa using hi)]
  funext b
  simp

/-- The advised table of width-`m` bit strings uses polynomially many gates. -/
theorem adviceLookup_count (tab : Fin D → Fin m → Bool) :
    (adviceLookup tab).net.count ≤ lookupBudget D m (Nat.clog 2 D) m :=
  indexed_count _ _ _ (fun _ => by simp)

variable {K : Type*} [Field K] [Fact p.Prime] [Algebra (ZMod p) K]

/-- An addressed row really represents its supplied element in the interpolation-field basis. -/
theorem basisLookup_at (hp : p < 2^w) (B : Module.Basis (Fin d) (ZMod p) K) (u : Fin D → K)
    (x : Fin (Nat.clog 2 D) → Bool) (i : Fin D) (hi : value x = i.val) :
    Represents B ((basisLookup w B u).eval x) (u i) := by
  rw [basisLookup,adviceLookup_at _ x i hi]
  exact fieldConst_value hp B (u i) Fin.elim0

/-- Basis-word advice has polynomial size in both basis dimensions and the prime limb width. -/
theorem basisLookup_count (B : Module.Basis (Fin d) (ZMod p) K) (u : Fin D → K) :
    (basisLookup w B u).net.count ≤ lookupBudget D (d*w) (Nat.clog 2 D) (d*w) :=
  adviceLookup_count _

/-- The selected linear form yields the actual prime-field value of the column. -/
theorem projectionLookup_at (hr : D ≤ 2^r) (hp : p < 2^w) (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) (idx : Fin r → Bool) (i : Fin D) (hi : value idx = i.val)
    (x : Fin (d*w) → Bool) (a : K) (hx : Represents B x a) :
    value ((projectionLookup r w B π).eval (Fin.append idx x)) = (π i a).val := by
  have hl : Fin.append idx x ∘ Fin.castAdd (d*w) = idx := by ext; simp
  have hh : Fin.append idx x ∘ Fin.natAdd r = x := by ext; simp
  rw [projectionLookup,indexed_at hr _ _ _ i (by rw [hl]; exact hi),eval_comp,eval_select,hh]
  exact linearLimb_value hp B (π i) a x hx

/-- Cost of the binary-indexed coordinate projection over the prime field. -/
theorem projectionLookup_count (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) :
    (projectionLookup r w B π).net.count ≤
      lookupBudget D w r (w+d*(w+limbCost w+limbCost w)) :=
  indexed_count _ _ _ fun i => by
    simpa only [count_comp,count_select,zero_add] using linearLimb_count (w := w) B (π i)

end ResidueEntryBasis

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueAdviceCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP ParseTable MvPolynomial
open scoped BigOperators Classical

variable {E : Type*} [Field E]

private theorem numbered_weightedTable (v k s : ℕ) (a : E)
    [Fintype (DegreeMonomial (Fin v) (k+1))] :
    (∑ i : DegreeMonomial (Fin v) (k+1), numberedTable E v k s i * C (a ^ digitExponent (k+2) i.val)) =
      weightedTable v (Fintype.card (Fin v)+s+1) (k+1) (Fintype.equivFin _)
        (fun i => a^((k+2)^i.val)) (Fin.last k) 0 := by
  rw [weightedTable_eq_coordinateSum]
  let P := (universalGrammar (Fin v) (State (Fin v) s) (k+1)).eval (Fin.last k) 0
  have hh : P.IsHomogeneous (k+1) := (universalGrammar ..).eval_isHomogeneous (Fin.last k) 0
  let inc (i : P.support) : DegreeMonomial (Fin v) (k+1) :=
    ⟨i.val, Classical.byContradiction fun h => (mem_support_iff.mp i.property) (hh.coeff_eq_zero h)⟩
  have hin : Function.Injective inc := fun i j he => Subtype.ext (congrArg (fun a : DegreeMonomial (Fin v) (k+1) => a.val) he)
  change _ = ∑ i ∈ P.support, rename _ (map (Int.castRingHom E) (P.coeff i)) * C _
  rw [← Finset.sum_coe_sort P.support]
  symm
  apply Fintype.sum_of_injective inc hin
  · intro i hi
    have h : i.val ∉ P.support := fun hm => hi ⟨⟨i.val,hm⟩,Subtype.ext rfl⟩
    change rename _ (map (Int.castRingHom E) (P.coeff i.val)) * C _ = 0
    rw [notMem_support_iff.mp h, map_zero, map_zero, zero_mul]
  · intro i
    rfl

private theorem chartDen_size {h : ℕ} (k : Option (Fin h)) :
    circuitSize (affineChartDen (K := E) k) = 0 := by
  cases k with
  | none => exact circuitSize_C (σ := Fin h) (1 : E)
  | some j => exact circuitSize_X j

private theorem chartRename_size {h : ℕ} (a : MvPolynomial (Fin h) E) :
    circuitSize (rename some a) ≤ circuitSize a := by
  rw [rename_eq_aeval]
  exact circuitSize_projection_le (fun j => Sum.inl (some j)) a

/-- The circuit bound for the literal equation of Proposition 9.2, not just its
evaluation on the finite coefficient field. -/
theorem CurveAdvice.equations_circuitSize (v k s : ℕ) [Fintype (DegreeMonomial (Fin v) (k+1))]
    (advice : CurveAdvice E (parameterCount v k s)) (c : DegreeMonomial (Fin v) (k+1) → E)
    (B : ℕ) (i : Fin (parameterCount v k s)) :
    circuitSize (advice.equations (numberedTable E v k s) c
      (fun ν => digitExponent (k+2) ν.val) B i) ≤ adviceGateBudget v k s := by
  let h := parameterCount v k s
  let a := advice.scalar i
  let out := weightedTable v (Fintype.card (Fin v)+s+1) (k+1) (Fintype.equivFin _)
    (fun j => a^((k+2)^j.val)) (Fin.last k) 0
  let den : MvPolynomial (Fin h) E := affineChartDen advice.chart
  let num : MvPolynomial (Fin h) E := affineChartNum advice.chart i
  let e (ν : DegreeMonomial (Fin v) (k+1)) := digitExponent (k+2) ν.val
  let offset := weightedOffset c advice.pins advice.pinValue e B a
  let term (j : advice.pins) : MvPolynomial (Fin h) E :=
    affineChartDen ((_root_.finSuccEquiv h) j.val) * C (a ^ residualExponent e B advice.pins (.inr j))
  have hout : circuitSize out ≤ tableGateBudget v (v+s+1) (k+1) := by
    simpa only [Fintype.card_fin] using circuitSize_weightedTable
      (n := k+1) (h := Fintype.card (Fin v)+s+1) (Fintype.equivFin _) (fun j => a^((k+2)^j.val))
      (Fin.last k) 0
  have hd : circuitSize den = 0 := chartDen_size _
  have hn : circuitSize num = 0 := chartDen_size _
  have hb : circuitSize (∑ j, term j) ≤ (h+1)*2 := by
    refine (HittingSet.circuitSize_finsetSum_le Finset.univ term 1 (fun j _ => ?_)).trans ?_
    · dsimp only [term]
      exact (circuitSize_binOp_le .mul ..).trans (by rw [chartDen_size, circuitSize_C])
    · rw [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_le_mul_right 2 (by simpa only [Fintype.card_fin] using advice.pins.card_le_univ)
  have ho := circuitSize_binOp_le .sub out (C offset)
  have hdo := circuitSize_binOp_le .mul den (out - C offset)
  have hrow := (chartRename_size _).trans (circuitSize_binOp_le .add (den*(out-C offset)) (∑ j, term j))
  have ht := circuitSize_binOp_le .mul (C (advice.target i)) den
  have hsub := (chartRename_size _).trans (circuitSize_binOp_le .sub num (C (advice.target i)*den))
  have hp := circuitSize_binOp_le .mul (X (none : Option (Fin h)))
    (rename some (num - C (advice.target i) * den))
  have hsum := circuitSize_binOp_le .add (rename some (den*(out-C offset) + ∑ j, term j))
    (X none * rename some (num - C (advice.target i)*den))
  rw [CurveAdvice.equations, affineEquation, affineSlice_weighted, numbered_weightedTable]
  change circuitSize (rename some (den*(out-C offset) + ∑ j, term j) +
    X none * rename some (num - C (advice.target i)*den)) ≤ _
  simp only [BinOp.apply, circuitSize_C, circuitSize_X, hd, hn] at ho hdo hrow ht hsub hp hsum
  unfold adviceGateBudget
  dsimp only [h] at *
  omega

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalBranchScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Branch MvPolynomial
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- This covers the full substituted row at every choice of external pins. -/
theorem processors_fit_degree (teams h r k : ℕ) (hh : 1 ≤ h) :
    Fintype.card (Fin teams × Fin r) * (2*k+1) ≤ batchDegree teams h r k := by
  have cap := Nat.le_pow_clog (by decide : 1 < 2) (r*(2*k+1)+1)
  have hbits : r*(2*k+1) ≤ 2^Nat.clog 2 (r*(2*k+1)+1)-1 := by omega
  simp only [Fintype.card_prod, Fintype.card_fin, batchDegree]
  rw [Nat.mul_assoc teams r]
  exact (Nat.mul_le_mul_left teams hbits).trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hh))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryVerifierCore
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifierCore

open ExactQuantumFactoring BooleanNetwork BitArithmetic VPVNP
open BorderVNP.ResidueEntryField

variable {I K : Type*} [Fintype I] {p n d w k b : ℕ} [Fact p.Prime]
  [Field K] [Algebra (ZMod p) K]

/-- The field register represents the arithmetic result for each query whose operand registers
represent the assigned field inputs. -/
theorem evaluate_value (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K I k) (inputs : I → BooleanNetwork n (d*w)) (x : Fin n → Bool) (f : I → K)
    (hf : ∀ i, Represents B ((inputs i).eval x) (f i)) :
    Represents B ((evaluate B hp C inputs).eval x) (C.eval id f) := by
  let e := Fintype.equivFin I
  let A := wordBlocks fun i => inputs (e.symm i)
  let C' := C.subst (Sum.inl ∘ e) id
  have h (i) : Represents B (block (A.eval x) i) (f (e.symm i)) := by
    rw [show block (A.eval x) i = (inputs (e.symm i)).eval x from wordBlocks_eval ..]
    exact hf _
  have hc : C'.eval id (f ∘ e.symm) = C.eval id f := by
    simp [C', Circuit.eval_subst, Function.comp_def]
  rw [evaluate, eval_comp, ← hc]
  exact compile_value B hp C' _ (f ∘ e.symm) h

/-- Cost of evaluating the SLP and reading all supplied input networks. -/
theorem evaluate_count (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K I k) (inputs : I → BooleanNetwork n (d*w)) (a : ℕ)
    (ha : ∀ i, (inputs i).net.count ≤ a) :
    (evaluate B hp C inputs).net.count ≤ Fintype.card I*(d*w)*a + k*stepCost d w + d*w*w := by
  rw [evaluate, count_comp]
  have h := wordBlocks_count (fun i => inputs ((Fintype.equivFin I).symm i)) (fun i => ha _)
  have hc := compile_count B hp (C.subst (Sum.inl ∘ Fintype.equivFin I) id)
  exact (Nat.add_le_add h hc).trans (by omega)

/-- The combined verifier accepts exactly the valid queries with a successful final guess.
The arithmetic and projection hypotheses are needed only for an accepted validity test. -/
theorem build_eval (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w) (hb : b ≤ w)
    (C : Circuit K I k) (inputs : I → BooleanNetwork n (d*w)) (valid : BooleanNetwork n 1)
    (y : BooleanNetwork n b) (project : BooleanNetwork (n+d*w) w)
    (x : Fin n → Bool) (f : I → K) (v : ZMod p)
    (hf : valid.eval x 0 = true → ∀ i, Represents B ((inputs i).eval x) (f i))
    (hπ : valid.eval x 0 = true → ∀ z, Represents B z (C.eval id f) →
      value (project.eval (Fin.append x z)) = v.val) :
    (build B hp C inputs valid y project).eval x = true ↔
      valid.eval x 0 = true ∧ value (y.eval x) < v.val := by
  rw [build, Transcript.circuit_eval, verifier, eval_band, Bool.and_eq_true]
  refine and_congr_right fun hv => threshold_eval hb _ _ _ v ?_
  simp only [eval_comp, eval_pair, eval_select, Function.comp_id]
  exact hπ hv _ (evaluate_value B hp C inputs x f (hf hv))

/-- Total bit gate budget. The arithmetic part grows linearly in the shared DAG size;
the projection contributes exactly its own network size. -/
theorem build_count (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K I k) (inputs : I → BooleanNetwork n (d*w)) (valid : BooleanNetwork n 1)
    (y : BooleanNetwork n b) (project : BooleanNetwork (n+d*w) w) (a : ℕ)
    (ha : ∀ i, (inputs i).net.count ≤ a) :
    (verifier B hp C inputs valid y project).net.count ≤ Fintype.card I*(d*w)*a +
      k*stepCost d w + d*w*w + valid.net.count + y.net.count + project.net.count + 49*w + 9 := by
  have h := evaluate_count B hp C inputs a ha
  have ht := threshold_count y (((select id).pair (evaluate B hp C inputs)).comp project)
  simp only [count_comp, count_pair, count_select, zero_add] at ht
  rw [verifier, count_band]
  omega

end ResidueEntryVerifierCore

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryFieldGridGuard
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryFieldGrid

open ExactQuantumFactoring BitArithmetic BooleanNetwork VPVNP
open ResidueEntryField ResidueEntryVerifierCore ResidueFourier
open scoped BigOperators Classical

variable {p s d w k b n : ℕ} {K : Type*} [Field K]

/-- Every tuple coordinate must be a canonical nonzero field element. -/
theorem gridGuard_eval (hp : p < 2^w) (inputs : Fin s → BooleanNetwork n (d*w)) (x : Fin n → Bool) :
    (gridGuard p inputs).eval x 0 = true ↔ ∀ i, validLimbs p (limbWords d w ((inputs i).eval x)) := by
  simp only [gridGuard, all_eval, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    eval_comp, validGuess_eval hp]

/-- Cost of checking all grid fields, including materialization of the input words. -/
theorem gridGuard_count (inputs : Fin s → BooleanNetwork n (d*w)) (c : ℕ)
    (hc : ∀ i, (inputs i).net.count ≤ c) :
    (gridGuard p inputs).net.count ≤ s*(c + (d*(49*w+9) + d*(49*w+12) + 3) + 1) + 1 := by
  have hh := all_count (List.ofFn fun i => (inputs i).comp (validGuess d w p))
    (c := c + (d*(49*w+9) + d*(49*w+12) + 3)) (by
      intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      rw [count_comp]
      exact Nat.add_le_add (hc _) (validGuess_count ..))
  simpa only [gridGuard, List.length_ofFn] using hh

end ResidueEntryFieldGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResiduePinRates
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueRates

open Branch ResidueBox ResiduePins VPVNP

theorem polynomiallyBounded_gridBits : PolynomiallyBounded gridBits := by
  let n := PolynomiallyBounded.id
  let k := PolynomiallyBounded.const
  have b := ((k 2).mul n).add (k 7)
  have c := (((b.add (k 2)).mul ((k 4).mul (n.add (k 3)))).add (k 2)).mul (n.add (k 1))
  exact (((n.add (c.add b)).add (c.mul n)).add ((k 2).mul n)).add (k 8)

/-- The padded pin has `h+2` fields of `M+6` bits. The same numerical ceiling
also bounds the binary lengths of the interpolation interval and its field. -/
theorem chart_bit_bounds {h L S card q D N M : ℕ} (hh : h ≤ M) (hL : L ≤ 2^M)
    (hS : S ≤ 2^M) (hE : card ≤ 2^M) (hD : D ≤ M)
    (hq : q ≤ card * max (chartBoxPoleBudget h (radius L S) S) 1)
    (hN : N ≤ card * ((q-1)*S+1)) :
    let H := radius L S
    let width := (q-1)*S
    D ≤ 2^(M+6) ∧ 2*H < 2^(M+6) ∧
      Nat.clog 2 q ≤ powerBits M ∧ Nat.clog 2 H ≤ gridBits M ∧
      Nat.clog 2 width ≤ gridBits M ∧ Nat.clog 2 N ≤ gridBits M ∧
      (h+2)*(M+6) ≤ (M+2)*(M+6) := by
  intro H width
  have hm : M ≤ 2^M := (Nat.lt_two_pow_self : M < 2^M).le
  have hp : 0 < 2^M := pow_pos (by decide) _
  have hH : H ≤ 2^(M+4) := by
    dsimp only [H, radius]
    rw [pow_add]
    omega
  have hdeg : boxEliminantInputDegree h H S ≤ 2^(2*M+7) := by
    dsimp only [boxEliminantInputDegree]
    have ha : h*H ≤ 2^M * 2^(M+4) := Nat.mul_le_mul (hh.trans hm) hH
    have hs : 2^M ≤ 2^M * 2^M := Nat.le_mul_of_pos_right _ hp
    rw [two_mul, pow_add, pow_add]
    rw [pow_add] at ha hH
    norm_num only [Nat.reducePow] at ha hH ⊢
    rw [← Nat.mul_assoc] at ha
    omega
  have hb := chart_box_pin_power_bits hE hdeg hq
  have hq' : Nat.clog 2 q ≤ powerBits M := by
    dsimp only [powerBits]
    apply hb.trans
    gcongr
  have hQ : q ≤ 2^powerBits M := (Nat.le_pow_clog (by decide) q).trans (Nat.pow_le_pow_right (by decide) hq')
  have hw : width ≤ 2^(powerBits M + M) := by
    rw [pow_add]
    exact Nat.mul_le_mul ((Nat.sub_le ..).trans hQ) hS
  have hN' : N ≤ 2^(powerBits M+2*M+1) := by
    have hw1 : width+1 ≤ 2^(powerBits M+M+1) := by
      rw [pow_succ]
      have : 0 < 2^(powerBits M+M) := pow_pos (by decide) _
      omega
    have hn := hN.trans (Nat.mul_le_mul hE hw1)
    rw [← pow_add] at hn
    rw [show M + (powerBits M + M + 1) = powerBits M + 2*M + 1 by omega] at hn
    exact hn
  have h6 : M+6 ≤ gridBits M := by unfold gridBits; omega
  have hd6 := hD.trans (hm.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show M ≤ M+6 by omega)))
  have ht6 : 2*H < 2^(M+6) := by
    rw [pow_add] at hH ⊢
    omega
  refine ⟨hd6,ht6,hq', (Nat.clog_le_of_le_pow hH).trans (by omega),?_,?_, Nat.mul_le_mul_right _ (by omega)⟩
  · exact (Nat.clog_le_of_le_pow hw).trans (by unfold gridBits; omega)
  · exact (Nat.clog_le_of_le_pow hN').trans (by unfold gridBits; omega)

end ResidueRates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BinPacking.CookLevin.OutputOrder
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

end BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

namespace BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch

open StatementCircuit

namespace Batch

variable {ι : Type*}

theorem cost_le (es : List (Expr ι)) (D : Nat)
    (h : ∀ e ∈ es, e.size ≤ D) : cost es ≤ es.length * D := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih (fun f hf => h f (by simp [hf]))
    simp only [cost_cons, List.length_cons, Nat.succ_mul]
    omega

theorem cost_ofFn_le {n : Nat} (es : Fin n → Expr ι) (D : Nat)
    (h : ∀ i, (es i).size ≤ D) : cost (List.ofFn es) ≤ n * D := by
  have hc := cost_le (List.ofFn es) D (by
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact h i)
  simpa only [List.length_ofFn] using hc

end Batch

namespace Fragment

variable {inputs : Nat}

end Fragment

namespace Frame

variable {inputs width oldWidth newWidth : Nat}

theorem step_gate_count_le (f : Frame inputs oldWidth)
    (es : Fin newWidth → Expr (Fin oldWidth)) (D : Nat) (h : ∀ i, (es i).size ≤ D) :
    (f.step es).fragment.gates.length ≤ f.fragment.gates.length + newWidth * D := by
  rw [step_gate_count]
  exact Nat.add_le_add_left (Batch.cost_ofFn_le es D h) _

end Frame

end BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch

namespace BinPackingGames.Foundations.Complexity.CookLevin.PositionMachine

open Turing MachineComposition TransitionTemplate

section Statements

variable {K Λ σ : Type} [DecidableEq K]

end Statements

end BinPackingGames.Foundations.Complexity.CookLevin.PositionMachine

namespace BinPackingGames.Foundations.Complexity.CookLevin.PostfixAlignment

open StatementCircuit CircuitBatch PostfixModel

variable {ι : Type*}

end BinPackingGames.Foundations.Complexity.CookLevin.PostfixAlignment

namespace BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

open Turing StatementCircuit

variable {K : Type} (Γ : K → Type) (σ : Type)

variable {Γ σ} [∀ k, DecidableEq (Γ k)]

variable {Λ : Type} [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [DecidableEq Λ]

variable [Fintype Λ]

end BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

namespace BinPackingGames.Foundations.Complexity.CookLevin.OutputOrder

open StatementCircuit

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

end BinPackingGames.Foundations.Complexity.CookLevin.OutputOrder

end OAI

end

-- OAI.Computability.VPVNP.VerifierMachineNetwork
section

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierNetwork

open BinPackingGames.Foundations.Complexity.CookLevin

namespace Frame

variable {σ τ ρ : Type*} [Fintype σ] [Fintype τ] [Fintype ρ]

theorem step_size_le (f : Frame σ τ) (es : ρ → Expr τ) (D : ℕ)
    (h : ∀ i, (es i).size ≤ D) :
    (f.step es).size ≤ f.size + Fintype.card ρ * D := by
  apply f.core.step_gate_count_le
  intro i
  simpa using h ((Fintype.equivFin ρ).symm i)

end Frame
end VerifierNetwork

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchSortCompare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork

/-- Comparison costs a linear number of AND/OR/NOT expression nodes. -/
theorem leExpr_size {ι : Type*} {w : ℕ} (x y : Fin w → ι) :
    (leExpr x y).size = 15 * w + 1 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [leExpr, sameBit, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.size,
      ih, Nat.mul_succ]
    omega

/-- Evaluating the comparison gives the exact numerical order of the bit records. -/
theorem leExpr_eval {ι : Type*} {w : ℕ} (x y : Fin w → ι) (z : ι → Bool) :
    (leExpr x y).eval z = decide (value (z ∘ x) ≤ value (z ∘ y)) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have hx := value_lt (fun i : Fin w => z (x i.succ))
    have hy := value_lt (fun i : Fin w => z (y i.succ))
    cases ax : z (x 0) <;> cases ay : z (y 0) <;>
      simp [leExpr, sameBit, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
        ax, ay, ih, value, Function.comp_def] <;> omega

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryFrame

open ExactQuantumFactoring (BooleanNetwork)
open ExactQuantumFactoring.BooleanNetwork
open BinPackingGames.Foundations.Complexity.CookLevin
open VPVNP.VerifierNetwork (Frame)

private theorem gate_eval {n : ℕ} (g : Gate) (h : g.Bounded n) (a : ℕ → Bool) :
    (gate g h).eval (fun i => a i) 0 = g.eval a := by
  cases g <;> simp [gate, Gate.eval]

private theorem gate_count {n : ℕ} (g : Gate) (h : g.Bounded n) :
    (gate g h).net.count ≤ 4 := by
  cases g <;> simp [gate]

private theorem push_eval {n : ℕ} (g : Gate) (h : g.Bounded n) (a : ℕ → Bool) :
    (push g h).eval (fun i => a i) = fun j : Fin (n+1) => Function.update a n (g.eval a) j := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · simp only [push, eval_pair, Fin.append_left, eval_select, Function.comp_apply, id_eq,
      Fin.val_castAdd]
    exact (Function.update_of_ne (Nat.ne_of_lt i.isLt) _ _).symm
  · have hk : k = 0 := Subsingleton.elim ..
    subst k
    simp only [push, eval_pair, Fin.append_right, gate_eval, Fin.val_natAdd, Fin.val_zero,
      Nat.add_zero, Function.update_self]

private theorem gates_eval (gs : List Gate) (n : ℕ) (h : Ordered n gs) (a : ℕ → Bool)
    (i : Fin (n+gs.length)) : (gates n gs h).eval (fun j => a j) i = run n gs a i := by
  induction gs generalizing n a with
  | nil => rfl
  | cons g gs ih =>
    simp only [gates, eval_rewire, Function.comp_apply, eval_comp, push_eval, run]
    exact ih _ _ _ _

private theorem gates_count (gs : List Gate) (n : ℕ) (h : Ordered n gs) :
    (gates n gs h).net.count ≤ 4*gs.length := by
  induction gs generalizing n with
  | nil => simp [gates]
  | cons g gs ih =>
    obtain ⟨hg,hs⟩ := (ordered_cons n g gs).mp h
    have := gate_count g hg
    have := ih (n+1) hs
    simp only [gates, count_rewire, count_comp, push, count_pair, count_select, zero_add,
      List.length_cons, Nat.mul_succ]
    omega

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

/-- The compiled network retains all named output values under the canonical wire numbering. -/
theorem network_eval (f : Frame σ τ) (x : σ → Bool) (i : τ) :
    (network f).eval (x ∘ (Fintype.equivFin σ).symm) (Fintype.equivFin τ i) = f.eval x i := by
  let a := inputEnv (x ∘ (Fintype.equivFin σ).symm)
  have hx : x ∘ (Fintype.equivFin σ).symm = fun i : Fin (Fintype.card σ) => a i := by
    funext j
    simp [a,inputEnv,j.isLt]
  unfold network
  rw [eval_rewire, Function.comp_apply, hx, gates_eval]
  rfl

/-- No gate is duplicated across frame outputs; at most four Boolean nodes suffice per gate. -/
theorem network_count (f : Frame σ τ) : (network f).net.count ≤ 4*f.size :=
  gates_count _ _ _

end ResidueEntryFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyBits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits
open scoped Fin.CommRing

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK effect effect_runs)

/-- Untouched registers are preserved across a sequence of instructions. -/
theorem Preserves.trans {w : ℕ} {d : List Reg} {s t z : Bank w}
    (h : Preserves d s t) (h' : Preserves d t z) : Preserves d s z :=
  fun i hi => (h' i hi).trans (h i hi)

private theorem word_eq {w a : ℕ} (x : Word w) (h : x.val = a) : x = word w a := by
  rw [← h]
  exact Fin.ext (word_val w _ x.isLt).symm

/-- One legal bit consumes seven native ticks. Arithmetic takes place in words,
so the last doubling may wrap without altering the accumulated result. -/
theorem bitBody_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (b : Bool) (hone : (s 63).val = 1)
    (hb : (m (s 50).val).val = b.toNat) :
    ∃ es t, Runs pub mac bitBody s m es t m ∧ TraceOK es [] 7 ∧ Preserves digitScratch s t ∧
      t 50 = s 50+1 ∧ t 55 = s 55+1 ∧ t 56 = s 56 + word w b.toNat * s 57 ∧ t 57 = s 57+s 57 := by
  let u := Function.update s (59 : Reg) (m (s 50).val)
  let e := effect false u m digitUpdate
  have h63 : s 63 = 1 := word_eq _ hone
  have h59 : m (s 50).val = word w b.toNat := word_eq _ hb
  have hle : ¬ u 63 < u 59 := by
    change ¬ (u 63).val < (u 59).val
    cases b <;> simp [u, hone, hb]
  have update := effect_runs pub mac false u m digitUpdate (by decide)
  have hm : e.mem = m := rfl
  change Runs pub mac digitUpdate u m e.trace e.bank e.mem at update
  rw [hm] at update
  have step := Runs.seq (Runs.load pub mac 59 50 s m)
    (Runs.ifLt (a := .reject) (x := 63) (y := 59) (b := digitUpdate)
      (s := u) (by simpa only [ite_eq_right hle] using update))
  refine ⟨_,e.bank,step,?_,?_,?_⟩
  · simp [e, digitUpdate, Code.block, effect, TraceOK, tick]
  · intro i hi
    simp only [digitScratch,List.mem_cons,not_or] at hi
    simp [e,digitUpdate,Code.block,effect,u,Function.update,hi]
  · simp [e,digitUpdate,Code.block,effect,u,Function.update,BinaryOp.eval,h63,h59]

/-- The digit loop at an arbitrary current position adds the natural value of the
remaining little-endian bits times the current place. It performs no writes. -/
theorem bitLoop_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bs : List Bool) {p j width : ℕ}
    (hp : (s 50).val = p) (hj : (s 55).val = j) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hlen : j+bs.length = width) (hfit : p+bs.length < 2^w) (hbits : BitsAt m p bs) :
    ∃ es t, Runs pub mac (.whileLt 55 52 bitBody) s m es t m ∧ TraceOK es [] (8*bs.length+1) ∧
      Preserves digitScratch s t ∧ (t 50).val = p+bs.length ∧
      t 56 = s 56 + s 57 * word w (VPVNP.TapeWord.value bs) := by
  induction bs generalizing s p j with
  | nil =>
    have heq : s 55 = s 52 := Fin.ext (by simp_all)
    refine ⟨_,s,.whileDone (by simp [heq]),?_,(fun _ _ => rfl),by simpa using hp,?_⟩
    · simp [TraceOK,tick]
    · simp [VPVNP.TapeWord.value]
  | cons b bs ih =>
    obtain ⟨hb,hrest⟩ := hbits
    obtain ⟨es,t,run,htrace,hpres,hp',hj',ha',hv'⟩ := bitBody_runs pub mac s m b hone (hp ▸ hb)
    have hval1 : (1 : Word w).val = 1 := by
      rw [← show s 63 = 1 from word_eq _ hone,hone]
    have hp'' : (t 50).val = p+1 := by
      rw [hp', Fin.val_add_eq_of_add_lt (by simp only [hp,hval1]; simp at hfit; omega), hp,hval1]
    have hj'' : (t 55).val = j+1 := by
      have hbound : width < 2^w := hw ▸ (s 52).isLt
      rw [hj', Fin.val_add_eq_of_add_lt (by simp only [hj,hval1]; simp at hlen; omega),hj,hval1]
    have hguard : s 55 < s 52 := by
      change (s 55).val < (s 52).val
      simp only [List.length_cons] at hlen
      omega
    obtain ⟨fs,z,next,hft,hpZ,hptr,hacc⟩ := ih t hp'' hj'' ((congrArg Fin.val (hpres 52 (by decide))).trans hw)
      ((congrArg Fin.val (hpres 63 (by decide))).trans hone) (by simp at hlen; omega)
      (by simp at hfit; omega) hrest
    refine ⟨_,z,.whileStep hguard run next,?_, hpres.trans hpZ, ?_, ?_⟩
    · have he : 7+(8*bs.length+1)+1 = 8*(b::bs).length+1 := by simp; omega
      simpa only [he, List.nil_append] using (htrace.append hft).cons_tick
    · simp only [List.length_cons]; omega
    · rw [hacc,ha',hv']
      rw [VPVNP.TapeWord.value, DiagonalResidueRAM.word_add,
        show word w (2 * VPVNP.TapeWord.value bs) = word w 2 * word w (VPVNP.TapeWord.value bs) from Fin.ext (Nat.mul_mod ..),
        DiagonalResidueRAM.word_two]
      ring

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyBitsLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK effect effect_runs)
open VPVNP.TapeWord (value value_lt)

variable {w : ℕ}

private theorem bits_congr (m m' : Memory w) (p : ℕ) (bs : List Bool) (hb : BitsAt m p bs)
    (he : ∀ j, p ≤ j → j < p+bs.length → m' j = m j) : BitsAt m' p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    have h := he p le_rfl (by simp)
    refine ⟨h ▸ hb.1, ih _ hb.2 (fun j hj hn => he j (by omega) ?_)⟩
    simp at *; omega

/-- The encoded words can be read from any memory agreeing throughout the raw bit interval. -/
theorem words_congr (m m' : Memory w) (p width : ℕ) (xs : List (List Bool))
    (hx : WordsAt m p xs) (hw : ∀ b ∈ xs, b.length = width)
    (he : ∀ j, p ≤ j → j < p+xs.length*width → m' j = m j) : WordsAt m' p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b xs ih =>
    have h := hw b List.mem_cons_self
    have he' : ∀ j, p ≤ j → j < p+width+xs.length*width → m' j = m j := by
      simpa [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using he
    refine ⟨bits_congr _ _ _ _ hx.1 (fun j hj hh => he' j hj (by omega)),
      ih (p+b.length) hx.2 (fun l hl => hw _ (.tail _ hl)) ?_⟩
    intro j hj hn; exact he' j (by omega) (by omega)

/-- A complete word consumes three setup instructions, eight instructions per
bit including its loop test, a terminal bit-loop test, and three write instructions. -/
theorem wordBody_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bs : List Bool) {p d i : ℕ}
    (hp : (s 50).val = p) (hd : (s 53).val = d) (hi : (s 54).val = i)
    (hw : (s 52).val = bs.length) (hone : (s 63).val = 1)
    (hfit : p+bs.length < 2^w) (hdfit : d+1 < 2^w) (hifit : i+1 < 2^w)
    (hb : BitsAt m p bs) :
    ∃ es t, Runs pub mac wordBody s m es t (Function.update m d (word w (value bs))) ∧
      TraceOK es [] (8*bs.length+7) ∧ Preserves scratch s t ∧
      (t 50).val = p+bs.length ∧ (t 53).val = d+1 ∧ (t 54).val = i+1 := by
  let a := effect false s m startWord
  have ha := effect_runs pub mac false s m startWord (by decide)
  change Runs pub mac startWord s m a.trace a.bank m at ha
  have a50 : (a.bank 50).val = p := by simpa [a,startWord,effect,Code.block,Function.update] using hp
  have a55 : (a.bank 55).val = 0 := by simp [a,startWord,effect,Code.block,Function.update]
  have a52 : (a.bank 52).val = 0+bs.length := by simpa [a,startWord,effect,Code.block,Function.update] using hw
  have a63 : (a.bank 63).val = 1 := by simpa [a,startWord,effect,Code.block,Function.update] using hone
  obtain ⟨fs,y,loop,ht,hy,hy50,hy56⟩ := bitLoop_runs pub mac a.bank m bs a50 a55 a52 a63 rfl hfit hb
  have h1 : s 63 = 1 := Fin.ext (by rw [hone, ← DiagonalResidueRAM.word_one]; exact
    (word_val w 1 (hone ▸ (s 63).isLt)).symm)
  have hyacc : y 56 = word w (value bs) := by
    simpa [a,startWord,Code.block,effect,Function.update,h1] using hy56
  have y53 : (y 53).val = d := by
    rw [hy 53 (by decide)]
    simpa [a,startWord,Code.block,effect,Function.update] using hd
  have y54 : (y 54).val = i := by
    rw [hy 54 (by decide)]
    simpa [a,startWord,Code.block,effect,Function.update] using hi
  have y63 : (y 63).val = 1 := (congrArg Fin.val (hy 63 (by decide))).trans a63
  let e := effect false y m finishWord
  have run := effect_runs pub mac false y m finishWord (by decide)
  change Runs pub mac finishWord y m e.trace e.bank e.mem at run
  have hem : e.mem = Function.update m d (word w (value bs)) := by
    simp [e,finishWord,Code.block,effect,y53,hyacc]
  rw [hem] at run
  refine ⟨_,e.bank,.seq ha (.seq loop run),?_,?_,?_,?_,?_⟩
  · have hta : TraceOK a.trace [] 3 := by simp [a,startWord,Code.block,effect,TraceOK,tick]
    have hte : TraceOK e.trace [] 3 := by simp [e,finishWord,Code.block,effect,TraceOK,tick]
    have he : 3 + (8*bs.length+1+3) = 8*bs.length+7 := by omega
    simpa only [List.nil_append, he] using hta.append (ht.append hte)
  · intro j hj
    have hd' : j ∉ digitScratch := fun h => hj (by simpa [scratch,digitScratch] using
      (show j = 50 ∨ j = 53 ∨ j = 54 ∨ j = 55 ∨ j = 56 ∨ j = 57 ∨ j = 59 ∨ j = 60 ∨ j = 61 from by
        simp [digitScratch] at h; tauto))
    have h₁ := hy j hd'
    simp [scratch] at hj
    simpa [e,finishWord,Code.block,effect,a,startWord,Function.update,hj] using h₁
  · simpa [e,finishWord,Code.block,effect,Function.update] using hy50
  · simp only [e,finishWord,Code.block,effect,BinaryOp.eval]
    simp [Function.update,Fin.val_add_eq_of_add_lt (show (y 53).val+(y 63).val < 2^w by omega),y53,y63]
  · simp only [e,finishWord,Code.block,effect,BinaryOp.eval]
    simp [Function.update,Fin.val_add_eq_of_add_lt (show (y 54).val+(y 63).val < 2^w by omega),y54,y63]

/-- All words are packed in sequence, on disjoint bounded input and output intervals.
The destination stores coincide with the mathematical little-endian interpretation. -/
theorem wordsLoop_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (xs : List (List Bool)) {p d i width total : ℕ}
    (hp : (s 50).val = p) (hd : (s 53).val = d) (hi : (s 54).val = i)
    (hc : (s 51).val = total) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hlen : i+xs.length = total) (hwidth : ∀ b ∈ xs, b.length = width)
    (hfit : p+xs.length*width < 2^w) (hdfit : d+xs.length < 2^w)
    (hsep : p+xs.length*width ≤ d ∨ d+xs.length ≤ p) (hb : WordsAt m p xs) :
    ∃ es t, Runs pub mac (.whileLt 54 51 wordBody) s m es t (outputMemory m d xs) ∧
      TraceOK es [] (xs.length*(8*width+8)+1) ∧ Preserves scratch s t ∧
      (t 50).val = p+xs.length*width ∧ (t 53).val = d+xs.length := by
  induction xs generalizing s m p d i with
  | nil =>
    have heq : s 54 = s 51 := Fin.ext (by simp_all)
    refine ⟨_,s,.whileDone (by simp [heq]),?_,(fun _ _ => rfl),by simpa using hp,by simpa using hd⟩
    simp [TraceOK,tick]
  | cons b xs ih =>
    obtain ⟨hbits,hrest⟩ := hb
    have hbwidth := hwidth b List.mem_cons_self
    have hn := fun l (h : l ∈ xs) => hwidth l (.tail b h)
    simp only [List.length_cons, Nat.succ_mul] at hlen hfit hdfit hsep
    have htotal : total < 2^w := hc ▸ (s 51).isLt
    have guard : s 54 < s 51 := by change (s 54).val < (s 51).val; omega
    obtain ⟨es,t,run,htrace,hp',ht50,ht53,ht54⟩ := wordBody_runs pub mac s m b hp hd hi
      (hw.trans hbwidth.symm) hone (by omega) (by omega) (by omega) hbits
    let m' := Function.update m d (word w (value b))
    have hr : WordsAt m' (p+b.length) xs :=
      words_congr m m' _ width xs hrest hn (fun j hj hj' => by
        have : j ≠ d := by omega
        simp [m',this])
    obtain ⟨fs,z,loop,hft,hpr,hz50,hz53⟩ := ih t m' ht50 ht53 ht54
      ((congrArg Fin.val (hp' 51 (by decide))).trans hc) ((congrArg Fin.val (hp' 52 (by decide))).trans hw)
      ((congrArg Fin.val (hp' 63 (by decide))).trans hone) (by omega) hn (by omega) (by omega)
      (by omega) hr
    refine ⟨_,z,.whileStep guard run loop,?_,hp'.trans hpr,by simp only [List.length_cons, Nat.succ_mul]; omega,by simp only [List.length_cons]; omega⟩
    have he : 8*b.length+7+(xs.length*(8*width+8)+1)+1 = (b::xs).length*(8*width+8)+1 := by rw [List.length_cons,Nat.succ_mul xs.length (8*width+8)]; omega
    simpa only [he, List.nil_append] using (htrace.append hft).cons_tick

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyBitsWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (TraceOK effect effect_runs)

/-- The physical width test accepts every fitting width, preserving every register
other than the two scratch values used for the high-bit calculation. -/
theorem widthGuard_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hone : (s 63).val = 1) (hfit : (s 52).val ≤ w) :
    ∃ es t, Runs pub mac widthGuard s m es t m ∧ TraceOK es [] (widthTicks (s 52).val) ∧
      Preserves [60,61] s t := by
  let a := Function.update s (60 : Reg) (0 : Word w)
  have init : Runs pub mac (.constant 60 0) s m [tick w] a m := Runs.localStep _ rfl rfl
  by_cases hz : (s 52).val = 0
  · have eq : a 52 = a 60 := by apply Fin.ext; simp [a,hz]
    have tail : Runs pub mac (.ifEq 52 60 .nop (.seq (.binary .sub 61 52 63) (.seq (.binary .shiftLeft 61 63 61)
      (.ifEq 61 60 .reject .nop)))) a m [tick w,tick w] a m :=
      .ifEq (by rw [ite_eq_left eq]; exact Runs.localStep _ rfl rfl)
    refine ⟨_,a,.seq init tail,?_,?_⟩
    · simp [TraceOK,tick,widthTicks,hz]
    · intro j hj
      simp at hj
      simp [a,hj]
  · have neq : a 52 ≠ a 60 := fun he => hz (by simpa [a] using congrArg Fin.val he)
    let y := Function.update a (61 : Reg) (a 52-a 63)
    let z := Function.update y (61 : Reg) (BinaryOp.shiftLeft.eval (y 63) (y 61))
    have sub : Runs pub mac (.binary .sub 61 52 63) a m [tick w] y m := Runs.localStep _ rfl rfl
    have shift : Runs pub mac (.binary .shiftLeft 61 63 61) y m [tick w] z m := Runs.localStep _ rfl rfl
    have hle : s 63 ≤ s 52 := by change (s 63).val ≤ (s 52).val; omega
    have sy : (y 61).val = (s 52).val-1 := by simp [y,a,Fin.sub_val_of_le hle,hone]
    have sy63 : (y 63).val = 1 := by simpa [y,a,Function.update] using hone
    have hk : (s 52).val-1 < w := by omega
    have hpow : 2 ^ ((s 52).val-1) < 2^w := Nat.pow_lt_pow_right Nat.one_lt_two hk
    have high : (z 61).val = 2 ^ ((s 52).val-1) := by
      simp [z,BinaryOp.eval,sy,sy63,hk,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hpow]
    have zero : (z 60).val = 0 := by simp [z,y,a,Function.update]
    have test : z 61 ≠ z 60 := fun he => by rw [he,zero] at high; exact (Nat.ne_of_gt (Nat.two_pow_pos _)) high.symm
    have yes : Runs pub mac (.ifEq 61 60 .reject .nop) z m [tick w,tick w] z m :=
      .ifEq (by rw [ite_eq_right test]; exact Runs.localStep _ rfl rfl)
    have main := Runs.ifEq (s := a) (x := 52) (y := 60) (a := .nop)
      (b := .seq (.binary .sub 61 52 63) (.seq (.binary .shiftLeft 61 63 61) (.ifEq 61 60 .reject .nop)))
      (by simpa only [ite_eq_right neq] using Runs.seq sub (Runs.seq shift yes))
    refine ⟨_,z,.seq init main,?_,?_⟩
    · simp [TraceOK,tick,widthTicks,hz]
    · intro j hj
      simp at hj
      simp [z,y,a,Function.update,hj]

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchWordArithmetic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} {w : ℕ}

private theorem bitSum (z : σ → Bool) (a b c : Expr σ) :
    2 * ((nextCarry a b c).eval z).toNat + ((xorBit (xorBit a b) c).eval z).toNat =
      (a.eval z).toNat + (b.eval z).toNat + (c.eval z).toNat := by
  cases ha : a.eval z <;> cases hb : b.eval z <;> cases hc : c.eval z <;>
    simp [nextCarry, xorBit, StatementCircuit.Expr.eval, ha, hb, hc]

/-- Including the carry bit gives the exact sum of the two input values. -/
theorem sumWord_value_carry (z : σ → Bool) (cin : Bool) (a b : Fin w → Expr σ) :
    ((carryWord cin a b).eval z).toNat * 2^w + wordValue z (sumWord cin a b) =
      wordValue z a + wordValue z b + cin.toNat := by
  induction w with
  | zero => simp [carryWord, wordValue, value, StatementCircuit.Expr.eval]
  | succ w ih =>
    let atail := fun (i : Fin w) => a i.succ
    let btail := fun (i : Fin w) => b i.succ
    let c := carryWord cin atail btail
    have ht := ih atail btail
    change ((nextCarry (a 0) (b 0) c).eval z).toNat * 2^(w+1) +
      (((xorBit (xorBit (a 0) (b 0)) c).eval z).toNat * 2^w +
        wordValue z (sumWord cin atail btail)) =
      ((a 0).eval z).toNat * 2^w + wordValue z atail +
        (((b 0).eval z).toNat * 2^w + wordValue z btail) + cin.toNat
    calc
      _ = (2 * ((nextCarry (a 0) (b 0) c).eval z).toNat +
        ((xorBit (xorBit (a 0) (b 0)) c).eval z).toNat) * 2^w +
          wordValue z (sumWord cin atail btail) := by rw [pow_succ]; ring
      _ = ((a 0).eval z).toNat * 2^w + ((b 0).eval z).toNat * 2^w +
          ((c.eval z).toNat * 2^w + wordValue z (sumWord cin atail btail)) := by
        rw [bitSum]
        ring
      _ = _ := by dsimp only [c]; rw [ht]; ring

/-- The value of a sum when it fits in the record width. -/
theorem addWord_value (z : σ → Bool) (a b : Fin w → Expr σ)
    (h : wordValue z a + wordValue z b < 2^w) :
    wordValue z (addWord a b) = wordValue z a + wordValue z b := by
  have hsum := sumWord_value_carry z false a b
  cases hc : (carryWord false a b).eval z <;> simp [hc, addWord] at hsum ⊢ <;> omega

private theorem complement_value (z : σ → Bool) (a : Fin w → Expr σ) :
    wordValue z (fun i => StatementCircuit.Expr.not (a i)) + wordValue z a + 1 = 2^w := by
  induction w with
  | zero => simp [wordValue, value]
  | succ w ih =>
    have ht := ih (fun i => a i.succ)
    cases h : (a 0).eval z <;>
      simp only [wordValue, value, StatementCircuit.Expr.eval, h, Bool.not_true, Bool.not_false,
        Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, zero_add, pow_succ] at ht ⊢ <;> omega

/-- Exact value of subtraction for a non-underflowing pair of unsigned operands. -/
theorem subWord_value (z : σ → Bool) (a b : Fin w → Expr σ) (h : wordValue z b ≤ wordValue z a) :
    wordValue z (subWord a b) = wordValue z a - wordValue z b := by
  let neg := fun i => StatementCircuit.Expr.not (b i)
  have hc := complement_value z b
  have hs := sumWord_value_carry z true a neg
  have hl := value_lt (fun i => ((sumWord true a neg) i).eval z)
  change wordValue z (sumWord true a neg) < 2^w at hl
  change wordValue z neg + wordValue z b + 1 = 2^w at hc
  change wordValue z (sumWord true a neg) = _
  cases he : (carryWord true a neg).eval z <;> simp only [he, Bool.toNat_false, Bool.toNat_true,
    zero_mul, one_mul, zero_add] at hs <;> omega

private theorem double_value_carry (z : σ → Bool) (a : Fin w → Expr σ) :
    ((firstBit a).eval z).toNat * 2^w + wordValue z (doubleWord a) = 2 * wordValue z a := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have ht := ih (fun i => a i.succ)
    change ((a 0).eval z).toNat * 2^(w+1) + (((firstBit (fun i => a i.succ)).eval z).toNat * 2^w +
      wordValue z (doubleWord fun i => a i.succ)) =
      2 * (((a 0).eval z).toNat * 2^w + wordValue z (fun i => a i.succ))
    rw [ht, pow_succ]
    ring

/-- Doubling is exact when its high bit stays within the word. -/
theorem doubleWord_value (z : σ → Bool) (a : Fin w → Expr σ) (h : 2 * wordValue z a < 2^w) :
    wordValue z (doubleWord a) = 2 * wordValue z a := by
  have hd := double_value_carry z a
  cases he : (firstBit a).eval z <;> simp [he] at hd <;> omega

/-- The carry grows linearly with the word width when each input bit has bounded cost. -/
theorem carryWord_size_le (cin : Bool) (a b : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (hb : ∀ i, (b i).size ≤ D) :
    (carryWord cin a b).size ≤ 1 + (4*D+4)*w := by
  induction w with
  | zero => simp [carryWord, StatementCircuit.Expr.size]
  | succ w ih =>
    have ht := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha i.succ) (fun i => hb i.succ)
    have := ha 0
    have := hb 0
    simp only [carryWord, nextCarry, StatementCircuit.Expr.size, Nat.mul_succ]
    omega

/-- Each output bit has linear expression cost in the width. -/
theorem sumWord_size_le (cin : Bool) (a b : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (hb : ∀ i, (b i).size ≤ D) (i : Fin w) :
    (sumWord cin a b i).size ≤ (8*D+8)*w + 8*D + 14 := by
  induction w with
  | zero => exact i.elim0
  | succ w ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have ht := carryWord_size_le cin (fun i => a i.succ) (fun i => b i.succ) D
        (fun i => ha i.succ) (fun i => hb i.succ)
      have := ha 0
      have := hb 0
      simp only [sumWord, Fin.cons_zero, xorBit, StatementCircuit.Expr.size, Nat.mul_succ]
      nlinarith
    · have ht := ih (fun i => a i.succ) (fun i => b i.succ)
        (fun i => ha i.succ) (fun i => hb i.succ) j
      simp only [sumWord, Fin.cons_succ, Nat.mul_succ]
      omega

/-- Subtraction's complement costs one extra NOT per input-bit occurrence. -/
theorem subWord_size_le (a b : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (hb : ∀ i, (b i).size ≤ D) (i : Fin w) :
    (subWord a b i).size ≤ (8*(D+1)+8)*w + 8*(D+1) + 14 :=
  sumWord_size_le true a (fun j => .not (b j)) (D+1) (fun j => (ha j).trans (Nat.le_succ _))
    (fun j => Nat.succ_le_succ (hb j)) i

/-- Shifting only selects existing input bits or a single zero constant. -/
theorem doubleWord_size_le (a : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (i : Fin w) : (doubleWord a i).size ≤ max D 1 := by
  induction w with
  | zero => exact i.elim0
  | succ w ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [doubleWord, Fin.cons_zero]
      cases w with
      | zero => exact Nat.le_max_right _ _
      | succ w => exact (ha (Fin.succ 0)).trans (Nat.le_max_left _ _)
    · simpa only [doubleWord, Fin.cons_succ] using ih (fun i => a i.succ) (fun i => ha i.succ) j

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchRawWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VerifierNetwork ParseBatchSort

/-- Reading the low `w` bits from most to least significant reconstructs the residue. -/
theorem bigValue_testBit (w a : ℕ) :
    value (fun i : Fin w => a.testBit (w-1-i.val)) = a % 2^w := by
  induction w with
  | zero => simp [value, Nat.mod_one]
  | succ w ih =>
    have ht (i : Fin w) : w-i.succ.val = w-1-i.val := by
      simp only [Fin.val_succ]
      omega
    have hb : (a.testBit w).toNat = a / 2^w % 2 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases h : a / 2^w % 2 = 1 <;> simp [h]
      omega
    simp only [value, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, ht, ih, hb,
      pow_succ, Nat.mod_mul (a := 2^w) (b := 2)]
    ring

/-- A constant word has its prescribed value when the width is sufficient. -/
theorem constWord_value {ι : Type*} (z : ι → Bool) (w a : ℕ) (ha : a < 2^w) :
    wordValue z (constWord w a) = a :=
  (bigValue_testBit w a).trans (Nat.mod_eq_of_lt ha)

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueIndexScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueIndex

open VPVNP.VerifierNetwork ParseBatchSort ParseRecords
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {I : Type*} [Fintype I] {w : ℕ}

/-- Horner multiplication recovers the exact natural product whenever it fits the word. -/
theorem scale_value (t q : ℕ) (x : I × Fin w → Bool) (i : I)
    (hq : q < 2^t) (h : q * value (fun j => x (i,j)) < 2^w) :
    value (fun j => (scale I w t q).eval x (i,j)) = q * value (fun j => x (i,j)) := by
  induction t generalizing q with
  | zero =>
    have : q = 0 := by simpa using hq
    subst q
    simp only [scale, Frame.step_eval, StatementCircuit.Expr.eval, Nat.zero_mul]
    simpa using bigValue_testBit w 0
  | succ t ih =>
    let a := value (fun j => x (i,j))
    let prev := scale I w t (q/2)
    let z := prev.withInput.eval x
    let acc : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) := fun j => .input (.inr (i,j))
    let src : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) := fun j => .input (.inl (i,j))
    have hm := Nat.mod_add_div q 2
    have he : q / 2 < 2^t := by rw [pow_succ] at hq; omega
    have hsmall : (q/2) * a ≤ q * a := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    have ha := ih (q/2) he (hsmall.trans_lt h)
    have hacc : wordValue z acc = (q/2) * a := by
      simpa [wordValue,z,acc,prev,StatementCircuit.Expr.eval,a] using ha
    have hsrc : wordValue z src = a := by simp [wordValue,z,src,a,StatementCircuit.Expr.eval]
    have hd : 2 * ((q/2) * a) ≤ q*a := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have hdouble := doubleWord_value z acc (by rw [hacc]; exact hd.trans_lt h)
    rw [hacc] at hdouble
    change value (fun j => ((prev.withInput.step (fun (k,l) => digit q k l)).eval x (i,j))) = q*a
    simp only [Frame.step_eval, digit]
    split_ifs with hp
    · change wordValue z (addWord (doubleWord acc) src) = q*a
      have heq : 2 * ((q/2)*a) + a = q*a := by
        calc
          _ = (2*(q/2)+1)*a := by ring
          _ = q*a := by congr 1; omega
      rw [addWord_value z _ _ (by rw [hdouble,hsrc,heq]; exact h),hdouble,hsrc,heq]
    · change wordValue z (doubleWord acc) = q*a
      rw [hdouble, ← Nat.mul_assoc]
      congr 1
      omega

omit [Fintype I] in
private theorem digit_size (q : ℕ) (i : I) (j : Fin w) :
    (digit q i j).size ≤ 64*(w+1) := by
  unfold digit
  split
  · exact (sumWord_size_le false _ _ 1 (fun l => doubleWord_size_le _ 1 (fun _ => le_rfl) l)
      (fun _ => le_rfl) j).trans (by omega)
  · exact (doubleWord_size_le _ 1 (fun _ => le_rfl) j).trans (by omega)

/-- All coordinate products use at most a cubic number of gates in word width and a
linear number in the number of input coordinates. -/
theorem scale_size (t q : ℕ) :
    (scale I w t q).size ≤ (t+1) * (Fintype.card I * w * (64*(w+1))) := by
  induction t generalizing q with
  | zero =>
    refine ((Frame.initial (id : I × Fin w → I × Fin w)).step_size_le _ 1
      (fun _ => le_rfl)).trans ?_
    simp only [Frame.initial_size,Fintype.card_prod,Fintype.card_fin,zero_add,one_mul,mul_one]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  | succ t ih =>
    have hh := (scale I w t (q/2)).withInput.step_size_le
      (fun (i,j) => digit q i j) (64*(w+1)) (fun (i,j) => digit_size q i j)
    simp only [Frame.withInput_size,Fintype.card_prod,Fintype.card_fin] at hh
    exact hh.trans ((Nat.add_le_add_right (ih (q/2)) _).trans_eq
      (Nat.succ_mul (t+1) _).symm)

end ResidueIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- The exact advice length contains three words per gate and no table of
the verifier's values on different queries. -/
theorem adviceData_length (rs : List Row) : (adviceData (w := w) rs).length = 3*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [adviceData, Nat.mul_succ] at ih ⊢; omega

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMGather
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

variable {w : ℕ}

/-- Natural multiplication agrees with the machine's modular multiplication. -/
theorem word_mul (w i j : ℕ) : word w (i*j) = word w i * word w j := Fin.ext (Nat.mul_mod ..)

/-- A write outside the source and gather-list intervals preserves the input table. -/
theorem sourcesAt_update (m : Memory w) (ip : ℕ) (xs : List (ℕ × Bool)) (a : ℕ) (b : Word w)
    (h : sourcesAt m ip xs) (he : a < ip) (hs : ∀ t ∈ xs, t.1 ≠ a) :
    sourcesAt (Function.update m a b) ip xs := by
  induction xs generalizing ip with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨addr,bit⟩ := x
    obtain ⟨hh,hf,hb,ht⟩ := h
    have other := hs (addr,bit) (by simp)
    exact ⟨(Function.update_of_ne (by omega : ip ≠ a) ..).trans hh,hf,
      (Function.update_of_ne other ..).trans hb,ih _ ht (by omega) (fun t h => hs _ (by simp [h]))⟩

/-- Word effects of the gather initializer, including the actual two stores. -/
theorem gather_setup_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.loaded s)
    (hb : d.base+1 < 2^w) :
    let e := effect false s m gatherSetup
    d.stable e.bank ∧ e.bank 40 = word w (d.base+2) ∧ e.bank 41 = 0 ∧
      e.bank 42 = word w (d.advice+3*d.gates) ∧ e.mem = setConstants m d.base ∧
      TraceOK e.trace [] 11 := by
  rcases hs with ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
  have add1 (a : ℕ) : word w a + 1 = word w (a+1) := (word_add w a 1).symm
  have mul3 (a : ℕ) : word w a * Fin.ofNat (2^w) 3 = word w (3*a) := by
    rw [Nat.mul_comm,word_mul]; rfl
  simp only [gatherSetup,Code.block,effect]
  simp [Frame.stable,Frame.loaded,Function.update, BinaryOp.eval, TraceOK,tick,setConstants,
    h₀,h₁,h₂,h₃,h₄,h₅,-word_add,word_val _ _ (show d.base<2^w by omega)]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change word w d.base + 1 + 1 = word w (d.base+2)
    rw [add1,add1]
  · rw [word_add,← mul3]
    rfl
  · change Function.update (Function.update m d.base 0) (word w d.base + 1).val 1 =
      Function.update (Function.update m d.base 0) (d.base+1) 1
    rw [add1,word_val _ _ hb]

/-- A complete indirect fetch, write and cursor advance takes six ticks and
leaves the six header operands and the two fixed constants unchanged. -/
theorem gather_body_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.stable s)
    (start ip i a : ℕ) (b : Bool) (hstart : s 40 = word w start) (hi : s 41 = word w i)
    (hip : s 42 = word w ip) (hword : m ip = word w a) (hbit : m a = wordBit w b)
    (hsfit : start < 2^w) (hifit : ip < 2^w) (hafit : a < 2^w) :
    let e := effect false s m gatherBody
    d.stable e.bank ∧ e.bank 40 = word w (start+1) ∧ e.bank 41 = word w (i+1) ∧
      e.bank 42 = word w (ip+1) ∧ e.mem = Function.update m start (wordBit w b) ∧ TraceOK e.trace [] 6 := by
  rcases hs with ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅⟩,h₆,h₇⟩
  simp [gatherBody,Code.block,effect,Frame.stable,Frame.loaded,Function.update,BinaryOp.eval,TraceOK,tick,
    h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hstart,hi,hip,word_val _ _ hsfit,word_val _ _ hifit,word_val _ _ hafit,
    hword,hbit]

/-- Scan all query bits on true memory, maintaining the source addresses and
their values while earlier output words are written. -/
theorem gather_loop (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (d : Frame)
    (s : Bank w) (m : Memory w) (start ip i : ℕ) (xs : List (ℕ × Bool))
    (hs : d.stable s) (hstart : s 40 = word w start) (hi : s 41 = word w i) (hip : s 42 = word w ip)
    (hn : i+xs.length = d.query) (hq : d.query < 2^w) (hsrc : sourcesAt m ip xs)
    (hsep : start + xs.length ≤ ip) (hipFit : ip + xs.length < 2^w)
    (hdis : ∀ t ∈ xs, t.1 < start ∨ start+xs.length ≤ t.1) :
    ∃ t, Exact pub mac (.whileLt 41 37 gatherBody) s m [] (7*xs.length+1) t
      (putBits m start (xs.map Prod.snd)) ∧ d.stable t := by
  induction xs generalizing s m start ip i with
  | nil =>
    have he : i=d.query := by simpa using hn
    exact ⟨s,⟨[tick w],.whileDone (by simp [hi,hs.1.2.2.2.2.2,he]),by simp [TraceOK,tick]⟩,hs⟩
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    have hit : i<d.query := by simp at hn; omega
    have guard : s 41 < s 37 := by
      change (s 41).val < (s 37).val
      rw [hi,hs.1.2.2.2.2.2,word_val _ _ (hit.trans hq),word_val _ _ hq]; exact hit
    obtain ⟨ha,haf,hb,ht⟩ := hsrc
    let e := effect false s m gatherBody
    obtain ⟨hst,hst',hi',hip',hm',he⟩ := gather_body_effect d s m hs start ip i a b hstart hi hip
      ha hb (by simp at hsep hipFit; omega) (by simp at hipFit; omega) haf
    have hnext : sourcesAt e.mem (ip+1) xs := by
      rw [show e.mem = _ from hm']
      apply sourcesAt_update _ _ _ _ _ ht (by simp at hsep; omega)
      intro t ht
      have hd := hdis t (by simp [ht])
      simp only [List.length_cons] at hd; omega
    obtain ⟨t,⟨es,hr,tr⟩,hz⟩ := ih e.bank e.mem (start+1) (ip+1) (i+1) hst hst' hi' hip'
      (by simp at hn; omega) hnext (by simp at hsep; omega) (by simp at hipFit; omega)
      (fun t ht => by have hh := hdis t (by simp [ht]); simp only [List.length_cons] at hh; omega)
    have step := Runs.whileStep guard (effect_runs pub mac false s m gatherBody (by decide)) hr
    have tr' := (he.append tr).cons_tick
    refine ⟨t,⟨tick w :: (e.trace++es),?_,?_⟩,hz⟩
    · simpa only [List.map_cons,putBits,← hm'] using step
    · rw [show 7*((a,b)::xs).length+1 = 6+(7*xs.length+1)+1 by simp; omega]
      exact tr'

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyBitsPack
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK)
open VPVNP.TapeWord (value value_lt)

variable {w : ℕ}

/-- Outside the destination interval the final memory agrees with its input. -/
theorem outputMemory_outside (m : Memory w) (d a : ℕ) (xs : List (List Bool))
    (h : a < d ∨ d+xs.length ≤ a) : outputMemory m d xs a = m a := by
  induction xs generalizing d m with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at h
    rw [outputMemory, ih _ _ (by omega),Function.update_of_ne (by omega)]

/-- The output word at each coordinate is the decoded little-endian value of exactly
its own `width` bits, including when the width is zero. -/
theorem outputMemory_word (m : Memory w) (d : ℕ) (xs : List (List Bool)) (i : ℕ) (hi : i < xs.length) :
    outputMemory m d xs (d+i) = word w (value xs[i]) := by
  induction xs generalizing m d i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => simp [outputMemory,outputMemory_outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
    | succ i =>
      have hi' : i < bs.length := by simpa using hi
      simpa [outputMemory,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        ih (Function.update m d (word w (value b))) (d+1) i hi'

/-- On a disjoint bounded layout and a canonical bit stream the physical instruction
table decodes every broadcast word. Registers outside the documented ABI scratch
are preserved and the event record has no private guesses or sign changes. -/
theorem pack_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (xs : List (List Bool)) {p d width : ℕ} (hp : (s 50).val = p) (hd : (s 53).val = d)
    (hc : (s 51).val = xs.length) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hwidth : width ≤ w) (hwords : ∀ b ∈ xs, b.length = width)
    (hfit : p+xs.length*width < 2^w) (hdfit : d+xs.length < 2^w)
    (hsep : p+xs.length*width ≤ d ∨ d+xs.length ≤ p) (hb : WordsAt m p xs) :
    ∃ es t, Runs pub mac pack s m es t (outputMemory m d xs) ∧
      TraceOK es [] (ticks xs.length width) ∧ Preserves scratch s t ∧
      (t 50).val = p+xs.length*width ∧ (t 53).val = d+xs.length := by
  obtain ⟨es,t,guard,ht,hp₁⟩ := widthGuard_runs pub mac s m hone (hw ▸ hwidth)
  let u := Function.update t (54 : Reg) (0 : Word w)
  have init : Runs pub mac (.constant 54 0) t m [tick w] u m := Runs.localStep _ rfl rfl
  have hu (j : Reg) (h : j ∉ [54,60,61]) : u j = s j := by
    simp at h
    simp [u,h,hp₁ j (by simp [h])]
  obtain ⟨fs,z,run,hfs,hp₂,hz,hz'⟩ := wordsLoop_runs pub mac u m xs
    ((congrArg Fin.val (hu 50 (by decide))).trans hp) ((congrArg Fin.val (hu 53 (by decide))).trans hd)
    (i := 0) (by simp [u]) ((congrArg Fin.val (hu 51 (by decide))).trans hc)
    ((congrArg Fin.val (hu 52 (by decide))).trans hw) ((congrArg Fin.val (hu 63 (by decide))).trans hone)
    (Nat.zero_add _) hwords hfit hdfit hsep hb
  refine ⟨_,z,.seq guard (.seq init run),?_,?_,hz,hz'⟩
  · have h₁ : TraceOK [tick w] [] 1 := by simp [TraceOK,tick]
    simpa [ticks,hw,Nat.add_assoc] using ht.append (h₁.append hfs)
  · intro j hj
    apply (hp₂ j hj).trans
    apply hu
    simp [scratch] at hj
    simp [hj]

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMPayload
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- Literal length is independent of query values and private guesses. -/
theorem payload_length (base start : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) (src : Fin u → ℕ) :
    (payload w base start c src).length = 6+3*k+u := by
  simp [payload,headerWords,adviceData_length]; omega

/-- Split a contiguous word array at the known first-block length. -/
theorem Words.append {m : Memory w} {start : ℕ} {xs ys : List (Word w)}
    (h : Words m start (xs++ys)) : Words m start xs ∧ Words m (start+xs.length) ys := by
  constructor
  · intro i
    exact (h ⟨i.val,by simp; omega⟩).trans (List.getElem_append_left i.isLt)
  · intro i
    have hx := h ⟨xs.length+i.val, by simp⟩
    simpa [Nat.add_assoc,List.getElem_append_right] using hx

/-- The bit packing routine reproduces the original word array. -/
theorem words_after_pack (m : Memory w) (start : ℕ) (xs : List (Word w)) :
    Words (DiagonalTallyBits.outputMemory m start (xs.map BurstRAM.wordBits)) start xs := by
  intro i
  rw [DiagonalTallyBits.outputMemory_word m start _ i.val (by simp), List.getElem_map,
    TapeWord.value_wordBits]
  exact Fin.ext (word_val w _ xs[i.val].isLt)

/-- The advised words split into a valid six-word header, the circuit's
three-word records, and the address of each public bit. -/
theorem payload_parts {m : Memory w} {base start : ℕ} {c : Circuit (Fin u ⊕ Fin v) k}
    {src : Fin u → ℕ} (h : Words m start (payload w base start c src)) :
    Words m start (headerWords w (frame base (start+6) c)) ∧ hasAdvice m base (start+6) c ∧
      (∀ i, m (start+6+3*k+i.val) = word w (src i)) := by
  obtain ⟨h₁,hs⟩ := h.append
  obtain ⟨hh,hg⟩ := h₁.append
  refine ⟨hh,hg,?_⟩
  intro i
  have h' := hs ⟨i.val, by simp⟩
  simp [headerWords,adviceData_length] at h'
  convert h' using 2; omega

/-- Reconstruct the semantic source-list contract from real memory words. -/
theorem sourcesAt_of_words (m : Memory w) (ip : ℕ) (xs : List (ℕ × Bool))
    (ha : Words m ip (xs.map (word w ∘ Prod.fst)))
    (hb : ∀ t ∈ xs, t.1 < 2^w ∧ m t.1 = wordBit w t.2) : sourcesAt m ip xs := by
  induction xs generalizing ip with
  | nil => trivial
  | cons t ts ih =>
    obtain ⟨a,b⟩ := t
    have h₀ := ha ⟨0,by simp⟩
    have h := hb (a,b) (by simp)
    refine ⟨by simpa using h₀,h.1,h.2,ih (ip+1) ?_ (fun t ht => hb _ (by simp [ht]))⟩
    intro i
    have h' := ha ⟨i.val+1,by simpa using i.isLt⟩
    simpa [Nat.add_assoc,Nat.add_comm 1] using h'

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMStage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- Read the four actual physical frame words and preserve the packed base
for the next stage. This takes fifteen instructions on any starting bank. -/
theorem beginPack_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (dense start count : ℕ) (h : packFrame pub m dense start count)
    (hb : (pub 0).val+30 < 2^w) :
    ∃ z, Exact pub mac beginPack s m [] 15 z m ∧ z 50 = word w dense ∧ z 53 = word w start ∧
      z 51 = word w count ∧ z 52 = word w w ∧ z 63 = 1 ∧ z 48 = word w start := by
  let t := Function.update s (47 : Reg) (pub 0)
  let e := effect false t m packRegisters
  have hpub : Exact pub mac (.publicWord 47 0) s m [] 1 t m :=
    ⟨[tick w],Runs.localStep _ rfl rfl,by simp [TraceOK,tick]⟩
  have htrace : TraceOK e.trace [] 14 := by simp [e,packRegisters,readField,Code.block,effect,TraceOK,tick]
  have hrest : Exact pub mac packRegisters t m [] 14 e.bank m :=
    ⟨_,effect_runs pub mac false t m packRegisters (by decide),htrace⟩
  refine ⟨e.bank,hpub.seq hrest,?_⟩
  rcases h with ⟨h₀,h₁,h₂,h₃⟩
  have val (n : ℕ) (hn : n ≤ 30) :
      ((pub 0) + word w n).val = (pub 0).val + n := by
    have hv := word_val w n (by omega)
    change ((pub 0).val + (word w n).val) % 2^w = _
    rw [hv,Nat.mod_eq_of_lt (by omega)]
  simp only [e,packRegisters,readField,Code.block,effect]
  simp [BinaryOp.eval, t, Function.update]
  change m ((pub 0)+word w 28).val = _ ∧ m ((pub 0)+word w 19).val = _ ∧
    m ((pub 0)+word w 29).val = _ ∧ m ((pub 0)+word w 30).val = _ ∧ _ ∧ _
  rw [val 28 (by decide),val 19 (by decide),val 29 (by decide),val 30 (by decide)]
  refine ⟨h₀,h₁,h₂,h₃,rfl,?_⟩
  change m ((pub 0)+word w 19).val = _
  rw [val 19 (by decide)]; exact h₁

/-- Directly reading the six known header words yields precisely the register
frame accepted by the generic native entry evaluator. -/
theorem loadHeader_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (start : ℕ) (d : Frame)
    (hp : s 48 = word w start) (hone : s 63 = 1) (hf : start+5 < 2^w)
    (h : Words m start (headerWords w d)) :
    ∃ z, Exact pub mac loadHeader s m [] 12 z m ∧ d.loaded z := by
  let e := effect false s m loadHeader
  refine ⟨e.bank,⟨e.trace,effect_runs pub mac false s m loadHeader (by decide),?_⟩,?_⟩
  · simp [e,loadHeader,operand,Code.block,effect,TraceOK,tick]
  · have atField (n : ℕ) (hn : n<6) := h ⟨n,hn⟩
    have step (a : ℕ) : word w a+1 = word w (a+1) := (word_add w a 1).symm
    simp only [Frame.loaded,e,loadHeader,operand,Code.block,effect]
    simp [BinaryOp.eval, Function.update, hp,hone,step,-word_add,Nat.add_assoc]
    simp only [word_val w start (by omega),word_val w (start+1) (by omega),
      word_val w (start+2) (by omega),word_val w (start+3) (by omega),
      word_val w (start+4) (by omega),word_val w (start+5) hf]
    exact ⟨atField 0 (by decide),atField 1 (by decide),atField 2 (by decide),
      atField 3 (by decide),atField 4 (by decide),atField 5 (by decide)⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
variable (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
variable (s : Bank w) (m : Memory w)
variable (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
variable (hx : queryLoaded m base x) (ha : hasAdvice m base advice c)

include hf hs hx ha in
/-- The number of native positive-weight accepting paths is the integer sum
of the bit verifier over its Boolean witnesses. -/
theorem native_count :
    (Nat.card (Paths pub macros s m) : ℤ) =
      ∑ y : Fin v → Bool, if c.eval (Sum.elim x y) then (1 : ℤ) else 0 := by
  classical
  let e := witnessEquiv pub macros base advice c x s m hf hs hx ha
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Finset.sum_boole,
    ← Fintype.card_subtype]

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ} {σ τ : Type*}

private theorem rename_read (f : σ → τ) (x : τ → Bool) (g : Fin k → Bool) (a : Ref Bool σ k) :
    (renameRef f a).read id x g = a.read id (x ∘ f) g := by cases a <;> rfl

private theorem rename_run (f : σ → τ) (x : τ → Bool) (p : Program σ k) :
    (renameProgram f p).run x = p.run (x ∘ f) := by
  induction p with
  | nil => rfl
  | snoc p g ih =>
    cases g <;> simp [renameProgram, renameGate, BooleanTranscript.Program.run, BooleanTranscript.Gate.eval, ih, rename_read]

/-- Evaluating a relabeled DAG pulls the Boolean assignment back along its pin map. -/
theorem relabelCircuit_eval (f : σ → τ) (c : Circuit σ k) (z : τ → Bool) :
    (relabelCircuit f c).eval z = c.eval (z ∘ f) := by
  simp only [relabelCircuit, BooleanTranscript.Circuit.eval, rename_run, rename_read]

private theorem install_get (m : Memory w) (a : ℕ) (data : List (Word w)) (i : Fin data.length) :
    install m a data (a+i.val) = data[i.val] := by simp [install]

private theorem install_before (m : Memory w) (a : ℕ) (data : List (Word w)) (j : ℕ) (h : j < a) :
    install m a data j = m j := by simp [install, Nat.not_le.mpr h]

/-- The concrete operand installation satisfies the reader's full frame contract. -/
theorem initialBank_loaded (s : Bank w) (d : Frame) : d.loaded (initialBank s d) := by
  simp [initialBank, Frame.loaded]

/-- Every serialized gate word is present in the advised memory. -/
theorem initialMemory_advice (m : Memory w) (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) : hasAdvice (initialMemory m base advice c x) base advice c :=
  fun i => install_get _ _ _ i

/-- The constant and query words preceding the advice are preserved. -/
theorem initialMemory_query (m : Memory w) (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (h : base+2+u ≤ advice) : queryLoaded (initialMemory m base advice c x) base x := by
  constructor
  · intro b
    have hb : base+b.toNat < advice := by cases b <;> simp <;> omega
    rw [initialMemory, install_before _ _ _ _ hb]
    have hi : b.toNat < (queryData w x).length := by cases b <;> simp [queryData]
    rw [install_get _ _ _ ⟨b.toNat,hi⟩]
    cases b <;> rfl
  · intro i
    have hj : base+2+i.val < advice := by omega
    rw [initialMemory, install_before _ _ _ _ hj, Nat.add_assoc]
    have hi : 2+i.val < (queryData w x).length := by simp [queryData]; omega
    rw [install_get _ _ _ ⟨2+i.val,hi⟩]
    simp [queryData, Nat.add_comm 2]

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMTyped
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BooleanTranscript VPVNP.BurstRAM RoutingISA
open scoped Classical

variable {Q G : Type*} [Fintype Q] [Fintype G] {w k : ℕ}

/-- Independent pin numberings compute the original verifier on the original named pins. -/
theorem typedCircuit_eval (c : Circuit (Fin (Fintype.card (Q ⊕ G))) k)
    (x : Q → Bool) (y : G → Bool) :
    (typedCircuit Q G c).eval (Sum.elim (x ∘ (Fintype.equivFin Q).symm) (y ∘ (Fintype.equivFin G).symm)) =
      c.eval ((Sum.elim x y) ∘ (Fintype.equivFin (Q ⊕ G)).symm) := by
  rw [typedCircuit, relabelCircuit_eval]
  congr 1
  funext i
  obtain ⟨j,rfl⟩ := (Fintype.equivFin (Q ⊕ G)).surjective i
  cases j <;> simp [splitNumbering, Function.comp_def]

/-- Native paths count the accepting assignments to the original private
input bits; no permutation of their names changes the multiplicity. -/
theorem typed_count (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (base advice : ℕ) (c : Circuit (Fin (Fintype.card (Q ⊕ G))) k) (x : Q → Bool)
    (s : Bank w) (m : Memory w)
    (hfit : gateBase base (Fintype.card Q) (Fintype.card G) + k ≤ advice ∧ advice + 3*k < 2^w) :
    (Nat.card (typedPaths pub macros base advice c x s m) : ℤ) =
      ∑ y : G → Bool, if c.eval (Sum.elim x y ∘ (Fintype.equivFin (Q ⊕ G)).symm) then (1 : ℤ) else 0 := by
  classical
  let C := typedCircuit Q G c
  let x' := x ∘ (Fintype.equivFin Q).symm
  rw [typedPaths, native_count pub macros base advice C x' _ _ hfit (initialBank_loaded ..)
    (initialMemory_query m base advice C x' (by unfold gateBase at hfit; omega))
    (initialMemory_advice m base advice C x')]
  let e := (Fintype.equivFin G).arrowCongr (Equiv.refl Bool)
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  simp only [C, x', show e y = y ∘ (Fintype.equivFin G).symm from rfl, typedCircuit_eval]

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.JointScalarCore
section

namespace OAI
namespace Computability
namespace VPVNP

namespace JointScalar

open VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr.eval Expr.size Expr.disjoin Expr.eval_disjoin_true Expr.size_disjoin_le Expr.input)

theorem allZero_eval {X : Type*} {k : ℕ} (wire : Fin k → X) (x : X → Bool) :
    (allZero wire).eval x = decide (∀ j, x (wire j) = false) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  rw [allZero, Expr.eval, Bool.not_eq_true', Bool.eq_false_iff]
  change ¬(_ = true) ↔ _
  rw [Expr.eval_disjoin_true]
  simp only [List.mem_ofFn, exists_exists_eq_and, Expr.eval, not_exists, Bool.not_eq_true]

theorem allZero_size {X : Type*} {k : ℕ} (wire : Fin k → X) :
    (allZero wire).size ≤ 2*k + 2 := by
  have h := Expr.size_disjoin_le (List.ofFn fun j => Expr.input (wire j)) 1 (by
    intro e he
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
    rfl)
  simp only [List.length_ofFn] at h
  change _ + 1 ≤ _
  omega

section

variable {n high t W flags clock motif : ℕ}

variable (negative : Bool) (row : ℕ) (a : Fin t → ℕ) (f : Fin flags → Bool)
  (u : Fin clock → Bool) (m : Fin motif → Bool)

end

end JointScalar

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryCircuitIndex
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueIndex

open VPVNP.VerifierNetwork ParseBatchSort ParseRecords ResidueBox ResidueFourier
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

/-- Every paper box index can be encoded by offsetting all coordinates by `H`. -/
theorem fits_of_inBox {σ : Type*} {e : Exponent σ} {H : ℕ} (h : InBox H e) : Fits H e
  | none => h.1
  | some i => ⟨(by omega : -(H : ℤ) ≤ 0).trans (h.2 i).1,(h.2 i).2⟩

variable {σ : Type*} [Fintype σ] {w : ℕ}

private theorem offset_spec (H : ℕ) (a : ℤ) (h : -(H:ℤ) ≤ a ∧ a ≤ H) :
    (offset H a : ℤ) = a+H ∧ offset H a ≤ 2*H := by
  unfold offset
  omega

omit [Fintype σ] in
private theorem difference (q H : ℕ) (hq : 0 < q) (e μ k : Exponent σ) (i : Option σ)
    (he : Fits H e) (hm : Fits H μ) (hk : Fits H k) :
    (left q H (k i) : ℤ) - right q H (μ i) (e i) = sourceIndex q (k-μ) i - e i := by
  simp only [left,right,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ q),
    Nat.cast_one, (offset_spec _ _ (he i)).1, (offset_spec _ _ (hm i)).1,
    (offset_spec _ _ (hk i)).1, sourceIndex, Pi.sub_apply]
  ring

private theorem limits_value (q H width w : ℕ) (hq : 0 < q)
    (hw : 2*H*q+3*H+q+width+1 < 2^w) (e μ k : Exponent σ)
    (he : Fits H e) (hm : Fits H μ) (hk : Fits H k) (i : Option σ) (s : Fin 3) :
    value ((limits q H width w).eval (encode w H e μ k) ∘ pin s i) =
      if s = 0 then left q H (k i) else if s = 1 then right q H (μ i) (e i)
      else right q H (μ i) (e i) + width := by
  let x := encode w H e μ k
  let z := (scaled q w).withInput.eval x
  let sq (s : Fin 3) : Fin w → Expr (Raw σ w ⊕ Words σ w) := fun j => .input (.inr ((s,i),j))
  let er : Fin w → Expr (Raw σ w ⊕ Words σ w) := fun j => .input (.inl (0,i,j))
  have ek := (offset_spec H _ (hk i)).2
  have em := (offset_spec H _ (hm i)).2
  have ee := (offset_spec H _ (he i)).2
  have kq : q * offset H (k i) ≤ 2*H*q := by simpa [mul_comm q] using Nat.mul_le_mul_left q ek
  have mq : q * offset H (μ i) ≤ 2*H*q := by simpa [mul_comm q] using Nat.mul_le_mul_left q em
  have bitval (s : Fin 3) (a : ℤ)
      (hs : (fun j : Fin w => x (s,i,j)) = fun j => (offset H a).testBit (w-1-j.val))
      (ha : offset H a ≤ 2*H) : value (fun j : Fin w => x (s,i,j)) = offset H a := by
    rw [hs,bigValue_testBit,Nat.mod_eq_of_lt (by omega)]
  have xv0 : value (fun j : Fin w => x (0,i,j)) = offset H (e i) := bitval 0 _ (by rfl) ee
  have xv1 : value (fun j : Fin w => x (1,i,j)) = offset H (μ i) := bitval 1 _ (by rfl) em
  have xv2 : value (fun j : Fin w => x (2,i,j)) = offset H (k i) := bitval 2 _ (by rfl) ek
  have sv (s : Fin 3) (v : ℕ) (hs : value (fun j : Fin w => x (s,i,j)) = v)
      (hv : q*v < 2^w) : wordValue z (sq s) = q*v := by
    simp only [ParseBatchSort.wordValue,z,sq,StatementCircuit.Expr.eval,Frame.withInput_eval_inr,scaled,Frame.subst_eval]
    let xx := (Frame.initial (fun ((t,k),b) => (t,k,b) : Words σ w → Raw σ w)).eval x
    have hx : value (fun j => xx ((s,i),j)) = v := by simpa [xx] using hs
    rw [scale_value w q xx (s,i) (by omega) (hx ▸ hv),hx]
  have sk := sv 2 _ xv2 (by omega)
  have sm := sv 1 _ xv1 (by omega)
  have se : wordValue z er = offset H (e i) := by
    simpa [ParseBatchSort.wordValue,z,er,StatementCircuit.Expr.eval] using xv0
  have sb : wordValue z (addWord (sq 1) er) = right q H (μ i) (e i) := by
    rw [addWord_value z _ _ (by rw [sm,se]; omega),sm,se,right]
  have hl := constWord_value z w (q-1+H) (by omega)
  have hd := constWord_value z w width (by omega)
  simp only [limits,Function.comp_def,pin,Frame.step_eval,arithmetic]
  split_ifs with h0 h1
  · change wordValue z (addWord (sq 2) _) = left q H (k i)
    rw [addWord_value z _ _ (by rw [sk,hl]; omega),sk,hl,left]
  · exact sb
  · change wordValue z (addWord (addWord (sq 1) er) _) = _
    rw [addWord_value z _ _ (by rw [sb,hd,right]; omega),sb,hd]

/-- Exact membership test for the shifted Laurent box, including failure below the
lower face. -/
theorem frame_valid (q H width w : ℕ) (hq : 0 < q)
    (hw : 2*H*q+3*H+q+width+1 < 2^w) (e μ k : Exponent σ)
    (he : Fits H e) (hm : Fits H μ) (hk : Fits H k) :
    (frame σ q H width w).eval (encode w H e μ k) (.inl ()) = true ↔
      inShiftedBox e (sourceIndex q (k-μ)) width := by
  let z := (limits q H width w).eval (encode w H e μ k)
  have val := limits_value q H width w hq hw e μ k he hm hk
  have localOK (i : Option σ) : (localBits (Sum.inl i : Local σ w)).eval z = false ↔
      e i ≤ sourceIndex q (k-μ) i ∧ sourceIndex q (k-μ) i ≤ e i + width := by
    have h := difference q H hq e μ k i he hm hk
    simp only [localBits,StatementCircuit.Expr.eval,Bool.not_eq_false',Bool.and_eq_true,
      leExpr_eval, decide_eq_true_eq, z, val]
    norm_num
    omega
  simp only [frame, Frame.step_eval, gather, VPVNP.JointScalar.allZero_eval, decide_eq_true_eq,
    Function.comp_apply]
  constructor
  · intro h i
    exact (localOK i).mp (by simpa using h (Fintype.equivFin _ i))
  · intro h i
    exact (localOK _).mpr (h _)

/-- On a valid row, the preprocessor emits the requested inverse-monomial exponent
in little-endian order. -/
theorem frame_delta (q H width w : ℕ) (hq : 0 < q)
    (hw : 2*H*q+3*H+q+width+1 < 2^w) (e μ k : Exponent σ)
    (he : Fits H e) (hm : Fits H μ) (hk : Fits H k)
    (hv : inShiftedBox e (sourceIndex q (k-μ)) width) (i : Option σ) (b : Fin w) :
    (frame σ q H width w).eval (encode w H e μ k) (.inr (i,b)) =
      ((sourceIndex q (k-μ) i - e i).toNat).testBit b.val := by
  let z := (limits q H width w).eval (encode w H e μ k)
  let aw : Fin w → Expr (Words σ w) := fun j => .input (pin 0 i j)
  let bw : Fin w → Expr (Words σ w) := fun j => .input (pin 1 i j)
  let d := (sourceIndex q (k-μ) i - e i).toNat
  have ha : wordValue z aw = left q H (k i) := by
    simpa [ParseBatchSort.wordValue,z,aw,Function.comp_def,StatementCircuit.Expr.eval] using
      limits_value q H width w hq hw e μ k he hm hk i 0
  have hb : wordValue z bw = right q H (μ i) (e i) := by
    simpa [ParseBatchSort.wordValue,z,bw,Function.comp_def,StatementCircuit.Expr.eval] using
      limits_value q H width w hq hw e μ k he hm hk i 1
  have h := difference q H hq e μ k i he hm hk
  have hi := hv i
  have heq : wordValue z (subWord aw bw) = d := by
    rw [subWord_value z _ _ (by rw [ha,hb]; omega),ha,hb]
    dsimp [d]; omega
  have hd : d < 2^w := heq ▸ value_lt _
  have hx := value_injective w (heq.trans ((bigValue_testBit w d).trans (Nat.mod_eq_of_lt hd)).symm)
  simp only [frame,Frame.step_eval,gather,StatementCircuit.Expr.eval,localBits]
  change (subWord aw bw b.rev).eval z = d.testBit b.val
  simpa [Fin.val_rev,show w-1-(w-(b+1:ℕ)) = b.val by have := b.isLt; omega] using congrFun hx b.rev

/-- The chosen word width avoids overflow in both endpoints of every comparison. -/
theorem workWidth_fit (q H width : ℕ) : 2*H*q+3*H+q+width+1 < 2^workWidth q H width :=
  Nat.lt_of_succ_le (Nat.le_pow_clog Nat.one_lt_two _)

/-- Polynomial bit lengths of the radius, power and interval imply polynomial working width. -/
theorem polynomiallyBounded_workWidth {q H width : ℕ → ℕ}
    (hq : VPVNP.PolynomiallyBounded fun n => Nat.clog 2 (q n))
    (hH : VPVNP.PolynomiallyBounded fun n => Nat.clog 2 (H n))
    (hw : VPVNP.PolynomiallyBounded fun n => Nat.clog 2 (width n)) :
    VPVNP.PolynomiallyBounded fun n => workWidth (q n) (H n) (width n) :=
  let c (n : ℕ) := (VPVNP.PolynomiallyBounded.const n).clog
  VPVNP.PolynomiallyBounded.clog_add (VPVNP.PolynomiallyBounded.clog_add
    (VPVNP.PolynomiallyBounded.clog_add (VPVNP.PolynomiallyBounded.clog_add
      (VPVNP.PolynomiallyBounded.clog_mul (VPVNP.PolynomiallyBounded.clog_mul (c 2) hH) hq)
      (VPVNP.PolynomiallyBounded.clog_mul (c 3) hH)) hq) hw) (c 2)

omit [Fintype σ] in
private theorem arithmetic_size (q H width : ℕ) (i : Option σ) (s : Fin 3) (b : Fin w) :
    (arithmetic q H width i s b).size ≤ 512*(w+1)^2 := by
  unfold arithmetic
  split_ifs
  · exact (sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) b).trans (by nlinarith)
  · exact (sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) b).trans (by nlinarith)
  · have sub (j : Fin w) : (addWord (fun b => (.input (.inr ((1,i),b)) : Expr (Raw σ w ⊕ Words σ w)))
        (fun b => .input (.inl (0,i,b))) j).size ≤ 16*w+22 :=
      sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) j
    exact (sumWord_size_le false _ _ (16*w+22) sub (fun _ => (by
      change 1 ≤ 16*w+22; omega)) b).trans (by nlinarith)

omit [Fintype σ] in
private theorem local_size (j : Local σ w) : (localBits j).size ≤ 64*(w+1) := by
  rcases j with i | ⟨i,b⟩
  · simp only [localBits,StatementCircuit.Expr.size,leExpr_size]
    omega
  · exact (subWord_size_le _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) b.rev).trans (by omega)

private theorem gather_size (j : Out σ w) : (gather j).size ≤ 2*Fintype.card (Option σ)+2 := by
  rcases j with j | j
  · exact VPVNP.JointScalar.allZero_size _
  · change 1 ≤ 2*Fintype.card (Option σ)+2; omega

/-- The entire shared multi-output frame has polynomial size. -/
theorem frame_size (σ : Type*) [Fintype σ] (q H width w : ℕ) :
    (frame σ q H width w).size ≤ budget (Fintype.card (Option σ)) w := by
  let h := Fintype.card (Option σ)
  have hs : (scaled (σ := σ) q w).size ≤ (w+1)*(3*h*w*(64*(w+1))) := by
    simpa only [scaled,Frame.subst_size,Frame.initial_size,zero_add,Fintype.card_prod,Fintype.card_fin,h]
      using scale_size (I := Fin 3 × Option σ) (w := w) w q
  have hl := (scaled (σ := σ) q w).withInput.step_size_le
    (fun ((s,i),b) => arithmetic q H width i s b) (512*(w+1)^2)
    (fun ((s,i),b) => arithmetic_size q H width i s b)
  change (limits (σ := σ) q H width w).size ≤ _ at hl
  simp only [Frame.withInput_size,Fintype.card_prod,Fintype.card_fin] at hl
  have hb := (limits (σ := σ) q H width w).step_size_le localBits (64*(w+1)) local_size
  have hf := ((limits (σ := σ) q H width w).step localBits).step_size_le gather (2*h+2) gather_size
  change (frame σ q H width w).size ≤ _ at hf
  simp only [Local,Out,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit] at hb hf
  exact hf.trans (Nat.add_le_add_right (hb.trans (Nat.add_le_add_right
    (hl.trans (Nat.add_le_add_right hs _)) _)) _)

/-- A polynomially bounded coordinate count and word width give polynomial gate cost. -/
theorem polynomiallyBounded_budget {h w : ℕ → ℕ}
    (hh : VPVNP.PolynomiallyBounded h) (hw : VPVNP.PolynomiallyBounded w) :
    VPVNP.PolynomiallyBounded fun n => budget (h n) (w n) :=
  let c := VPVNP.PolynomiallyBounded.const
  let sw := hw.add (c 1)
  let n := ((c 3).mul hh).mul hw
  let bit := (c 64).mul sw
  (((sw.mul (n.mul bit)).add (n.mul ((c 512).mul (sw.pow 2)))).add
    ((hh.add (hh.mul hw)).mul bit)).add (((c 1).add (hh.mul hw)).mul (((c 2).mul hh).add (c 2)))

end ResidueIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryCircuitRaw
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open VPVNP ResidueBox ResidueIndex
open scoped Classical

/-- With raw binary pin exponents, the field circuit chosen once per chart produces
the Fourier summand of every matrix entry, including the out-of-box rejection case. -/
theorem exists_rawEntryCircuit {σ ι E K : Type*} [Fintype σ] [Fintype ι]
    [Field E] [Field K] [Fintype K] (φ : E →+* K) (q H width w s : ℕ) (hq : 0 < q)
    (hw : 2*H*q+3*H+q+width+1 < 2^w) (g : ι → MvPolynomial (Option σ) E)
    (hwidth : width = (q-1) * ∑ t, (g t).totalDegree) (hg : ∀ t, circuitSize (g t) ≤ s) :
    ∃ n ≤ entryGateBudget (Fintype.card ι) (Fintype.card (Option σ)) s
        (q-1).size (Fintype.card Kˣ-1).size w, ∃ c : Circuit K (EntryInput σ w) n,
      ∀ (a b : E) (e μ k : Exponent σ), Fits H e → Fits H μ → Fits H k →
      ∀ x : Option σ → Kˣ, c.eval id (queryAssignment q H width w x (encode w H e μ k) (φ a) (φ b)) =
        pathSummand φ q g a b e μ k x := by
  subst width
  obtain ⟨n, hn, c, hc⟩ := exists_entryCircuit φ q w s g hg (by omega)
  refine ⟨n, hn, c, ?_⟩
  intro a b e μ k he hm hk x
  let width := (q-1) * ∑ t, (g t).totalDegree
  let y := (frame σ q H width w).eval (encode w H e μ k)
  have valid := frame_valid q H width w hq hw e μ k he hm hk
  exact hc a b e μ k x (fun i j => y (.inr (i,j))) (y (.inl ())) valid
    fun h => frame_delta q H width w hq hw e μ k he hm hk (valid.mp h)

/-- Polynomial growth of all bit widths and chart sizes suffices for the field gate
budget, even when the raw powers and the grid itself have exponential size. -/
theorem polynomiallyBounded_entryGateBudget {charts coords s q f w : ℕ → ℕ}
    (hc : PolynomiallyBounded charts) (hn : PolynomiallyBounded coords)
    (hs : PolynomiallyBounded s) (hq : PolynomiallyBounded q)
    (hf : PolynomiallyBounded f) (hw : PolynomiallyBounded w) :
    PolynomiallyBounded fun n => entryGateBudget (charts n) (coords n) (s n) (q n) (f n) (w n) :=
  let c := PolynomiallyBounded.const
  ((c 5).add (hc.mul ((hs.add ((c 5).mul hq)).add (c 1)))).add
    (hn.mul ((((c 5).mul hf).add ((c 5).mul hw)).add (c 1)))

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryCircuitGadget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open VPVNP Homogenize ResidueBox ResidueIndex MvPolynomial
open scoped Classical

variable {σ J ι E K : Type*} [Fintype J] [Fintype σ] [Fintype ι] [Field E] [Field K] [Fintype K]

omit [Fintype K] in
/-- The entire scalar product is a straight-line circuit of linear size in the
number of multiplicity bits. -/
theorem circuitSize_gadgetProduct (σ : Type*) (w m : ℕ) (gadgets : J → K) :
    circuitSize (gadgetProduct σ w m gadgets) ≤ Fintype.card J*(5*m+1) := by
  let R := MvPolynomial (GadgetInput σ w J m) K
  let t (j : J) : R := binaryPower (C (gadgets j)) m (fun i => X (.inr (j,i)))
  have ht (j : J) : circuitSize (t j) ≤ 5*m := by
    let p := (Program.nil : Program K (GadgetInput σ w J m) 0)
    obtain ⟨q, _, u, hu⟩ := binaryPower_wires p (C (gadgets j)) (hasWire_const p _) m
      (fun i => X (.inr (j,i))) (fun _ => hasWire_var p _)
    exact circuitSize_le_iff.mpr ⟨_, by simp, ⟨q,u⟩, hu⟩
  have hs (S : Finset J) : circuitSize (∏ j ∈ S, t j) ≤ S.card * (5*m+1) := by
    induction S using Finset.induction_on with
    | empty => simpa using (circuitSize_C (σ := GadgetInput σ w J m) (1 : K)).le
    | insert j S hj ih =>
      rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.add_mul, one_mul]
      have := ht j
      exact (circuitSize_binOp_le .mul ..).trans (by omega)
  exact hs Finset.univ

/-- One chart circuit works on raw index and gadget multiplicity inputs. The old
scalar slot is wired to one and the variable gadget product is applied at the output. -/
theorem exists_gadgetEntryCircuit (φ : E →+* K) (q H width w s m : ℕ) (hq : 0 < q)
    (hw : 2*H*q+3*H+q+width+1 < 2^w) (g : ι → MvPolynomial (Option σ) E)
    (hwidth : width = (q-1) * ∑ t, (g t).totalDegree) (hg : ∀ t, circuitSize (g t) ≤ s)
    (gadgets : J → E) :
    ∃ n ≤ entryGateBudget (Fintype.card ι) (Fintype.card (Option σ)) s
        (q-1).size (Fintype.card Kˣ-1).size w + Fintype.card J*(5*m+1)+1,
      ∃ c : Circuit K (GadgetInput σ w J m) n, ∀ (b : E) (e μ k : Exponent σ),
      Fits H e → Fits H μ → Fits H k → ∀ (x : Option σ → Kˣ) (δ : J → ℕ),
      (∀ j, δ j < 2^m) →
        c.eval id (Sum.elim (queryAssignment q H width w x (encode w H e μ k) 1 (φ b))
          (fun (j,i) => if (δ j).testBit i.val then 1 else 0)) =
        pathSummand φ q g (∏ j, gadgets j^(δ j)) b e μ k x := by
  let A := GadgetInput σ w J m
  let G := gadgetProduct σ w m (φ ∘ gadgets)
  obtain ⟨n,hn,c,hc⟩ := exists_rawEntryCircuit φ q H width w s hq hw g hwidth hg
  let c' := c.subst (fun i => Sum.inl (Sum.inl i : A)) id
  obtain ⟨u,hu⟩ := circuitSize_spec G
  refine ⟨n+circuitSize G+1, Nat.add_le_add_right (Nat.add_le_add hn
    (circuitSize_gadgetProduct σ w m (φ ∘ gadgets))) _, c'.combine .mul u, ?_⟩
  intro b e μ k he hm hk x δ hδ
  let input := queryAssignment q H width w x (encode w H e μ k) (1 : K) (φ b)
  let bits : J × Fin m → K := fun (j,i) => if (δ j).testBit i.val then 1 else 0
  let z := Sum.elim input bits
  have hbase : c'.eval id z = pathSummand φ q g 1 b e μ k x := by
    simp only [c', Circuit.eval_subst, Sum.elim_inl]
    change c.eval id (queryAssignment q H width w x (encode w H e μ k) 1 (φ b)) = _
    simpa only [map_one] using hc 1 b e μ k he hm hk x
  have hu' : u.eval id z = eval z G := by
    refine Eq.trans ?_ (congrArg (eval z) hu)
    rw [Circuit.polynomial, Circuit.eval_hom]
    congr 1 <;> funext i <;> simp
  have hbits (j : J) : (eval z ∘ (fun i : Fin m => X (Sum.inr (j,i)))) =
      fun i => if (δ j).testBit i.val then (1 : K) else 0 := by
    funext i
    rw [Function.comp_apply, eval_X]
    rfl
  have prod : eval z G = φ (∏ j, gadgets j ^ δ j) := by
    simp only [G, gadgetProduct, map_prod, map_binaryPower, eval_C, hbits, map_pow]
    exact Finset.prod_congr rfl (fun j _ => binaryPower_testBit _ _ _ (hδ j))
  change (c'.combine .mul u).eval id z = _
  rw [Circuit.eval_combine, hbase, hu', prod]
  simp only [BinOp.apply, pathSummand, map_one, one_mul]
  split_ifs <;> ring

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMPrepare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

private theorem setConstants_preserves {m : Memory w} {base a : ℕ} (h : a<base ∨ base+2 ≤ a) :
    setConstants m base a = m a := by
  simp [setConstants,Function.update_of_ne (by omega : a ≠ base+1),Function.update_of_ne (by omega : a ≠ base)]

private theorem gathered_query {m : Memory w} (base : ℕ) (x : Fin u → Bool) :
    queryLoaded (putBits (setConstants m base) (base+2) (List.ofFn x)) base x := by
  refine ⟨fun b => ?_,fun i => ?_⟩
  · rw [putBits_outside _ _ _ _ (.inl (by cases b <;> simp))]
    cases b <;> simp [setConstants,wordBit]
    rfl
  · simpa using putBits_get (setConstants m base) (base+2) (List.ofFn x) ⟨i.val, by simp⟩

set_option maxHeartbeats 1600000 in
/-- The deterministic native prefix constructs the entire input for the
residue evaluator from its delivered payload bits and shared source cells. -/
theorem prepare_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
    (L : Layout base start dense src v k w) (hpub : (pub 0).val+30 < 2^w)
    (hframe : packFrame pub m dense start (6+3*k+u))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) :
    ∃ z mz, Exact pub mac prepare s m [] (prepareTicks u k w) z mz ∧
      (frame base (start+6) c).loaded z ∧ queryLoaded mz base x ∧ hasAdvice mz base (start+6) c := by
  let words := payload w base start c src
  let data := words.map BurstRAM.wordBits
  let n := 6+3*k+u
  let d := frame base (start+6) c
  have hlen : data.length = n := by simp [data,words,n,payload_length]
  have hv : gateBase base u v + k ≤ start := L.valuation
  have hp : start+n < 2^w := L.packed
  have hd : dense+n*w < 2^w := L.denseFit
  have hW : w < 2^w := Nat.lt_pow_self (by decide)
  have hw₂ : 1 < 2^w := by omega
  obtain ⟨t,rt,hs₀,hs₁,hs₂,hs₃,hs₄,hs₅⟩ := beginPack_runs pub mac s m dense start n hframe hpub
  obtain ⟨es,z,rp,tp,keep,_,_⟩ := DiagonalTallyBits.pack_runs pub mac t m data
    (p := dense) (d := start) (width := w)
    (by rw [hs₀,word_val _ _ (by omega)]) (by rw [hs₁,word_val _ _ (by omega)])
    (by rw [hs₂,word_val _ _ (by omega),hlen]) (by rw [hs₃,word_val _ _ hW])
    (by rw [hs₄]; exact word_val _ _ hw₂) le_rfl
    (by intro b hb; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb; simp [BurstRAM.wordBits]) (hlen ▸ hd)
    (hlen ▸ hp) (hlen ▸ L.denseSeparate) hbits
  let m₀ := DiagonalTallyBits.outputMemory m start data
  have packRun : Exact pub mac DiagonalTallyBits.pack t m [] (DiagonalTallyBits.ticks n w) z m₀ :=
    ⟨es,rp,hlen ▸ tp⟩
  have packed := words_after_pack m start words
  obtain ⟨head,advised,whereAt⟩ := payload_parts (m := m₀) packed
  obtain ⟨q,rh,hload⟩ := loadHeader_runs pub mac z m₀ start d
    ((keep 48 (by decide)).trans hs₅) ((keep 63 (by decide)).trans hs₄) (by dsimp [n] at hp; omega) head
  have hbase : base+2+u ≤ start := by unfold gateBase at hv; omega
  let e := effect false q m₀ gatherSetup
  obtain ⟨hst,hc,hi,hip,hm,htr⟩ := gather_setup_effect d q m₀ hload (by change base+1 < _; omega)
  let m₁ := setConstants m₀ base
  have gsetup : Exact pub mac gatherSetup q m₀ [] 11 e.bank m₁ := by
    have eqm : (effect false q m₀ gatherSetup).mem = m₁ := hm
    exact ⟨e.trace,by simpa only [eqm,e] using effect_runs pub mac false q m₀ gatherSetup (by decide),htr⟩
  let xs := pairs src x
  have hxs : xs.length = u := by simp [xs,pairs]
  have hb : xs.map Prod.snd = List.ofFn x := by simp [xs,pairs,List.map_ofFn,Function.comp_def]
  have sources : sourcesAt m₁ (start+6+3*k) xs := by
    apply sourcesAt_of_words
    · intro i
      have lt : i.val < u := by simpa [xs,pairs] using i.isLt
      rw [show m₁ (start+6+3*k+i.val) = m₀ _ from setConstants_preserves (Or.inr (by omega))]
      simpa [xs,pairs,List.map_ofFn] using whereAt ⟨i.val,lt⟩
    · intro t ht
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      have qs := L.sourceQuery i
      have ps := L.sourcePacked i
      have unp : m₀ (src i) = m (src i) :=
        DiagonalTallyBits.outputMemory_outside _ _ _ _ (by rw [hlen]; exact ps)
      exact ⟨L.sourceFit i, (setConstants_preserves (by omega : src i < base ∨ base+2 ≤ src i)).trans
        (unp.trans (hsrc i))⟩
  obtain ⟨last,gl,hlast⟩ := gather_loop pub mac d e.bank m₁ (base+2) (start+6+3*k) 0 xs hst hc hi hip
    (by simpa [d,frame] using hxs) (by change u<_; dsimp [n] at hp; omega) sources
    (by rw [hxs]; omega) (by rw [hxs]; dsimp [n] at hp; omega)
    (fun t ht => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht; have hh := L.sourceQuery i; rw [hxs]; dsimp; omega)
  have run := rt.seq (packRun.seq (rh.seq (gsetup.seq gl)))
  rw [hb] at run
  refine ⟨last,putBits m₁ (base+2) (List.ofFn x),?_,hlast.1,gathered_query base x,?_⟩
  · rw [show prepareTicks u k w = 15+(DiagonalTallyBits.ticks n w+(12+(11+(7*xs.length+1)))) by
      dsimp only [prepareTicks,n]; rw [hxs]; omega]
    exact run
  · intro i
    rw [putBits_outside _ _ _ _ (Or.inr (by simp; omega))]
    change setConstants m₀ base (start+6+i.val) = _
    rw [setConstants_preserves (Or.inr (by omega))]
    exact advised i

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMStagedCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BooleanTranscript VPVNP.BurstRAM RoutingISA

variable {w u v k : ℕ}

/-- The fully staged reader counts the Boolean verifier on its true query.
Only actually delivered individual literal bits and source words are required
in the initial memory. All ordinary scratch registers may be arbitrary. -/
theorem staged_count (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
    (L : Layout base start dense src v k w) (hpub : (pub 0).val+30 < 2^w)
    (hframe : packFrame pub m dense start (6+3*k+u))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) :
    (Nat.card (StagedPaths pub mac s m) : ℤ) =
      ∑ y : Fin v → Bool, if c.eval (Sum.elim x y) then (1 : ℤ) else 0 := by
  obtain ⟨z,mz,⟨_,prep,_⟩,ready,query,advice⟩ := prepare_runs pub mac s m base start dense src c x
    L hpub hframe hbits hsrc
  rw [← Nat.card_congr (prefixEquiv prep)]
  have hfit : (frame base (start+6) c).fits w := by
    refine ⟨L.valuation.trans (Nat.le_add_right _ _),?_⟩
    have := L.packed
    change start+6+3*k < _; omega
  exact native_count pub mac base (start+6) c x z mz hfit ready query advice

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryInput

open ExactQuantumFactoring BooleanNetwork BitArithmetic
open ResidueIndex ResidueFourier ResidueEntryField ResidueBox

variable {σ J K : Type*} {idx D m d w b p : ℕ}

/-- Decoding the address bits gives the original table index, including for a singleton table. -/
theorem addressWord_value (i : Fin D) : value (addressWord i) = i.val := by
  unfold value addressWord
  rw [bitsValue_bits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  exact i.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two D)

/-- Reading selected named wires commutes with numbering. -/
theorem route_eval {S : Type*} [Fintype S] {l : ℕ} (f : Fin l → S) (a : S → Bool) :
    (route f).eval (number a) = a ∘ f := by
  funext i
  simp [route,number]

/-- Named selections introduce no gates. -/
theorem route_count {S : Type*} [Fintype S] {l : ℕ} (f : Fin l → S) :
    (route f).net.count = 0 := rfl

variable [Fintype σ] [Fintype J]

local notation "Tape" => Input σ idx D J m d w b

private theorem indexBit_eval (q H width : ℕ) (pin : Out σ idx) (a : Tape → Bool) :
    (indexBit q H width pin).eval (number a) 0 =
      (frame σ q H width idx).eval (fun j => a (.inl (.inl j))) pin := by
  simp only [indexBit, eval_rewire, Function.comp_apply, eval_comp, route_eval]
  exact ResidueEntryFrame.network_eval (frame σ q H width idx) (fun j => a (.inl (.inl j))) pin

private theorem indexBit_count (q H width : ℕ) (pin : Out σ idx) :
    (indexBit (D := D) (J := J) (m := m) (d := d) (w := w) (b := b) q H width pin).net.count ≤
      4 * ResidueIndex.budget (Fintype.card (Option σ)) idx := by
  simp only [indexBit,count_rewire,count_comp,route_count,zero_add]
  exact (ResidueEntryFrame.network_count _).trans (Nat.mul_le_mul_left 4 (frame_size ..))

variable [Field K] [Fact p.Prime] [Algebra (ZMod p) K]

private theorem liftBit_value {n : ℕ} (hp : p < 2^w) (B : Module.Basis (Fin d) (ZMod p) K)
    (v : BooleanNetwork n 1) (x : Fin n → Bool) :
    Represents B ((liftBit w B v).eval x) (if v.eval x 0 then 1 else 0) := by
  rw [liftBit,wordMux_eval]
  split <;> exact fieldConst_value hp B _ x

private theorem liftBit_count {n : ℕ} (B : Module.Basis (Fin d) (ZMod p) K)
    (v : BooleanNetwork n 1) :
    (liftBit w B v).net.count ≤ v.net.count + 2*(d*w*w) + 7*(d*w) := by
  rw [liftBit,wordMux_count]
  have := fieldConst_count (n := n) (w := w) B (1 : K)
  have := fieldConst_count (n := n) (w := w) B (0 : K)
  omega

/-- Every arithmetic input has its required formal assignment under a decoded grid guess. -/
theorem fieldNet_represents (q H width : ℕ) (hp : p < 2^w)
    (B : Module.Basis (Fin d) (ZMod p) K) (u : Fin D → K)
    (e μ k : Exponent σ) (row col : Fin D) (δ : J → ℕ)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) (x : Option σ → Kˣ)
    (hx : ∀ i, Represents B (grid i) (x i : K)) (v : GadgetInput σ idx J m) :
    Represents B ((fieldNet q H width B u v).eval
      (number (Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y))))
      ((Sum.elim (queryAssignment q H width idx x (encode idx H e μ k) 1 (u row))
        (fun (j,i) => if (δ j).testBit i.val then 1 else 0)) v) := by
  let a : Tape → Bool := Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y)
  have hidx (j : Out σ idx) : (indexBit q H width j).eval (number a) 0 =
      (frame σ q H width idx).eval (encode idx H e μ k) j := indexBit_eval ..
  rcases v with (i | (⟨i,j⟩ | t)) | ⟨j,i⟩
  · change Represents B ((route (gridWire i)).eval (number a)) (x i : K)
    rw [route_eval]; exact hx i
  · change Represents B ((liftBit w B (indexBit q H width (.inr (i,j)))).eval (number a))
      (if (frame σ q H width idx).eval (encode idx H e μ k) (.inr (i,j)) then 1 else 0)
    rw [← hidx]
    exact liftBit_value hp B _ _
  · fin_cases t
    · change Represents B ((liftBit w B (indexBit q H width (.inl ()))).eval (number a))
        (if (frame σ q H width idx).eval (encode idx H e μ k) (.inl ()) then 1 else 0)
      rw [← hidx]
      exact liftBit_value hp B _ _
    · exact fieldConst_value hp B 1 (number a)
    · change Represents B (((route (addressWire false)).comp _).eval (number a)) (u row)
      rw [eval_comp,route_eval]
      exact ResidueEntryBasis.basisLookup_at hp B u _ row (addressWord_value row)
  · let v : BooleanNetwork (Fintype.card Tape) 1 :=
      route fun _ => (.inl (.inr (.inr (j,i))) : Tape)
    change Represents B ((liftBit w B v).eval (number a))
      (if (δ j).testBit i.val then 1 else 0)
    have he : v.eval (number a) 0 = (δ j).testBit i.val := by unfold v; rw [route_eval]; rfl
    rw [← he]
    exact liftBit_value hp B _ _

/-- Accepted grid words supply precisely the decoded field registers of the query. -/
theorem fieldNet_represents_valid (q H width : ℕ) (hp : p < 2^w)
    (B : Module.Basis (Fin d) (ZMod p) K) (u : Fin D → K)
    (e μ k : Exponent σ) (row col : Fin D) (δ : J → ℕ)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) (x : Option σ → Kˣ)
    (hv : ∀ i, validLimbs p (limbWords d w (grid i)))
    (hx : ∀ i, (x i : K) = unpackScalar B (limbWords d w (grid i))) (v : GadgetInput σ idx J m) :
    Represents B ((fieldNet q H width B u v).eval
      (number (Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y))))
      ((Sum.elim (queryAssignment q H width idx x (encode idx H e μ k) 1 (u row))
        (fun (j,i) => if (δ j).testBit i.val then 1 else 0)) v) :=
  fieldNet_represents q H width hp B u e μ k row col δ grid y x
    (fun i => hx i ▸ represents_unpack B _ (hv i)) v

/-- Binary selection of a grid word, index bit, field-basis element or multiplicity bit
costs at most the common polynomial input-register budget. -/
theorem fieldNet_count (q H width : ℕ) (B : Module.Basis (Fin d) (ZMod p) K)
    (u : Fin D → K) (v : GadgetInput σ idx J m) :
    (fieldNet (w := w) (b := b) q H width B u v).net.count ≤ budget (Fintype.card (Option σ)) idx D d w := by
  have hb (j : Out σ idx) := indexBit_count (D := D) (J := J) (m := m) (d := d) (w := w)
    (b := b) q H width j
  let h := Fintype.card (Option σ)
  have hbit (j : Out σ idx) :
      (liftBit w B (indexBit (D := D) (J := J) (m := m) (d := d) (w := w) (b := b)
        q H width j)).net.count ≤ budget h idx D d w := by
    apply (liftBit_count B _).trans
    unfold budget; have := hb j; dsimp [h]; omega
  rcases v with (i | (⟨i,j⟩ | t)) | ⟨j,i⟩
  · exact Nat.zero_le _
  · exact hbit _
  · fin_cases t
    · exact hbit _
    · exact (fieldConst_count B 1).trans (by unfold budget; omega)
    · change ((route (addressWire false : _ → Tape)).comp _).net.count ≤ _
      rw [count_comp,route_count,zero_add]
      exact (ResidueEntryBasis.basisLookup_count B u).trans (by unfold budget; omega)
  · apply (liftBit_count B _).trans
    rw [route_count]; unfold budget; omega

/-- Polynomial dimensions and word widths give a polynomial input-register gate count. -/
theorem polynomiallyBounded_budget {h idx D d w : ℕ → ℕ} (hh : VPVNP.PolynomiallyBounded h)
    (hi : VPVNP.PolynomiallyBounded idx) (hD : VPVNP.PolynomiallyBounded D)
    (hd : VPVNP.PolynomiallyBounded d) (hw : VPVNP.PolynomiallyBounded w) :
    VPVNP.PolynomiallyBounded fun n => budget (h n) (idx n) (D n) (d n) (w n) := by
  let c := VPVNP.PolynomiallyBounded.const
  let dw := hd.mul hw
  let lookup := dw.mul ((hD.mul ((((c 97).mul hD.clog).add dw).add (c 26))).add (c 1))
  exact ((((c 4).mul (ResidueIndex.polynomiallyBounded_budget hh hi)).add
    ((c 2).mul (dw.mul hw))).add ((c 7).mul dw)).add lookup

end ResidueEntryInput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMBoard
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM.Board

open Diagonal ResidueEntryInput ResidueEntryField ExactQuantumFactoring BooleanNetwork BitArithmetic
open ResiduePins ResidueBox VPVNP.RAMSerialization
open scoped Classical

variable {h pin tally idx m D H : ℕ} {J G : Type*} [Fintype J] [Fintype G]

set_option maxHeartbeats 2000000

local notation "BoardTape" => Physical h pin tally J ⊕ G
local notation "Net" => BooleanNetwork (Fintype.card BoardTape)

private theorem resizeBit {n a k : ℕ} (A : BooleanNetwork n a) (x : Basis n) (j : Fin k) :
    ((A.comp (resizeWord a k)).eval x j) = (value (A.eval x)).testBit j.val := by
  rw [eval_comp, ← bitsValue_bit ((resizeWord a k).eval (A.eval x)) j,resizeWord_value,BitVec.getLsbD_setWidth]
  simp [value,BitVec.getLsbD,j.isLt]

private theorem offset_value (H : ℕ) (i : Option (Fin h)) (row col : Fin ((h+2)*pin) → Bool)
    (μ : Fin h → ℕ) (δ : J → ℕ) (guess : G → Bool) (hm : ∀ j, μ j < 2^tally)
    (b : Fin idx) :
    (offsetNet idx H i).eval (number (Sum.elim (physicalInput (tally := tally) row col μ δ) guess)) b =
      ((i.elim 0 μ) + H).testBit b.val := by
  cases i with
  | none =>
    rw [offsetNet,literal,← bitsValue_bit ((wordConstant _).eval _) b,wordConstant_eval]
    simp only [BitVec.getLsbD_ofNat, b.isLt, decide_true, Bool.true_and, Option.elim_none, zero_add]
  | some j =>
    let x := number (Sum.elim (physicalInput (tally := tally) row col μ δ) guess)
    have hv : value ((tallyBits (.inl j)).eval x) = μ j := by
      change value ((route _).eval (number _)) = _
      rw [route_eval]
      exact bitsValue_ofFn ⟨μ j,hm j⟩
    rw [offsetNet,eval_comp,eval_pair,add_correct,leftWord_append,rightWord_append,eval_comp,resizeWord_value,
      literal,wordConstant_eval,BitVec.getLsbD,BitVec.toNat_add,
      BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    change (((value ((tallyBits (.inl j)).eval x)) % 2^idx + H % 2^idx) % 2^idx).testBit b.val = _
    rw [hv, ← Nat.add_mod, Nat.testBit_mod_two_pow]
    simp

private theorem pin_field_val (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin)
    (i : Index (Fin D) (Fin h) H) (f : Fin (h+2)) :
    value ((Pins.field f).eval ((boxPinCodec h hβ hH).encode i)) = (pinWords hβ hH i f).val := by
  rw [Pins.field_value]
  exact congrArg (fun z : Fin (h+2) → VPVNP.BurstRAM.Word pin => (z f).val)
    ((arrayBits (h+2) pin).symm_apply_apply _)

/-- On actual pin words and unsigned tally bits, each selected wire has the
exact value used in the residue coefficient formula. -/
theorem queryBit_value (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin)
    (i j : Index (Fin D) (Fin h) H) (μ : Fin h →₀ ℕ) (δ : J → ℕ)
    (hm : ∀ l, μ l < 2^tally) (hd : ∀ l, δ l < 2^tally) (guess : G → Bool)
    (t : Query (Fin h) idx D J m ⊕ G) :
    let raw := physicalInput (tally := tally) ((boxPinCodec h hβ hH).encode i) ((boxPinCodec h hβ hH).encode j) μ δ
    (queryBit H t).eval (number (Sum.elim raw guess)) 0 =
      Sum.elim (encodeQuery idx H m i.2.val (parameterShift μ) j.2.val i.1 j.1 δ) guess t := by
  intro raw
  rcases t with (⟨tag,l,b⟩ | (⟨side,b⟩ | ⟨k,b⟩)) | g
  · by_cases one : tag = 1
    · rw [queryBit, ite_eq_left one]
      change (offsetNet idx H l).eval (number (Sum.elim raw guess)) b.rev = _
      rw [offset_value H l _ _ _ _ guess hm b.rev]
      cases l <;> simp [ResidueIndex.encode,encodeQuery,one,parameterShift,Fin.rev,Nat.sub_sub,Nat.add_comm]
      congr 1; omega
    · rw [queryBit, ite_eq_right one]
      change ((_ : Net pin).comp (resizeWord pin idx)).eval _ b.rev = _
      rw [resizeBit,eval_comp,pinBits,route_eval]
      by_cases zero : tag = 0
      · have bits : (Sum.elim raw guess ∘ fun k => Sum.inl (Sum.inl (tag != 0,k))) =
            (boxPinCodec h hβ hH).encode i := by funext k; simp [raw,physicalInput,zero]
        rw [bits,pin_field_val hβ hH i]
        cases l <;> simp [encodeQuery,ResidueIndex.encode,zero,pinWords,exponentField,Fin.rev,Nat.sub_sub,Nat.add_comm]
      · have bits : (Sum.elim raw guess ∘ fun k => Sum.inl (Sum.inl (tag != 0,k))) =
            (boxPinCodec h hβ hH).encode j := by funext k; simp [raw,physicalInput,zero]
        rw [bits,pin_field_val hβ hH j]
        cases l <;> simp [encodeQuery,ResidueIndex.encode,zero,one,pinWords,exponentField,Fin.rev,Nat.sub_sub,Nat.add_comm]
  · change ((_ : Net pin).comp (resizeWord pin (Nat.clog 2 D))).eval _ b = _
    rw [resizeBit,eval_comp,pinBits,route_eval]
    cases side <;> simp [raw,physicalInput,Function.comp_def,pin_field_val hβ hH,encodeQuery,
      addressWord, pinWords, -BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]
  · change ((_ : Net tally).comp (resizeWord tally m)).eval _ b = _
    rw [resizeBit,tallyBits,route_eval]
    have hv := bitsValue_ofFn (⟨δ k,hd k⟩ : Fin (2^tally))
    rw [show value (Sum.elim raw guess ∘ fun z => Sum.inl (Sum.inr (Sum.inr k,z))) = δ k from hv]
    rfl
  · simp [queryBit,number]

end DiagonalResidueRAM.Board

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMBoardNetwork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM.Board

open Diagonal ResidueEntryInput ResidueEntryField ResiduePins ExactQuantumFactoring BooleanNetwork BitArithmetic
open scoped Classical

variable {h pin tally idx m D H : ℕ} {J G : Type*} [Fintype J] [Fintype G]

local notation "Source" => Physical h pin tally J ⊕ G
local notation "Target" => Query (Fin h) idx D J m ⊕ G

/-- All preprocessed input bits, including the private guesses, agree with the
joint verifier input on a valid pin pair. -/
theorem inputNet_value (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin)
    (i j : Index (Fin D) (Fin h) H) (μ : Fin h →₀ ℕ) (δ : J → ℕ)
    (hm : ∀ l, μ l < 2^tally) (hd : ∀ l, δ l < 2^tally) (guess : G → Bool) :
    let raw := physicalInput (tally := tally) ((boxPinCodec h hβ hH).encode i) ((boxPinCodec h hβ hH).encode j) μ δ
    (inputNet (idx := idx) (m := m) H).eval (number (Sum.elim raw guess)) =
      number (Sum.elim (encodeQuery idx H m i.2.val (parameterShift μ) j.2.val i.1 j.1 δ) guess) := by
  intro raw
  funext t
  rw [inputNet,eval_vector]
  exact queryBit_value hβ hH i j μ δ hm hd guess _

private theorem sideBits (side : Bool) (row col : Fin ((h+2)*pin) → Bool)
    (μ : Fin h → ℕ) (δ : J → ℕ) (guess : G → Bool) :
    (pinBits side).eval (number (Sum.elim (physicalInput (tally := tally) row col μ δ) guess)) =
      if side then col else row := by
  rw [pinBits,route_eval]
  cases side <;> rfl

/-- Full semantics on every pair of raw external pins, including out-of-box
words. The offsets and basis addresses come from the actual decoded indices. -/
theorem guarded_eval (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin) (N : BooleanNetwork (Fintype.card Target) 1)
    (row col : Fin ((h+2)*pin) → Bool) (μ : Fin h →₀ ℕ) (δ : J → ℕ)
    (hm : ∀ l, μ l < 2^tally) (hd : ∀ l, δ l < 2^tally) (guess : G → Bool) :
    let codec := boxPinCodec h hβ hH
    let raw := physicalInput (tally := tally) row col μ δ
    (guarded H N).eval (number (Sum.elim raw guess)) 0 =
      (codec.decode row).elim false fun i => (codec.decode col).elim false fun j =>
        N.eval (number (Sum.elim (encodeQuery idx H m i.2.val (parameterShift μ) j.2.val i.1 j.1 δ) guess)) 0 := by
  intro codec raw
  simp only [guarded, eval_band, eval_comp]
  rw [show (pinBits false).eval (number (Sum.elim raw guess)) = row from sideBits false row col μ δ guess,
      show (pinBits true).eval (number (Sum.elim raw guess)) = col from sideBits true row col μ δ guess]
  have check (b : Fin ((h+2)*pin) → Bool) : (Pins.guard h pin D H).eval b 0 = (codec.decode b).isSome :=
    Bool.eq_iff_iff.mpr (Pins.guard_correct hβ hH b)
  rw [check,check]
  cases hr : codec.decode row with
  | none => rfl
  | some i =>
    cases hc : codec.decode col with
    | none => rfl
    | some j =>
      obtain rfl := (codec.decode_eq_some row i).mp hr
      obtain rfl := (codec.decode_eq_some col j).mp hc
      rw [inputNet_value hβ hH i j μ δ hm hd guess]
      rfl

/-- A single output pin needs at most one width-indexed addition and two width
conversions. Constant zero, source selection and endianness use no extra gates. -/
theorem queryBit_count (H : ℕ) (t : Target) :
    ((queryBit H t : BooleanNetwork (Fintype.card Source) 1).net.count) ≤
      100*(idx+m+Nat.clog 2 D+1) := by
  have off (i : Option (Fin h)) :
      ((offsetNet idx H i : BooleanNetwork (Fintype.card Source) idx).net.count) ≤ 88*idx+6 := by
    cases i with
    | none => simp [offsetNet,literal,wordConstant_count]; omega
    | some j =>
      have hw := resizeWord_count tally idx
      have hAdd := add_count idx
      simp only [offsetNet,count_comp,count_pair,tallyBits,route_count,literal,wordConstant_count]
      omega
  rcases t with (⟨tag,i,j⟩ | (⟨side,j⟩ | ⟨l,j⟩)) | g
  · by_cases one : tag = 1
    · rw [queryBit,ite_eq_left one]
      simp only [pick,count_rewire]
      exact (off i).trans (by omega)
    · rw [queryBit,ite_eq_right one]
      simp only [pick,count_rewire, count_comp, pinBits,route_count, Pins.field,count_select]
      have := resizeWord_count pin idx
      omega
  · simp only [queryBit,pick,count_rewire,count_comp,pinBits,route_count,Pins.field,count_select]
    have := resizeWord_count pin (Nat.clog 2 D)
    omega
  · simp only [queryBit,pick,count_rewire,count_comp,tallyBits,route_count]
    have := resizeWord_count tally m
    omega
  · simp [queryBit]

/-- The physical-board preprocessing and both range guards have an explicit
polynomial budget, with one occurrence of the shared chart verifier. -/
theorem guarded_count (H : ℕ) (N : BooleanNetwork (Fintype.card Target) 1) :
    ((guarded H N : BooleanNetwork (Fintype.card Source) 1).net.count) ≤
      N.net.count + Fintype.card Target*(100*(idx+m+Nat.clog 2 D+1)) +
        2*((h+3)*(100*pin+25)) + 2 := by
  have hin := count_vector_le
    (fun t => (queryBit H ((Fintype.equivFin Target).symm t) : BooleanNetwork (Fintype.card Source) 1))
    (fun t => queryBit_count H ((Fintype.equivFin Target).symm t))
  have hguard := Pins.guard_count h pin D H
  simp only [guarded,inputNet,count_band,count_comp,pinBits,route_count]
  omega

end DiagonalResidueRAM.Board

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryOutput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryOutput

open ExactQuantumFactoring BooleanNetwork BitArithmetic
open ResidueEntryField ResidueEntryFieldGrid ResidueEntryInput ResidueFourier ResidueBox
open scoped Classical

variable {σ J K : Type*} [Fintype σ] [Fintype J] {idx D m d w b p : ℕ}
local notation "Tape" => Input σ idx D J m d w b

/-- Every grid coordinate, including the Laurent parameter, is checked. -/
theorem valid_eval (hp : p < 2^w) (query : Query σ idx D J m → Bool)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    (valid p).eval (number (Sum.elim query (encodeGuess grid y))) 0 = true ↔
      ∀ i, validLimbs p (limbWords d w (grid i)) := by
  rw [valid,gridGuard_eval hp]
  simp only [route_eval]
  have read (i : Option σ) : Sum.elim query (encodeGuess grid y) ∘ gridWire i = grid i := rfl
  simp only [read]
  constructor
  · intro h i
    simpa only [Equiv.symm_apply_apply] using h (Fintype.equivFin _ i)
  · intro h i
    exact h _

/-- The grid guard checks a polynomial number of binary limbs. -/
theorem valid_count (p : ℕ) :
    (valid (σ := σ) (idx := idx) (D := D) (J := J) (m := m) (d := d) (w := w) (b := b) p).net.count ≤
      Fintype.card (Option σ)*((d*(49*w+9)+d*(49*w+12)+3)+1)+1 := by
  exact (gridGuard_count (p := p) _ 0 (fun _ => le_rfl)).trans_eq (by simp)

/-- Reading the threshold costs zero gates. -/
theorem yNet_count : (yNet (σ := σ) (idx := idx) (D := D) (J := J) (m := m)
    (d := d) (w := w) (b := b)).net.count = 0 := rfl

/-- The threshold reads all bits in their incoming little-endian order. -/
theorem yNet_eval (query : Query σ idx D J m → Bool)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    yNet.eval (number (Sum.elim query (encodeGuess grid y))) = y := by
  rw [yNet,route_eval]
  rfl

variable [Field K] [Fact p.Prime] [Algebra (ZMod p) K]

/-- The linear functional selected from the tape is exactly the queried column's
functional on the represented field register. -/
theorem project_eval (hp : p < 2^w) (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) (H : ℕ) (e μ k : Exponent σ)
    (row col : Fin D) (δ : J → ℕ) (grid : Option σ → Fin (d*w) → Bool)
    (y : Fin b → Bool) (z : Fin (d*w) → Bool) (a : K) (hz : Represents B z a) :
    value ((project (idx := idx) (m := m) w B π).eval (Fin.append
      (number (Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y))) z)) =
        (π col a).val := by
  let tape : Tape → Bool := Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y)
  let f := Fin.append (number tape) z
  have left : f ∘ (fun j => ((Fintype.equivFin Tape) (addressWire true j)).castAdd (d*w)) =
      addressWord col := by
    funext j
    simp only [f,Function.comp_apply,Fin.append_left,number,Equiv.symm_apply_apply]
    rfl
  have right : f ∘ Fin.natAdd (Fintype.card Tape) = z := funext (fun _ => Fin.append_right ..)
  change value ((project w B π).eval f) = _
  rw [project,eval_comp,eval_pair,eval_select,eval_select,left,right]
  exact ResidueEntryBasis.projectionLookup_at (Nat.le_pow_clog Nat.one_lt_two _) hp B π
    _ col (addressWord_value col) z a hz

/-- The routing before the projection table adds no gates. -/
theorem project_count (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) :
    (project (σ := σ) (idx := idx) (J := J) (m := m) (b := b) w B π).net.count ≤
      ResidueEntryBasis.lookupBudget D w (Nat.clog 2 D) (w+d*(w+limbCost w+limbCost w)) := by
  simpa only [project,count_comp,count_pair,count_select,zero_add] using
    ResidueEntryBasis.projectionLookup_count (r := Nat.clog 2 D) (w := w) B π

end ResidueEntryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryOutputEvaluation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryOutput

open ExactQuantumFactoring BooleanNetwork BitArithmetic VPVNP
open ResidueEntryInput ResidueEntryField ResidueEntryVerifierCore ResidueFourier ResidueBox
open scoped Classical

variable {σ J ι E K : Type*} [Fintype σ] [Fintype J] [Fintype ι]
  [Field E] [Field K] [Fintype K] {idx D m d w b p gates : ℕ}
  [Fact p.Prime] [Algebra (ZMod p) K]

/-- For fixed query data and arbitrary binary guesses, the common verifier
accepts exactly when the final word is below the projected interpolation
summand. Out-of-range limbs and zero grid points give value zero. -/
theorem build_eval_scalar (hp : p < 2^w) (hb : b ≤ w) (B : Module.Basis (Fin d) (ZMod p) K)
    (φ : E →+* K) (basis : Fin D → E) (π : Fin D → K →ₗ[ZMod p] ZMod p)
    (C : Circuit K (GadgetInput σ idx J m) gates) (q H width : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (a : E)
    (e μ k : Exponent σ) (row col : Fin D) (δ : J → ℕ)
    (hc : ∀ x : Option σ → Kˣ, C.eval id
        (Sum.elim (queryAssignment q H width idx x (ResidueIndex.encode idx H e μ k) 1 (φ (basis row)))
          (fun (j,i) => if (δ j).testBit i.val then 1 else 0)) =
        pathSummand φ q g a (basis row) e μ k x)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    (build B hp C (fieldNet q H width B (φ ∘ basis)) (valid p) yNet (project w B π)).eval
        (number (Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y))) = true ↔
      value y < (packedValue B (fun x => π col
        (pathSummand φ q g a (basis row) e μ k x))
        (fun i => limbWords d w (grid i))).val := by
  let query := encodeQuery idx H m e μ k row col δ
  let raw := number (Sum.elim query (encodeGuess grid y))
  let inputs := fieldNet (σ := σ) (idx := idx) (J := J) (m := m) (w := w) (b := b) q H width B (φ ∘ basis)
  let C' := build B hp C inputs (valid p) yNet (project w B π)
  let f (x : Option σ → Kˣ) : GadgetInput σ idx J m → K := Sum.elim
    (queryAssignment q H width idx x (ResidueIndex.encode idx H e μ k) 1 (φ (basis row)))
    (fun (j,i) => if (δ j).testBit i.val then (1 : K) else 0)
  let R (x : Option σ → Kˣ) := pathSummand φ q g a (basis row) e μ k x
  let limbs (i : Option σ) := limbWords d w (grid i)
  have guard := valid_eval hp query grid y
  have hg (hv : ∀ i, validLimbs p (limbs i)) (x : Option σ → Kˣ)
      (hx : ∀ i, (x i : K) = unpackScalar B (limbs i)) :
      C'.eval raw = true ↔ value y < (π col (R x)).val := by
    have hh := build_eval B hp hb C inputs (valid p) yNet (project w B π) raw (f x) (π col (R x))
      (fun _ => fieldNet_represents_valid q H width hp B (φ ∘ basis) e μ k row col δ grid y x hv hx)
      (fun _ z hz => (project_eval hp B π H e μ k row col δ grid y z _ hz).trans
        (congrArg (fun a => (π col a).val) (hc x)))
    rw [yNet_eval query grid y] at hh
    exact hh.trans (and_iff_right (guard.mpr hv))
  change C'.eval raw = true ↔ value y < (packedValue B (fun x => π col (R x)) limbs).val
  rw [packedValue]
  split
  next hv => exact hg hv _ (fun _ => rfl)
  next hv =>
    have h := build_eval B hp hb C inputs (valid p) yNet (project w B π) raw
      (fun _ => 0) 0 (fun ok => (hv (guard.mp ok)).elim) (fun ok => (hv (guard.mp ok)).elim)
    exact h.trans (by simp)

end ResidueEntryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryInputWidths
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryInput

open ResidueFourier ResidueEntryField ExactQuantumFactoring

variable {σ J : Type*} {idx D m d w b : ℕ}

/-- The fixed input consists of three offset exponent vectors, two addresses and the
gadget multiplicity words. -/
theorem query_card [Fintype σ] [Fintype J] :
    Fintype.card (Query σ idx D J m) =
      3*(Fintype.card (Option σ)*idx) + 2*Nat.clog 2 D + Fintype.card J*m := by
  simp [Query,ResidueIndex.Raw,Nat.add_assoc]

/-- The guess uses exactly one binary field register per coordinate and one threshold. -/
theorem guess_card [Fintype σ] :
    Fintype.card (Guess σ d w b) = Fintype.card (Option σ)*(d*w)+b := by
  simp [Guess]

/-- Exact arity of the shared entry verifier. -/
theorem input_card [Fintype σ] [Fintype J] :
    Fintype.card (Input σ idx D J m d w b) =
      (3*(Fintype.card (Option σ)*idx) + 2*Nat.clog 2 D + Fintype.card J*m) +
      (Fintype.card (Option σ)*(d*w)+b) := by
  unfold Input
  rw [Fintype.card_sum, query_card, guess_card]

end ResidueEntryInput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryBudget

open VPVNP ResidueFourier ResidueEntryField ResidueEntryInput

/-- Arity counts the exact number of live field input registers. -/
theorem gadget_card (σ J : Type*) [Fintype σ] [Fintype J] (idx m : ℕ) :
    Fintype.card (GadgetInput σ idx J m) = fieldArity (Fintype.card (Option σ)) idx (Fintype.card J) m := by
  simp only [GadgetInput,EntryInput,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,fieldArity]

/-- A valid upper bound for the field DAG may replace its actual gate count. -/
theorem jointBudget_mono_dag (h idx D d w labels m : ℕ) {k k' : ℕ} (hk : k ≤ k') :
    jointBudget h idx D d w labels m k ≤ jointBudget h idx D d w labels m k' := by
  unfold jointBudget
  gcongr

/-- Polynomial counts of coordinates, bits and labels give polynomial public input width. -/
theorem polynomiallyBounded_queryWidth {h idx D labels m : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hi : PolynomiallyBounded idx) (hD : PolynomiallyBounded D)
    (hL : PolynomiallyBounded labels) (hm : PolynomiallyBounded m) :
    PolynomiallyBounded fun n => queryWidth (h n) (idx n) (D n) (labels n) (m n) :=
  (((PolynomiallyBounded.const 3).mul (hh.mul hi)).add ((PolynomiallyBounded.const 2).mul hD.clog)).add (hL.mul hm)

/-- The full tuple of guesses has polynomial bit length. -/
theorem polynomiallyBounded_guessWidth {h d w b : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hd : PolynomiallyBounded d) (hw : PolynomiallyBounded w)
    (hb : PolynomiallyBounded b) :
    PolynomiallyBounded fun n => guessWidth (h n) (d n) (w n) (b n) :=
  (hh.mul (hd.mul hw)).add hb

/-- The arithmetic gate bound is polynomial in the chart gate count, dimensions and
binary widths of the extraction power, interpolation field and input multiplicities. -/
theorem polynomiallyBounded_gadgetBudget {charts h s qBits fieldBits idx labels m : ℕ → ℕ}
    (hc : PolynomiallyBounded charts) (hh : PolynomiallyBounded h) (hs : PolynomiallyBounded s)
    (hq : PolynomiallyBounded qBits) (hf : PolynomiallyBounded fieldBits) (hi : PolynomiallyBounded idx)
    (hL : PolynomiallyBounded labels) (hm : PolynomiallyBounded m) :
    PolynomiallyBounded fun n => gadgetBudget (charts n) (h n) (s n) (qBits n) (fieldBits n)
      (idx n) (labels n) (m n) :=
  ((polynomiallyBounded_entryGateBudget hc hh hs hq hf hi).add
    (hL.mul (((PolynomiallyBounded.const 5).mul hm).add (PolynomiallyBounded.const 1)))).add
    (PolynomiallyBounded.const 1)

/-- Polynomial Boolean cost of an extension-field step, including the multiplication table. -/
theorem polynomiallyBounded_stepCost {d w : ℕ → ℕ}
    (hd : PolynomiallyBounded d) (hw : PolynomiallyBounded w) :
    PolynomiallyBounded fun n => stepCost (d n) (w n) := by
  refine ((PolynomiallyBounded.const 20000).mul (((hd.add hw).add (.const 2)).pow 6)).of_le ?_
  intro n
  exact stepCost_le (Nat.le_add_right _ _) (by omega : w n ≤ d n + w n + 1)

/-- Polynomiality of the complete checker gate budget. -/
theorem polynomiallyBounded_jointBudget {h idx D d w labels m dag : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hi : PolynomiallyBounded idx) (hD : PolynomiallyBounded D)
    (hd : PolynomiallyBounded d) (hw : PolynomiallyBounded w) (hL : PolynomiallyBounded labels)
    (hm : PolynomiallyBounded m) (hg : PolynomiallyBounded dag) :
    PolynomiallyBounded fun n => jointBudget (h n) (idx n) (D n) (d n) (w n) (labels n) (m n) (dag n) := by
  let c := PolynomiallyBounded.const
  let ar := (hh.add ((hh.mul hi).add (c 3))).add (hL.mul hm)
  let dw := hd.mul hw
  let limb := (c 2000).mul ((hw.add (c 1)).pow 2)
  let sw := (c 49).mul hw
  let guard := (hh.mul ((((hd.mul (sw.add (c 9))).add (hd.mul (sw.add (c 12)))).add (c 3)).add (c 1))).add (c 1)
  let proj := ResidueEntryBasis.polynomiallyBounded_lookupBudget hD hw hD.clog
    (hw.add (hd.mul ((hw.add limb).add limb)))
  let ins := ResidueEntryInput.polynomiallyBounded_budget hh hi hD hd hw
  exact (((((((ar.mul dw).mul ins).add (hg.mul (polynomiallyBounded_stepCost hd hw))).add
    (dw.mul hw)).add guard).add proj).add sw).add (c 9)

end ResidueEntryBudget

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryBudgetJoint
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryBudget

open VPVNP ResidueFourier ResidueEntryInput ResidueEntryOutput ResidueEntryVerifierCore
open ExactQuantumFactoring BooleanNetwork ResidueEntryField

variable {σ J K : Type*} [Fintype σ] [Fintype J] [Field K]
  {idx D d w m b p dag : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

/-- Bound the actual numbered tape verifier using its gate-free grid, threshold and
column address routing, the index preprocessor, and the shared arithmetic DAG. -/
theorem joint_count (q H width : ℕ) (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K (GadgetInput σ idx J m) dag) (u : Fin D → K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) :
    (verifier B hp C (fieldNet (b := b) q H width B u) (valid p) yNet (project w B π)).net.count ≤
      jointBudget (Fintype.card (Option σ)) idx D d w (Fintype.card J) m dag := by
  let h := Fintype.card (Option σ)
  have hb := build_count B hp C (fieldNet (b := b) q H width B u)
    (valid p) yNet (project w B π) (ResidueEntryInput.budget h idx D d w) (fieldNet_count q H width B u)
  have hv := valid_count (σ := σ) (idx := idx) (D := D) (J := J) (m := m)
    (d := d) (w := w) (b := b) p
  have hπ := project_count (σ := σ) (idx := idx) (J := J) (m := m) (b := b) (w := w) B π
  simp only [yNet_count,Nat.add_zero,gadget_card] at hb
  apply hb.trans
  dsimp only [jointBudget,guardBudget,projectBudget,h]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_left hv _) hπ) _) _

end ResidueEntryBudget

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryVerifier
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifier

open ResiduePins ResidueFourier ResidueBox ResidueIndex ResidueEntryInput ResidueEntryBudget
open ResidueEntryOutput ResidueEntryVerifierCore ResidueEntryField
open VPVNP ExactQuantumFactoring
open scoped BigOperators Classical

variable {σ ι J E K : Type*} [Fintype σ] [Fintype ι] [Fintype J] [Field E] [Field K] [Fintype K]
variable {p idx D d w m : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- Count the accepted tapes of any field DAG giving the true summand at a fixed query. -/
theorem counted_scalar (BE : Module.Basis (Fin D) (ZMod p) E) (BK : Module.Basis (Fin d) (ZMod p) K)
    (φ : E →ₐ[ZMod p] K) (π : Fin D → K →ₗ[ZMod p] ZMod p)
    (hπ : ∀ j, (π j).comp φ.toLinearMap = BE.coord j)
    (hp : p < 2^w) (q H width : ℕ) (hq : 0 < q) (g : ι → MvPolynomial (Option σ) E)
    (hwidth : (q-1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ) (a : E)
    {gates : ℕ} (C : Circuit K (GadgetInput σ idx J m) gates) (i j : Index (Fin D) σ H)
    (μ : Exponent σ) (δ : J → ℕ)
    (hc : ∀ x : Option σ → Kˣ, C.eval id (Sum.elim
      (queryAssignment q H width idx x (ResidueIndex.encode idx H i.2.val μ j.2.val) 1 (φ (BE i.1)))
      (fun (l,b) => if (δ l).testBit b.val then 1 else 0)) =
        pathSummand φ q g a (BE i.1) i.2.val μ j.2.val x) :
    let b := Nat.clog 2 p
    let query := encodeQuery idx H m i.2.val μ j.2.val i.1 j.1 δ
    let F := build BK hp C (fieldNet (b := b) q H width BK (φ ∘ BE)) (valid p) yNet (project w BK π)
    (∑ guess : Guess σ d w b → Bool, if F.eval (number (Sum.elim query guess)) then
      (1 : ZMod p) else 0) = weights BE H q hq g (.id E) μ a i j := by
  intro b query F
  let R (x : Option σ → Kˣ) := π j.1 (pathSummand φ q g a (BE i.1) i.2.val μ j.2.val x)
  let S (z : Option σ → LimbWords d w) (y : Fin (2^b)) : ZMod p :=
    if y.val < (packedValue BK R z).val then 1 else 0
  let e := guessEquiv σ d w b
  have hb : b ≤ w := Nat.clog_le_of_le_pow hp.le
  have hbit (z : Option σ → LimbWords d w) (y : Fin (2^b)) :
      (if F.eval (number (Sum.elim query (e.symm (z,y)))) then (1 : ZMod p) else 0) = S z y := by
    let grid := fun s => (limbWords d w).symm (z s)
    let bits := ((bitsEquiv b).trans BitVec.equivFin.toEquiv).symm y
    have hv := build_eval_scalar hp hb BK φ.toRingHom BE π C q H width g a i.2.val μ j.2.val
      i.1 j.1 δ hc grid bits
    have hval : value bits = y.val := congrArg Fin.val
      (((bitsEquiv b).trans BitVec.equivFin.toEquiv).apply_symm_apply y)
    have he : F.eval (number (Sum.elim query (e.symm (z,y)))) = true ↔
        y.val < (packedValue BK R z).val := by
      rw [show e.symm (z,y) = encodeGuess grid bits from rfl]
      dsimp only [F, query, R]
      simp only [hval, grid, Equiv.apply_symm_apply] at hv
      exact hv
    exact if_congr he rfl rfl
  calc
    _ = ∑ zy : (Option σ → LimbWords d w) × Fin (2^b), S zy.1 zy.2 := by
      rw [← e.symm.sum_comp (fun guess =>
        if F.eval (number (Sum.elim query guess)) then (1 : ZMod p) else 0)]
      exact Finset.sum_congr rfl fun zy _ => hbit zy.1 zy.2
    _ = ∑ z, ∑ y, S z y := Fintype.sum_prod_type _
    _ = _ := (packed_entry_count BK hp.le φ (BE.coord j.1) (π j.1) (hπ j.1) q hq g
      a (BE i.1) i.2.val μ j.2.val hwidth).symm

/-- A single shared binary network for all pins, exponents and gadget products. Its accepting
path count, reduced in the prime field, is the specified entry of the matrix in (10.1). -/
theorem exists_reader_network (BE : Module.Basis (Fin D) (ZMod p) E) (BK : Module.Basis (Fin d) (ZMod p) K)
    (φ : E →ₐ[ZMod p] K) (hp : p < 2 ^ w) (q H width s : ℕ) (hq : 0 < q)
    (hidx : 2*H*q+3*H+q+width+1 < 2^idx) (g : ι → MvPolynomial (Option σ) E)
    (hdeg : width = (q-1) * ∑ t, (g t).totalDegree) (hfield : width < Fintype.card Kˣ)
    (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    let h := Fintype.card (Option σ)
    let b := Nat.clog 2 p
    let dag := gadgetBudget (Fintype.card ι) h s (q-1).size (Fintype.card Kˣ-1).size
      idx (Fintype.card J) m
    ∃ N : BooleanNetwork (Fintype.card (Input σ idx D J m d w b)) 1,
      N.net.count ≤ jointBudget h idx D d w (Fintype.card J) m dag ∧
        ∀ (i j : Index (Fin D) σ H) (μ : Exponent σ), Fits H μ →
        ∀ δ : J → ℕ, (∀ l, δ l < 2^m) →
          (∑ guess : Guess σ d w b → Bool, if N.eval (number (Sum.elim
            (encodeQuery idx H m i.2.val μ j.2.val i.1 j.1 δ) guess)) 0 then
              (1 : ZMod p) else 0) =
          weights BE H q hq g (.id E) μ (∏ l, gadgets l ^ δ l) i j := by
  intro h b dag
  choose π hπ using fun j => exists_coordinate_extension p φ (BE.coord j)
  obtain ⟨k, hk, C, hC⟩ := exists_gadgetEntryCircuit φ.toRingHom q H width idx s m hq hidx g hdeg hg gadgets
  let N := verifier BK hp C (fieldNet (b := b) q H width BK (φ ∘ BE)) (valid p) yNet (project w BK π)
  refine ⟨N, (joint_count (b := b) q H width BK hp C (φ ∘ BE) π).trans
    (jointBudget_mono_dag h idx D d w (Fintype.card J) m hk), ?_⟩
  intro i j μ hm δ hδ
  have hs := counted_scalar BE BK φ π hπ hp q H width hq g (hdeg ▸ hfield) (∏ l, gadgets l ^ δ l) C i j μ δ
    (fun x => hC (BE i.1) i.2.val μ j.2.val (fits_of_inBox i.2.property) hm
      (fits_of_inBox j.2.property) x δ hδ)
  simpa only [build, Transcript.circuit_eval] using hs

end ResidueEntryVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryBudgetFamily
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryBudget

open VPVNP ResidueEntryField

/-- If the coefficient field embeds in the interpolation field, both basis dimensions
and the modulus fit the one interpolation-field bit bound. -/
theorem field_dimensions {p D d : ℕ} [Fact p.Prime] {E K : Type*} [Field E] [Field K]
    [Fintype E] [Fintype K] [Algebra (ZMod p) E] [Algebra (ZMod p) K] (φ : E →+* K)
    (B₀ : Module.Basis (Fin D) (ZMod p) E) (B : Module.Basis (Fin d) (ZMod p) K) :
    D ≤ Nat.clog 2 (Fintype.card K) ∧ d ≤ Nat.clog 2 (Fintype.card K) ∧ p ≤ Fintype.card K := by
  have hk := Nat.le_pow_clog Nat.one_lt_two (Fintype.card K)
  have he := (Fintype.card_le_of_injective φ φ.injective).trans hk
  exact ⟨(dimensions_le B₀ he).1,(dimensions_le B hk).1,by
    simpa only [ZMod.card] using Fintype.card_le_of_injective _ (algebraMap (ZMod p) K).injective⟩

end ResidueEntryBudget

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryReaderExtension
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifier

open ExactQuantumFactoring Module ResidueFourier ResidueBox ResiduePins
open ResidueEntryInput ResidueEntryBudget ResidueIndex VPVNP
open scoped BigOperators Classical

universe u

private theorem gridField (E : Type u) [Field E] [Fintype E] (width : ℕ) :
    ∃ (K : Type u) (_ : Field K) (_ : Fintype K) (_ : E →+* K),
      width < Nat.card Kˣ ∧ Nat.card K ≤ Fintype.card E * (width + 1) := by
  obtain ⟨K, hfinite, hw, hcard⟩ := exists_interpolation_field E width
  let _ : Fintype K := Fintype.ofFinite K
  exact ⟨↥K, inferInstance, inferInstance, algebraMap E K, hw, hcard⟩

/-- A bounded interpolation field with a numbered prime-field basis. This same field
can serve either the arbitrary scalar encoding or the gadget-product encoding. -/
theorem exists_bounded_grid_basis {E : Type u} [Field E] [Fintype E] (p : ℕ) [Fact p.Prime]
    [CharP E p] [Algebra (ZMod p) E] {D : ℕ} (BE : Basis (Fin D) (ZMod p) E) (width : ℕ) :
    ∃ (K : Type u) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod p) K),
      ∃ (_ : E →ₐ[ZMod p] K) (d : ℕ) (_ : Basis (Fin d) (ZMod p) K),
      width < Fintype.card Kˣ ∧ Fintype.card K ≤ Fintype.card E * (width+1) ∧
      D ≤ Nat.clog 2 (Fintype.card K) ∧ d ≤ Nat.clog 2 (Fintype.card K) ∧ p ≤ Fintype.card K := by
  obtain ⟨K, hK, hfinite, ιK, hwidth', hcard⟩ := gridField E width
  rw [Nat.card_eq_fintype_card] at hwidth' hcard
  let _ : CharP K p := charP_of_injective_ringHom ιK.injective p
  let _ : Algebra (ZMod p) K := ZMod.algebra _ _
  let φ : E →ₐ[ZMod p] K := { ιK with
    commutes' := DFunLike.congr_fun (RingHom.ext_zmod (ιK.comp (algebraMap _ _)) _) }
  let BK := gridBasis p K
  exact ⟨K, hK, hfinite, inferInstance, φ, _, BK, hwidth', hcard, field_dimensions φ.toRingHom BE BK⟩

/-- Choose the actual interpolation extension, the limb basis and the common reader
before all basis and box indices. The resulting AND/NOT network has a resource bound
depending only on ground-field, degree, width and circuit-size parameters. -/
theorem exists_reader_over_base {σ ι J E : Type*} [Fintype σ] [Fintype ι] [Fintype J]
    [Field E] [Fintype E] (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E]
    {D : ℕ} (BE : Basis (Fin D) (ZMod p) E) (q H s m : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    GadgetEntryReader BE q hq H s g m gadgets := by
  unfold GadgetEntryReader
  intro width idx h b w
  obtain ⟨K, hK, hfinite, hAlgebra, φ, d, BK, hwidth', hcard, hD, hd, hpN⟩ :=
    exists_bounded_grid_basis p BE width
  let N := Fintype.card K
  have hsize : Fintype.card Kˣ = N-1 := Fintype.card_units K
  have hp : p < 2^w := (ResidueEntryField.dimensions_le BK (Nat.le_pow_clog Nat.one_lt_two N)).2.2
  obtain ⟨c, hc, hcount⟩ := exists_reader_network (m := m) BE BK φ hp q H width s hq
    (workWidth_fit q H width) g rfl hwidth' hg gadgets
  refine ⟨N, hcard, hsize ▸ hwidth', _, hD, hd, hpN, c, ?_, hcount⟩
  rw [← hsize]; exact hc

end ResidueEntryVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryScalar
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifier

open ResiduePins ResidueFourier ResidueBox ResidueIndex ResidueEntryInput ResidueEntryBudget
open ResidueEntryOutput ResidueEntryVerifierCore ResidueEntryField
open VPVNP ExactQuantumFactoring MvPolynomial
open scoped BigOperators Classical

/-- Reconstruct the natural numeral inside the ring, in any characteristic. -/
theorem binaryValue_bits {R : Type*} [CommRing R] (m n : ℕ) (h : n < 2^m) :
    binaryValue m (fun i => if n.testBit i.val then (1 : R) else 0) = n := by
  induction m generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [binaryValue, hn]
  | succ m ih =>
    let k := n >>> 1
    have hk : k < 2 ^ m := by rw [pow_succ] at h; exact (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    have hbits : (fun i : Fin (m+1) => if n.testBit i.val then (1:R) else 0) ∘ Fin.succ =
        (fun i => if k.testBit i.val then 1 else 0) := by
      funext i; simp [k, Nat.testBit_shiftRight, Nat.add_comm]
    have ht := n.bit_testBit_zero_shiftRight_one
    change Nat.bit (n.testBit 0) k = n at ht
    rw [binaryValue, hbits, ih _ hk]
    cases hbit : n.testBit 0 <;> simp [hbit, Nat.bit] at ht ⊢ <;> rw [← ht] <;> push_cast <;> ring

/-- Formal evaluation commutes with binary reconstruction. -/
theorem map_binaryValue {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (m : ℕ) (b : Fin m → R) :
    φ (binaryValue m b) = binaryValue m (φ ∘ b) := by
  induction m with
  | zero => simp [binaryValue]
  | succ m ih => simp [binaryValue, ih, Function.comp_assoc, map_ofNat]

private theorem size_binaryValue {R σ : Type*} [CommRing R] (m : ℕ) (x : Fin m → σ) :
    circuitSize (binaryValue m (fun i => X (x i) : Fin m → MvPolynomial σ R)) ≤ 2*m := by
  induction m with
  | zero => simpa only [binaryValue, Nat.mul_zero, map_zero] using (circuitSize_C (σ := σ) (0:R)).le
  | succ m ih =>
    rw [binaryValue]
    let V := binaryValue m (fun i => (X (x i.succ) : MvPolynomial σ R))
    have hv : circuitSize V ≤ 2*m := ih (x ∘ Fin.succ)
    have hm := circuitSize_binOp_le .mul (C (2:R)) V
    have ha := circuitSize_binOp_le .add (C (2:R) * V) (X (x 0))
    simp only [BinOp.apply, circuitSize_C, circuitSize_X, Nat.zero_add, Nat.add_zero] at hm ha
    change circuitSize ((2 : MvPolynomial σ R) * V + X (x 0)) ≤ 2*(m+1)
    have bound : circuitSize (C (2:R) * V + X (x 0)) ≤ 2*(m+1) := by omega
    simpa only [map_ofNat] using bound

variable {σ ι E K : Type*} [Fintype σ] [Fintype ι] [Field E] [Field K] [Fintype K]
variable {p idx D d w : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

omit [Fintype K] [Algebra (ZMod p) K] in
private theorem scalar_size (σ : Type*) (idx m : ℕ) (BE : Module.Basis (Fin D) (ZMod p) E)
    (φ : E →+* K) : circuitSize (scalarPolynomial σ idx m BE φ) ≤ D*(2*m+2) := by
  let term := fun j : Fin D => C (φ (BE j)) * binaryValue m
    (fun i => (X (.inr (j,i)) : MvPolynomial (GadgetInput σ idx (Fin D) m) K))
  have size_term (j : Fin D) : circuitSize (term j) ≤ 2*m+1 := by
    apply (circuitSize_binOp_le .mul ..).trans
    rw [circuitSize_C, Nat.zero_add]
    exact Nat.add_le_add_right (size_binaryValue m _) 1
  have size_sum (s : Finset (Fin D)) : circuitSize (∑ j ∈ s, term j) ≤ s.card*(2*m+2) := by
    induction s using Finset.induction_on with
    | empty => simpa using (circuitSize_C (σ := GadgetInput σ idx (Fin D) m) (0:K)).le
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, Nat.add_mul, one_mul]
      have := size_term j
      exact (circuitSize_binOp_le .add ..).trans (by omega)
  simpa only [scalarPolynomial, term, Finset.card_univ, Fintype.card_fin] using size_sum Finset.univ

omit [Fintype σ] [Fintype K] [Algebra (ZMod p) K] in
private theorem scalar_eval (idx m : ℕ) (BE : Module.Basis (Fin D) (ZMod p) E) (φ : E →+* K)
    (a : E) (hm : p ≤ 2^m) (z : GadgetInput σ idx (Fin D) m → K)
    (hz : ∀ j i, z (.inr (j,i)) = if (BE.coord j a).val.testBit i.val then 1 else 0) :
    eval z (scalarPolynomial σ idx m BE φ) = φ a := by
  rw [scalarPolynomial, map_sum]
  conv_rhs => rw [← BE.sum_repr a, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, eval_C, map_binaryValue]
  have e : eval z ∘ (fun i : Fin m => X (.inr (j,i))) =
      (fun i => if (BE.coord j a).val.testBit i.val then 1 else 0) := by
    funext i; rw [Function.comp_apply, eval_X, hz]
  rw [e, binaryValue_bits m _ ((ZMod.val_lt _).trans_le hm)]
  change φ (BE j) * ((BE.coord j a).val : K) = φ (BE.coord j a • BE j)
  have hs : BE.coord j a • BE j = ((BE.coord j a).val : E) * BE j := by
    rw [Algebra.smul_def, ← map_natCast (algebraMap (ZMod p) E), ZMod.natCast_zmod_val]
  rw [hs, map_mul, map_natCast, mul_comm]

omit [Algebra (ZMod p) K] in
/-- One shared field circuit works for all additive-coordinate encodings of a coefficient,
all basis rows and all exponents. -/
theorem exists_scalar_dag (BE : Module.Basis (Fin D) (ZMod p) E) (φ : E →+* K)
    (q H width idx s m : ℕ) (hq : 0 < q) (hm : p ≤ 2^m)
    (hw : 2*H*q+3*H+q+width+1 < 2^idx) (g : ι → MvPolynomial (Option σ) E)
    (hwidth : width = (q-1) * ∑ t, (g t).totalDegree) (hg : ∀ t, circuitSize (g t) ≤ s) :
    ∃ n ≤ entryGateBudget (Fintype.card ι) (Fintype.card (Option σ)) s (q-1).size
        (Fintype.card Kˣ-1).size idx + D*(2*m+2)+1,
      ∃ c : Circuit K (GadgetInput σ idx (Fin D) m) n, ∀ a b : E, ∀ e μ k : Exponent σ,
        Fits H e → Fits H μ → Fits H k → ∀ x : Option σ → Kˣ,
        c.eval id (Sum.elim (queryAssignment q H width idx x (encode idx H e μ k) 1 (φ b))
          (fun (j,i) => if (BE.coord j a).val.testBit i.val then 1 else 0)) =
          pathSummand φ q g a b e μ k x := by
  let A := GadgetInput σ idx (Fin D) m
  let S := scalarPolynomial σ idx m BE φ
  obtain ⟨n, hn, c, hc⟩ := exists_rawEntryCircuit φ q H width idx s hq hw g hwidth hg
  let c' := c.subst (fun i => Sum.inl (Sum.inl i : A)) id
  obtain ⟨r, hr⟩ := circuitSize_spec S
  refine ⟨n+circuitSize S+1, Nat.add_le_add_right (Nat.add_le_add hn (scalar_size σ idx m BE φ)) _,
    c'.combine .mul r, ?_⟩
  intro a b e μ k he hμ hk x
  let y := queryAssignment q H width idx x (encode idx H e μ k) (1:K) (φ b)
  let z := Sum.elim y (fun j : Fin D × Fin m => if (BE.coord j.1 a).val.testBit j.2.val then (1:K) else 0)
  have hbase : c'.eval id z = pathSummand φ q g 1 b e μ k x := by
    simp only [c', Circuit.eval_subst, Sum.elim_inl]
    change c.eval id (queryAssignment q H width idx x (encode idx H e μ k) (1:K) (φ b)) = _
    simpa only [map_one] using hc 1 b e μ k he hμ hk x
  have hscalar : r.eval id z = φ a := by
    trans eval z r.polynomial
    · rw [Circuit.polynomial, Circuit.eval_hom]
      congr 1 <;> funext i <;> simp
    · rw [hr]
      exact scalar_eval idx m BE φ a hm z (fun _ _ => rfl)
  change (c'.combine .mul r).eval id z = _
  rw [Circuit.eval_combine, hbase, hscalar]
  simp only [BinOp.apply, pathSummand, map_one, one_mul]
  split_ifs <;> ring

end ResidueEntryVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalUniformResources
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP Filter
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- Ruling out the floored candidate circuit at every sufficiently large
length gives the stretch theorem's real-valued inequality for those lengths. -/
theorem stretch_bound_of_exclusion (F : Type*) [Field F] (σ : ℝ)
    (excluded : ∀ᶠ n : ℕ in atTop,
      ¬ BorderApprox n (stretch σ n) (map (Int.castRingHom F) (Pstar n))) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^σ) ≤ borderSize n (map (Int.castRingHom F) (Pstar n)) := by
  filter_upwards [excluded] with n h
  by_contra! hsmall
  exact h (borderSize_le_iff.mp (Nat.le_floor hsmall.le))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM RoutingISA ResiduePins ResidueBox ResidueIndex ResidueFourier
open ResidueEntryInput ResidueEntryBudget ResidueEntryField Diagonal ExactQuantumFactoring
open scoped BigOperators Classical

variable {h p idx D d w m pin tally : ℕ} {ι J E K : Type*} [Fintype ι] [Fintype J]
  [Field E] [Field K] [Fintype K] [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

set_option maxHeartbeats 2000000 in
/-- Count of the actual native accepting paths on two external pin strings and the
serialized natural-valued team subtotals. The right side vanishes for any rejected
pin. A single choice of the polynomial-size advised circuit covers all inputs,
initial scratch and admissible memory placements. -/
theorem exists_physical_entry (BE : Module.Basis (Fin D) (ZMod p) E)
    (BK : Module.Basis (Fin d) (ZMod p) K) (φ : E →ₐ[ZMod p] K)
    (hp : p < 2^w) (q H width s : ℕ) (hq : 0 < q) (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin)
    (hidx : 2*H*q+3*H+q+width+1 < 2^idx) (g : ι → MvPolynomial (Option (Fin h)) E)
    (hdeg : width = (q-1) * ∑ t, (g t).totalDegree) (hfield : width < Fintype.card Kˣ)
    (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    let b := Nat.clog 2 p
    let G := Guess (Fin h) d w b
    let P := Board.Physical h pin tally J
    let I := Input (Fin h) idx D J m d w b
    let h' := Fintype.card (Option (Fin h))
    let dag := gadgetBudget (Fintype.card ι) h' s (q-1).size (Fintype.card Kˣ-1).size idx (Fintype.card J) m
    let T := jointBudget h' idx D d w (Fintype.card J) m dag
    ∃ k ≤ boardBudget h idx D m pin (Fintype.card I) T,
      ∃ C : BooleanTranscript.Circuit (Fin (Fintype.card (P ⊕ G))) k,
        ∀ (W : ℕ) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8)
          (base advice : ℕ) (state : Bank W) (mem : Memory W),
        gateBase base (Fintype.card P) (Fintype.card G) + k ≤ advice → advice+3*k < 2^W →
        ∀ (row col : Fin ((h+2)*pin) → Bool) (μ : Fin h →₀ ℕ) (δ : J → ℕ),
          Fits H (parameterShift μ) → (∀ i, μ i < 2^tally) →
          (∀ l, δ l < 2^m) → (∀ l, δ l < 2^tally) →
          let codec := boxPinCodec h hβ hH
          let raw := Board.physicalInput (tally := tally) row col μ δ
          (Nat.card (typedPaths (G := G) pub mac base advice C raw state mem) : ZMod p) =
            (codec.decode row).elim 0 fun i => (codec.decode col).elim 0 fun j =>
              weights BE H q hq g (.id E) (parameterShift μ) (∏ l, gadgets l ^ δ l) i j := by
  intro b G P I h' dag T
  obtain ⟨N,hn,hcount⟩ := ResidueEntryVerifier.exists_reader_network (idx := idx) (m := m) BE BK φ hp q H width s
    hq hidx g hdeg hfield hg gadgets
  let A : BooleanNetwork (Fintype.card (P ⊕ G)) 1 := Board.guarded H N
  let C := Transcript.circuit A 0
  refine ⟨A.net.count,?_,C,?_⟩
  · have hb : N.net.count ≤ T := hn
    exact (Board.guarded_count H N).trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right hb _) _) _)
  intro W pub mac base advice state mem hspace hlim row col μ δ hm hu hd ht codec raw
  have hc := typed_count (Q := P) (G := G) pub mac base advice C raw state mem ⟨hspace,hlim⟩
  have cc := congrArg (fun z : ℤ => (z : ZMod p)) hc
  push_cast at cc
  refine cc.trans ?_
  simp only [C, Transcript.circuit_eval]
  have valueAt (y : G → Bool) := Board.guarded_eval hβ hH N row col μ δ hu ht y
  have val' (y : G → Bool) :
      A.eval (Sum.elim raw y ∘ (Fintype.equivFin (P ⊕ G)).symm) 0 =
      (codec.decode row).elim false fun i => (codec.decode col).elim false fun j =>
        N.eval (number (Sum.elim (encodeQuery idx H m i.2.val (parameterShift μ) j.2.val i.1 j.1 δ) y)) 0 := valueAt y
  simp_rw [val']
  cases er : codec.decode row with
  | none => simp
  | some i =>
    cases ec : codec.decode col with
    | none => simp
    | some j =>
      simp only [Option.elim_some]
      refine Eq.trans ?_ (hcount i j (parameterShift μ) hm δ hd)
      exact Finset.sum_congr (Finset.ext (fun _ => by simp)) (fun _ _ => rfl)

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMSources
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM RoutingISA ResidueEntryInput

variable {h pin tally w : ℕ} {J : Type*} [Fintype J]

/-- Every operand in the gather list reads its prescribed bit directly from
one of the two delivered pin fields or the contiguous native tally output. -/
theorem sourceAddress_value (m : Memory w) (row col tallies : ℕ)
    (r c : Fin ((h+2)*pin) → Bool) (μ : Fin h → ℕ) (δ : J → ℕ)
    (hr : ∀ j, m (row+j.val) = wordBit w (r j))
    (hc : ∀ j, m (col+j.val) = wordBit w (c j))
    (hm : ∀ (i : Fin h) (j : Fin tally), m (tallies+i.val*tally+j.val) = wordBit w ((μ i).testBit j.val))
    (hd : ∀ (l : J) (j : Fin tally),
      m (tallies+(h+(Fintype.equivFin J l).val)*tally+j.val) = wordBit w ((δ l).testBit j.val)) :
    ∀ i : Fin (Fintype.card (Board.Physical h pin tally J)),
      m (sourceAddress row col tallies ((Fintype.equivFin _).symm i)) =
        wordBit w (number (Board.physicalInput r c μ δ) i) := by
  intro i
  obtain ⟨a,rfl⟩ := (Fintype.equivFin (Board.Physical h pin tally J)).surjective i
  simp only [number,Function.comp_apply,Equiv.symm_apply_apply]
  rcases a with ⟨s,j⟩ | ⟨i | l,j⟩
  · cases s
    · exact hr j
    · exact hc j
  · exact hm i j
  · exact hd l j

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueReaderRates
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueRates

open VPVNP ResidueEntryBudget ResidueIndex DiagonalResidueRAM

theorem stagedCharge_le {x : ReaderSizes} {k : ℕ} (hk : k ≤ x.boardGates) :
    x.stagedCharge k ≤ readerCharge x := by
  dsimp only [readerCharge, ReaderSizes.stagedCharge]
  gcongr

private theorem pred_bits_le {n M : ℕ} (h : n ≤ 2^M) : (n-1).size ≤ M := by
  apply Nat.size_le.mpr
  have := pow_pos (by decide : 0 < 2) M
  omega

private theorem boxCharge_polynomial (f : ∀ n, InputBox n) :
    PolynomiallyBounded (fun n => readerCharge (sizesOfBox (f n))) := by
  let small (j : Fin 9) (n : ℕ) := ((f n).1 j).val
  let large (j : Fin 5) (n : ℕ) := ((f n).2 j).val
  have sm (j) : PolynomiallyBounded (small j) := PolynomiallyBounded.id.of_le
    (fun n => Nat.le_of_lt_succ ((f n).1 j).isLt)
  have big (j) (n) : large j n ≤ 2^n := Nat.le_of_lt_succ ((f n).2 j).isLt
  have lg (j) : PolynomiallyBounded (fun n => Nat.clog 2 (large j n)) :=
    PolynomiallyBounded.id.of_le fun n => Nat.clog_le_of_le_pow (big j n)
  let c := PolynomiallyBounded.const
  have h := (sm 0).add (c 1)
  have idx := polynomiallyBounded_workWidth (lg 1) (lg 2) (lg 3)
  have b := lg 0
  have w := b.add (c 1)
  have named := polynomiallyBounded_queryWidth h idx (sm 6) (sm 2) (sm 3)
  have guess := polynomiallyBounded_guessWidth h (sm 7) w b
  have qbits := PolynomiallyBounded.id.of_le (fun n => pred_bits_le (big 1 n))
  have gridbits := PolynomiallyBounded.id.of_le (fun n =>
    (Nat.size_le_size (Nat.sub_le (large 4 n-1) 1)).trans (pred_bits_le (big 4 n)))
  have dag := polynomiallyBounded_gadgetBudget (sm 0) h (sm 1) qbits gridbits idx (sm 2) (sm 3)
  have gates := polynomiallyBounded_jointBudget h idx (sm 6) (sm 7) w (sm 2) (sm 3) dag
  have routing := (named.add guess).mul ((c 100).mul (((idx.add (sm 3)).add (sm 6).clog).add (c 1)))
  have guard := (c 2).mul (((sm 0).add (c 3)).mul (((c 100).mul (sm 4)).add (c 25)))
  have board := ((gates.add routing).add guard).add (c 2)
  have publicBits := ((c 2).mul (((sm 0).add (c 2)).mul (sm 4))).add (((sm 0).add (sm 2)).mul (sm 5))
  have advice := (((c 6).add ((c 3).mul board)).add publicBits).mul (sm 8)
  have time := (c 128).mul (((((publicBits.add guess).add board).add (sm 8)).add (c 1)).pow 2)
  exact ((((named.add guess).add board).add publicBits).add advice).add time

/-- One absolute polynomial bounds all resource terms of every actual board
reader whose dimensions and logarithmic inputs lie under the stated ceiling. -/
theorem uniform_reader_charge :
    ∃ A C : ℕ, ∀ (x : ReaderSizes) (M : ℕ),
      x.h ≤ M → x.chartSize ≤ M → x.labels ≤ M → x.multiplicity ≤ M →
      x.pin ≤ M → x.tally ≤ M → x.groundRank ≤ M → x.gridRank ≤ M → x.word ≤ M →
      x.p ≤ 2^M → x.q ≤ 2^M → x.H ≤ 2^M → x.width ≤ 2^M → x.gridCard ≤ 2^M →
      readerCharge x ≤ A*(M+1)^C := by
  classical
  have best (M : ℕ) : ∃ a : InputBox M, ∀ b : InputBox M, readerCharge (sizesOfBox b) ≤
      readerCharge (sizesOfBox a) := by
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (fun a : InputBox M => readerCharge (sizesOfBox a))
      Finset.univ_nonempty
    exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩
  choose f hf using best
  obtain ⟨A,C,h⟩ := (boxCharge_polynomial f).exists_global_bound
  refine ⟨A,C,?_⟩
  intro x M hh hs hl hm hpin ht hD hd hW hp hq hH hw hN
  let i (n) (h : n ≤ M) : Fin (M+1) := ⟨n,Nat.lt_succ_of_le h⟩
  let j (n) (h : n ≤ 2^M) : Fin (2^M+1) := ⟨n,Nat.lt_succ_of_le h⟩
  let a : InputBox M := (![i _ hh,i _ hs,i _ hl,i _ hm,i _ hpin,i _ ht,i _ hD,i _ hd,i _ hW],
    ![j _ hp,j _ hq,j _ hH,j _ hw,j _ hN])
  exact (hf M a).trans (h M)

end ResidueRates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMRealization
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM RoutingISA ResidueEntryInput ResiduePins ResidueBox ResidueIndex ResidueFourier
open ResidueEntryBudget Diagonal
open scoped BigOperators Classical

variable {w h pin tally p m D k : ℕ} {J Q G : Type*} [Fintype J] [Fintype Q] [Fintype G]

/-- For the same named query, packing the delivered literals and gathering
each input wire produces precisely the native cardinal obtained with the
already-initialized operands. -/
theorem staged_typed_card (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (mem : Memory w) (base start dense : ℕ) (src : Fin (Fintype.card Q) → ℕ)
    (C : BooleanTranscript.Circuit (Fin (Fintype.card (Q ⊕ G))) k) (x : Q → Bool)
    (L : Layout base start dense src (Fintype.card G) k w) (hpub : (pub 0).val+30 < 2^w)
    (hframe : packFrame pub mem dense start (6+3*k+Fintype.card Q))
    (hbits : DiagonalTallyBits.WordsAt mem dense
      ((payload w base start (typedCircuit Q G C) src).map BurstRAM.wordBits))
    (hsrc : ∀ i, mem (src i) = wordBit w (number x i)) :
    Nat.card (StagedPaths pub mac s mem) = Nat.card (typedPaths pub mac base (start+6) C x s mem) := by
  let T := typedCircuit Q G C
  let x' := number x
  have hv := L.valuation
  have hp := L.packed
  have fit : (frame base (start+6) T).fits w := ⟨hv.trans (Nat.le_add_right _ _),by
    change start+6+3*k < _; omega⟩
  have hw := staged_count pub mac s mem base start dense src T x' L hpub hframe hbits hsrc
  have hc := native_count pub mac base (start+6) T x'
    (initialBank s (frame base (start+6) T)) (initialMemory mem base (start+6) T x') fit
    (initialBank_loaded ..) (initialMemory_query _ _ _ _ _ (by unfold gateBase at hv; omega))
    (initialMemory_advice mem base (start+6) T x')
  exact_mod_cast hw.trans hc.symm

variable {E ι : Type*} [Fintype ι] [Field E] [Fact p.Prime] [Algebra (ZMod p) E]

set_option maxHeartbeats 2000000 in
/-- Full §10.2–11 matrix-entry realization from the ground-field equations.
The interpolation extension is constructed, the exponents and basis bits are
bounded, and the emitted native reader handles all fields of its query. -/
theorem exists_staged_over_base [Fintype E] [CharP E p]
    (BE : Module.Basis (Fin D) (ZMod p) E) (q H s m tally : ℕ) (hq : 0 < q)
    (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin) (g : ι → MvPolynomial (Option (Fin h)) E)
    (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    let width := (q-1) * ∑ t, (g t).totalDegree
    let idx := workWidth q H width
    let b := Nat.clog 2 p
    let w := b+1
    let h' := Fintype.card (Option (Fin h))
    ∃ N ≤ Fintype.card E * (width+1), width < N-1 ∧
      ∃ d, D ≤ Nat.clog 2 N ∧ d ≤ Nat.clog 2 N ∧ p ≤ N ∧
      ∃ k ≤ boardBudget h idx D m pin (Fintype.card (Input (Fin h) idx D J m d w b))
        (jointBudget h' idx D d w (Fintype.card J) m
          (gadgetBudget (Fintype.card ι) h' s (q-1).size (N-1-1).size idx (Fintype.card J) m)),
      ∃ C, StagedEntries (Guess (Fin h) d w b) BE q H hq hβ hH g gadgets m tally (k := k) C := by
  intro width idx b w h'
  obtain ⟨K,hK,hfin,hAlg,φ,d,BK,hfield,hcard,hD,hd,hpN⟩ := ResidueEntryVerifier.exists_bounded_grid_basis p BE width
  let N := Fintype.card K
  have hs : Fintype.card Kˣ = N-1 := Fintype.card_units K
  have hp : p < 2^w := (ResidueEntryField.dimensions_le BK (Nat.le_pow_clog Nat.one_lt_two N)).2.2
  obtain ⟨k,hk,C,native⟩ := exists_physical_entry (tally := tally) (m := m) (idx := idx) BE BK φ hp q H width s
    hq hβ hH (workWidth_fit q H width) g rfl hfield hg gadgets
  refine ⟨N,hcard,hs ▸ hfield,d,hD,hd,hpN,k,?_,C,?_⟩
  · rw [← hs]; exact hk
  intro W pub mac state mem base start dense row col tallies src L hpub hframe hbits r c μ δ hr hc hm hdg hμ hu hδ hδt
  let raw := Board.physicalInput (tally := tally) r c μ δ
  have hsrc := sourceAddress_value mem row col tallies r c μ δ hr hc hm hdg
  have cc := staged_typed_card pub mac state mem base start dense src C raw L hpub hframe hbits hsrc
  rw [cc]
  exact native W pub mac base (start+6) state mem (L.valuation.trans (Nat.le_add_right _ _))
    (by have := L.packed; omega) r c μ δ hμ hu hδ hδt

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryScalarReader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifier

open VPVNP ExactQuantumFactoring Module ResidueEntryBudget ResidueEntryInput
open ResidueFourier ResiduePins ResidueBox ResidueIndex ResidueEntryOutput
open ResidueEntryVerifierCore ResidueEntryField
open scoped BigOperators Classical

/-- The concrete arbitrary-scalar reader on the bounded interpolation extension.
Both the field and the Boolean network are fixed before the coefficient, monomial
and two pin indices are supplied. -/
theorem exists_scalar_reader {σ ι E : Type*} [Fintype σ] [Fintype ι] [Field E] [Fintype E]
    (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E] {D : ℕ}
    (BE : Basis (Fin D) (ZMod p) E) (q H s : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (hg : ∀ t, circuitSize (g t) ≤ s) :
    ScalarEntryReader BE q hq H s g := by
  unfold ScalarEntryReader
  intro width idx h b w
  obtain ⟨K, hK, hfin, hAlgebra, φ, d, BK, hfield, hcard, hD, hd, hpN⟩ :=
    exists_bounded_grid_basis p BE width
  let N := Fintype.card K
  have hsize : Fintype.card Kˣ = N-1 := Fintype.card_units K
  have hp : p < 2^w := (dimensions_le BK (Nat.le_pow_clog Nat.one_lt_two N)).2.2
  choose π hπ using fun j => exists_coordinate_extension p φ (BE.coord j)
  obtain ⟨k, hk, C, hc⟩ := exists_scalar_dag BE φ.toRingHom q H width idx s b hq
    (Nat.le_pow_clog Nat.one_lt_two p) (workWidth_fit q H width) g rfl hg
  let F := verifier BK hp C (fieldNet (b := b) q H width BK (φ ∘ BE)) (valid p) yNet (project w BK π)
  have budget := joint_count (b := b) q H width BK hp C (φ ∘ BE) π
  rw [Fintype.card_fin] at budget
  rw [hsize] at hk
  refine ⟨N, hcard, hsize ▸ hfield, d, hD, hd, hpN, F, budget.trans (jointBudget_mono_dag h idx D d w D b hk), ?_⟩
  intro a μ hm i j
  have h := counted_scalar BE BK φ π hπ hp q H width hq g hfield a C i j μ
    (fun l => (BE.coord l a).val) (fun x => hc a (BE i.1) i.2.val μ j.2.val
      (fits_of_inBox i.2.property) hm (fits_of_inBox j.2.property) x)
  simpa only [build, Transcript.circuit_eval] using h

end ResidueEntryVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueGeometricReader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch ResidueBox ResiduePins ResidueEntryVerifier Module IsLocalRing MvPolynomial
open scoped BigOperators Classical

universe u

variable {Pin Wire Proc E : Type*} [Fintype Wire] [Fintype Proc]
  [Field E] [Fintype E] (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E]

/-- On the concrete branch of Proposition 9.2, one common matrix reader serves every
layout and input. For its distinguished index the claimed unit-plus-column identity
fails on at least one input of each expansion of the true signed row. -/
theorem geometric_signed_reader_fixed (k s : ℕ)
    [Fintype (DegreeMonomial (Fin (2*(k+1))) (k+1))]
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (advice : CurveAdvice E (parameterCount (2*(k+1)) k s))
    (branch : GeometricBranch (numberedTable E (2*(k+1)) k s)
      (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
      (fun i => genericRow (signedAdviceEquations k s e advice i)))
    [Finite (ResidueField branch.place)]
    {D : ℕ} (B : Basis (Fin D) (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L) :
    let g := signedAdviceEquations k s e advice
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let I := Index (Fin D) (Fin h) H
    let size := adviceGateBudget (2*(k+1)) k s
    ∃ r > 0, p^r ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^r) = a) ∧
      ∃ (Ω : I → ZMod p) (star : I), Ω star ≠ 0 ∧
      ScalarEntryReader B (p^r) (pow_pos (Fact.out : p.Prime).pos r) H size g ∧
      (∀ (J : Type*) [Fintype J] (m : ℕ) (gadgets : J → E),
        GadgetEntryReader B (p^r) (pow_pos (Fact.out : p.Prime).pos r) H size g m gadgets) ∧
      ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (encode : I → Pin → Bool)
        (Path : I → Type u) [∀ i, Fintype (Path i)]
        (μ : ∀ i, Path i → Fin h →₀ ℕ) (a : ∀ i, Path i → E),
        (∀ i, numberedSubstituted E k s e layout (encode i) =
          ∑ j, monomial (μ i j) (a i j)) →
        ∃ j, (signedContraction layout (encode j) : ZMod p) ≠
          (if j = star then 1 else 0) + ∑ i, ∑ l,
            entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g (μ i l) i j (a i l) := by
  intro g h S H I size
  obtain ⟨r,hr,hbound,hfix,Ω,star,hstar,hcol⟩ :=
    geometric_branch_excludes_unit_evaluator (Pin := Pin) (Wire := Wire) p k s e g branch B L hL
  have hg (i : Fin h) : VPVNP.circuitSize (g i) ≤ size := advice.equations_circuitSize ..
  refine ⟨r,hr,hbound,hfix,Ω,star,hstar,?_,?_,?_⟩
  · exact exists_scalar_reader p B (p^r) H size (pow_pos (Fact.out : p.Prime).pos r) g hg
  · intro J _ m gadgets
    exact exists_reader_over_base p B (p^r) H size m (pow_pos (Fact.out : p.Prime).pos r) g hg gadgets

  · intro layout encode Path _ μ a hex
    obtain ⟨j,hj⟩ := hcol layout encode Path μ a hex
    refine ⟨j, ?_⟩
    by_cases he : j = star
    · simpa only [ite_eq_left he] using hj
    · simpa only [ite_eq_right he] using hj

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueStagedRates
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueRates

open Branch ResidueBox ResidueEntryInput ResidueEntryBudget ResidueIndex
open DiagonalResidueRAM VPVNP

/-- The staged native reader of Lemma 10.1, with one absolute polynomial
resource bound simultaneously over all finite fields, charts and later inputs.
The same preselected Cartier power is used throughout. -/
theorem uniform_staged_reader :
    ∃ A C : ℕ, ∀ {E J : Type*} [Field E] [Fintype E] [Fintype J]
      (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E] {D h : ℕ}
      (B : Module.Basis (Fin D) (ZMod p) E) (g : Fin h → MvPolynomial (Option (Fin h)) E)
      (gadgets : J → E) (q L size m tally word M : ℕ) (hq : 0 < q),
      let S := ∑ i, (g i).totalDegree
      let H := radius L S
      let width := (q-1)*S
      let pin := M+6
      h ≤ M → L ≤ 2^M → S ≤ 2^M → Fintype.card E ≤ 2^M →
      size ≤ M → Fintype.card J ≤ M → m ≤ M → tally ≤ M → word ≤ M →
      q ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 →
      (∀ i, circuitSize (g i) ≤ size) →
      ∃ (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin), ∃ N ≤ Fintype.card E*(width+1),
      ∃ d ≤ Nat.clog 2 N, ∃ k,
        let x : ReaderSizes := ⟨h,size,Fintype.card J,m,pin,tally,D,d,word,p,q,H,width,N⟩
        x.stagedCharge k ≤ A*(M+1)^C ∧ ∃ circuit,
          StagedEntries (Guess (Fin h) d (Nat.clog 2 p+1) (Nat.clog 2 p))
            B q H hq hβ hH g gadgets m tally (k := k) circuit := by
  obtain ⟨a,c,select⟩ := uniform_reader_charge
  have bound := (PolynomiallyBounded.const a).mul
    ((polynomiallyBounded_gridBits.add (PolynomiallyBounded.const 1)).pow c)
  obtain ⟨A,C,hAC⟩ := bound.exists_global_bound
  refine ⟨A,C,?_⟩
  intro E J _ _ _ p _ _ _ D h B g gadgets q L size m tally word M hq S H width pin
    hh hL hS hE hsize hlabels hm ht hw hpower hg
  have hD := (ResidueEntryField.dimensions_le B hE).1
  obtain ⟨hβ,hH,-⟩ := chart_bit_bounds (N := 0) hh hL hS hE hD hpower (Nat.zero_le _)
  obtain ⟨N,hN,_,d,_,hd,hp,k,hk,circuit,entry⟩ :=
    exists_staged_over_base B q H size m tally hq hβ hH g hg gadgets
  let x : ReaderSizes := ⟨h,size,Fintype.card J,m,pin,tally,D,d,word,p,q,H,width,N⟩
  have hgate : k ≤ x.boardGates := by
    simpa only [ReaderSizes.boardGates, ReaderSizes.namedBits, ReaderSizes.guessBits,
      queryWidth, guessWidth, x, input_card, Fintype.card_option, Fintype.card_fin] using hk
  obtain ⟨_,_,hqbits,hHbits,hwidth,hNbits,_⟩ := chart_bit_bounds hh hL hS hE hD hpower hN
  have hpin : pin ≤ gridBits M := by dsimp only [pin,gridBits]; omega
  have hM : M ≤ gridBits M := (Nat.le_add_right M 6).trans hpin
  have hn {a} (ha : Nat.clog 2 a ≤ gridBits M) : a ≤ 2^gridBits M :=
    (Nat.le_pow_clog (by decide) a).trans (Nat.pow_le_pow_right (by decide) ha)
  have hq' : Nat.clog 2 q ≤ gridBits M := hqbits.trans (by unfold gridBits; omega)
  have hcharge := select x (gridBits M) (hh.trans hM) (hsize.trans hM) (hlabels.trans hM)
    (hm.trans hM) hpin (ht.trans hM) (hD.trans hM) (hd.trans hNbits) (hw.trans hM)
    (hp.trans (hn hNbits)) (hn hq') (hn hHbits) (hn hwidth) (hn hNbits)
  exact ⟨hβ,hH,N,hN,d,hd,k,(stagedCharge_le hgate).trans (hcharge.trans (hAC M)),circuit,entry⟩

end ResidueRates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalStagedChart
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResiduePins ResidueBox ResidueEntryInput
open DiagonalResidueRAM ResidueRates
open scoped Classical BigOperators

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]
variable {G : PaidIdentity K D m} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField G aux q k s ord}

variable {Pin Wire : Type} [Fintype Wire]

/-- A small border circuit supplies the branch separately via `common_reader_inputs`.
Every such branch with the proved numerical ceilings supplies a charged physical
reader at the very pin and power that rule out the live column identity. -/
theorem staged_chart_data (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ A C : ℕ, ∀ (Pin Wire : Type) [Fintype Wire] {q k s : ℕ}
      {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField G aux q k s ord}
      (chart : AdvisedBranch R) (teams r multBits tally word T : ℕ),
      ReaderInputs chart teams r multBits T → tally ≤ T → word ≤ T →
      letI : Fact R.p.Prime := ⟨R.prime⟩
      letI := Fintype.ofFinite chart.E
      letI : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
      let h := pairedTableParameters (k+1) s
      let L := batchDegree teams h r k
      let H := radius L chart.degreeSum
      let d := Module.finrank (ZMod R.p) chart.E
      let B := Module.finBasis (ZMod R.p) chart.E
      let g := signedEquations chart.E k s ord chart.advice
      let size := adviceGateBudget (2*(k+1)) k s
      ∃ (e : ℕ) (_ : 0 < e),
        let Q := R.p^e
        let hQ := pow_pos R.prime.pos e
        let width := (Q-1)*chart.degreeSum
        (∀ a : chart.E, a^Q = a) ∧
        ∃ (Ω : Index (Fin d) (Fin h) H → ZMod R.p) (star : Index (Fin d) (Fin h) H), Ω star ≠ 0 ∧
          ColumnFailure (Pin := Pin) (Wire := Wire) B H Q hQ teams r k s ord g star ∧
          ∃ (hd : d ≤ 2^(T+6)) (hH : 2*H < 2^(T+6)) (N d' gates : ℕ),
            let x : ReaderSizes := ⟨h,size,Fintype.card (G.Entry ⊕ ι),multBits,T+6,tally,d,d',word,
              R.p,Q,H,width,N⟩
            x.stagedCharge gates ≤ A*(T+1)^C ∧ ∃ circuit,
              StagedEntries (Guess (Fin h) d' (Nat.clog 2 R.p+1) (Nat.clog 2 R.p))
                B Q H hQ hd hH g chart.gadgets multBits tally (k := gates) circuit := by
  obtain ⟨A,C,reader⟩ := uniform_staged_reader.{0,0}
  refine ⟨A,C,?_⟩
  intro Pin Wire _ q k s ord R chart teams r multBits tally word T cap ht hw
  let : Fact R.p.Prime := ⟨R.prime⟩
  let := Fintype.ofFinite chart.E
  let : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
  intro h L H d B g size
  let := Fintype.ofFinite (DegreeMonomial (Fin (2*(k+1))) (k+1))
  have hn : 0 < h := parameterCount_pos (by omega) k s
  obtain ⟨e,he,hpower,hfix,Ω,star,hstar,_,_,fail⟩ :=
    geometric_signed_reader_fixed.{0,0,0,0,0,0} (Pin := Pin) (Wire := Wire) R.p k s ord chart.advice chart.branch B L
      (processors_fit_degree teams h r k hn)
  have hp := pow_pos R.prime.pos e
  have fieldCap : Fintype.card chart.E ≤ 2^T := by
    simpa only [Nat.card_eq_fintype_card] using (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp cap.fieldBits
  have hL : L ≤ 2^T := (Nat.le_succ L).trans ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp cap.monomials)
  have hS : chart.degreeSum ≤ 2^T := (Nat.le_succ _).trans
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp cap.degrees)
  have gates (i : Fin h) : VPVNP.circuitSize (g i) ≤ size := chart.advice.equations_circuitSize ..
  obtain ⟨hd,hH,N,_,d',_,num,cost,circuit,entry⟩ := reader R.p B g chart.gadgets
    (R.p^e) L size multBits tally word T hp cap.parameters hL hS fieldCap cap.gates cap.labels
    cap.multiplicities ht hw hpower gates
  exact ⟨e,he,hfix,Ω,star,hstar,fail,hd,hH,N,d',num,cost,circuit,entry⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalRealizedColumn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch ResiduePins ResidueBox MvPolynomial
open scoped Classical BigOperators

variable {E Gadget Edge : Type} [Field E] [Fintype Gadget] [Fintype Edge]
variable {p d k s H Q pin : ℕ} [Fact p.Prime] [Algebra (ZMod p) E]

attribute [instance] RealizedBranchColumn.pathFinite

/-- A realized column would contradict the actual arithmetic branch at its
distinguished pin. The fixed processor must supply both displayed equalities
for this very wiring in order to invoke the contradiction. -/
theorem RealizedBranchColumn.contradiction
    {B : Module.Basis (Fin d) (ZMod p) E} {hQ : 0 < Q}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {g : Fin (pairedTableParameters (k+1) s) →
      MvPolynomial (Option (Fin (pairedTableParameters (k+1) s))) E}
    {values : Gadget → E} {hd : d ≤ 2^pin} {hH : 2*H < 2^pin}
    {star : Index (Fin d) (Fin (pairedTableParameters (k+1) s)) H}
    {teamsPred r t link inner : ℕ}
    (col : RealizedBranchColumn B hQ ord g values hd hH star teamsPred r t link inner Edge)
    (fail : ColumnFailure (Pin := Fin ((pairedTableParameters (k+1) s+2)*pin))
      (Wire := Layout.Wire teamsPred r link Edge) B H Q hQ (teamsPred+1) r k s ord g star) : False := by
  obtain ⟨j,hj⟩ := fail col.wiring.slot (boxPinCodec (pairedTableParameters (k+1) s) hd hH).encode
    col.Path (fun i a => (col.assigned i a).exponents)
    (fun i a => (col.assigned i a).coefficient values) col.expansion
  exact hj (col.column j)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalChosenReader
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput
open DiagonalResidueRAM ResidueRates VPVNP
open scoped Classical BigOperators

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
variable {R : CommonField G aux q k s ord}

variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally word pin : ℕ}

/-- The chart construction chooses a charged reader such that a correct realization
on a specified physical wire system would give the diagonal contradiction. -/
theorem exists_chosen_reader (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ A C : ℕ, ∀ {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
      {R : CommonField G aux q k s ord} (chart : AdvisedBranch R)
      (teamsPred r multBits tally word T link : ℕ) (Edge : Type) [Fintype Edge],
      ReaderInputs chart (teamsPred+1) r multBits T → tally ≤ T → word ≤ T →
      letI : Fact R.p.Prime := ⟨R.prime⟩
      letI : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
      ∃ reader : ChosenReader chart (teamsPred+1) r multBits tally word (T+6),
        reader.charge ≤ A*(T+1)^C ∧ ∀ t inner, IsEmpty (reader.Realization t link inner Edge) := by
  obtain ⟨A,C,stage⟩ := staged_chart_data G aux
  refine ⟨A,C,?_⟩
  intro q k s ord R chart pred r mb tally word T link Edge _ inputs ht hw
  let : Fact R.p.Prime := ⟨R.prime⟩
  let : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
  let h := pairedTableParameters (k+1) s
  obtain ⟨e,he,fixes,_,star,_,fail,hd,hH,N,d',gates,cost,circuit,counts⟩ :=
    stage (Fin ((h+2)*(T+6))) (Layout.Wire pred r link Edge) chart (pred+1) r mb tally word T inputs ht hw
  let reader : ChosenReader chart (pred+1) r mb tally word (T+6) :=
    ⟨e,he,fixes,star,hd,hH,N,d',gates,circuit,counts⟩
  exact ⟨reader,cost,fun _ _ => ⟨fun col => col.contradiction fail⟩⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalStretchAssembly
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP Filter
open scoped Classical BigOperators

attribute [instance] StretchSchedule.finiteEdge

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- Once the native construction supplies its physical column, the same
`σ` works for all fields of the given characteristic. -/
theorem reader_stretch_bound_aux (q : ℕ) [CharP K q] (G : PaidIdentity K D m)
    (aux : ι → K) (S : StretchSchedule) (run : NativeColumns q G aux S)
    (F : Type*) [Field F] [CharP F q] :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^S.σ) ≤ borderSize n (map (Int.castRingHom F) (Pstar n)) := by
  obtain ⟨W,e,hphysical⟩ := S.resources
  let physical n := S.teamsPred n+1+S.multBits n+S.tally n+S.word n
  obtain ⟨f,hf,_,supply⟩ := eventually_reader_inputs q G aux S.positive S.separated physical hphysical
  obtain ⟨A,C,chooseReader⟩ := exists_chosen_reader G aux
  apply stretch_bound_of_exclusion
  filter_upwards [supply,run f hf A C,eventually_ge_atTop 1] with n provide execute hn
  intro small
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)) := (Fintype.equivFin _).trans
    (finCongr (by simp [Nat.mul_comm]))
  let n := k+1
  let r := stretch S.ρ n
  let s := stretch S.σ n
  let T := f (adviceScale S.σ S.ρ n)
  obtain ⟨room,charts⟩ := provide
  have ht : S.tally n ≤ T := (show S.tally n ≤ physical n by dsimp [physical]; omega).trans room
  have hw : S.word n ≤ T := (show S.word n ≤ physical n by dsimp [physical]; omega).trans room
  obtain ⟨R,chart,inputs⟩ := charts k rfl s le_rfl (S.teamsPred n+1) (by dsimp [physical,n]; omega)
    (S.multBits n) (by dsimp [physical,n]; omega) ord F small
  let : Fact R.p.Prime := ⟨R.prime⟩
  let : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
  obtain ⟨reader,cost,excluded⟩ := chooseReader chart (S.teamsPred n) r (S.multBits n)
    (S.tally n) (S.word n) T (S.link n) (S.Edge n) inputs ht hw
  obtain ⟨t,inner,col⟩ := execute k rfl ord R chart inputs ht hw reader cost
  exact (excluded t inner).false col.some

end Diagonal

end BorderVNP
end Computability
end OAI

end


section
open OAI.Computability.BorderVNP
open OAI.Computability.BorderVNP.Diagonal
open OAI.Computability.BorderVNP.Crossing Filter MvPolynomial
universe u v

theorem solution
    {K : Type u} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]
    (q : ℕ) [CharP K q] (G : PaidIdentity K D m) (aux : ι → K)
    (S : StretchSchedule) (run : NativeColumns q G aux S)
    (F : Type v) [Field F] [CharP F q] :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ S.σ) ≤
       (borderSize n (map (Int.castRingHom F) (Pstar n)) : ℝ) := by
  exact OAI.Computability.BorderVNP.Diagonal.reader_stretch_bound_aux q G aux S run F

end
