-- Prove2me | solution 1 for GL2QFT.Circuits.totalA_hard_in_uniform
-- status  : ACCEPTED   (prove)
-- author  : @dmitry
-- created : 2026-11-29T20:16:16.764995+00:00
-- url     : https://prove2.me/submissions/f1e4133d-da0e-4e77-b10f-63ca58ab6f9d

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

set_option autoImplicit false

noncomputable section

open Classical

namespace GL2QFT_TotalAHardIn_Aux

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity QAlgorithms.LocalHamiltonian
open OAI.MetricKMedian.Binary
open Automatic

/-! ### Section 1: Elementary quantum gates, `ccx3`, `RevGate`, and unitarity -/

@[simp] lemma wire1_apply {n : ℕ} (i : Fin n) (x : Fin 1) : wire1 i x = i := rfl
@[simp] lemma wire2_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 0 = i := rfl
@[simp] lemma wire2_one {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 1 = j := rfl

lemma ket_apply {ι : Type} [DecidableEq ι] (i j : ι) :
    (ket i : EuclideanSpace ℂ ι) j = if j = i then 1 else 0 := by
  simp [ket, PiLp.single_apply]

lemma act_add {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    act M (u + v) = act M u + act M v := by
  apply WithLp.ofLp_injective; funext y; simp [act, Matrix.mulVec_add]

lemma act_smul {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (c : ℂ) (u : EuclideanSpace ℂ ι) :
    act M (c • u) = c • act M u := by
  apply WithLp.ofLp_injective; funext y; simp [act, Matrix.mulVec_smul]

lemma act_sum {ι α : Type} [Fintype ι] (M : Matrix ι ι ℂ) (s : Finset α)
    (v : α → EuclideanSpace ℂ ι) :
    act M (∑ a ∈ s, v a) = ∑ a ∈ s, act M (v a) := by
  induction s using Finset.induction_on with
  | empty => apply WithLp.ofLp_injective; funext y; simp [act, Matrix.mulVec_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, act_add, ih, Finset.sum_insert ha]

lemma ofLp_sum {ι α : Type} [Fintype ι] (s : Finset α) (f : α → EuclideanSpace ℂ ι) :
    (∑ a ∈ s, f a).ofLp = ∑ a ∈ s, (f a).ofLp := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

lemma act_ket {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (q : ι) :
    act M (ket q) = WithLp.toLp 2 (fun y => M y q) := by
  apply WithLp.ofLp_injective; funext y
  simp only [act, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp, ket_apply]
  rw [Finset.sum_eq_single q]
  · simp
  · intro z _ hz; simp [hz]
  · intro hm; exact absurd (Finset.mem_univ q) hm

lemma matrix_eq_of_act_ket {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (h : ∀ q : ι, act A (ket q) = act B (ket q)) : A = B := by
  ext y q
  have hy := congrArg (fun v : EuclideanSpace ℂ ι => v y) (h q)
  simpa [act_ket] using hy

lemma act_mul {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act (A * B) v = act A (act B v) := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_mulVec]

lemma act_permMat {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ι) (q : ι) :
    act (permMat f) (ket q) = ket (f q) := by
  apply WithLp.ofLp_injective; funext y; simp [act_ket, permMat, ket_apply]

lemma permMat_mul {X Y Z : Type} [Fintype Y] [DecidableEq Y] [DecidableEq Z]
    (g : Y → Z) (f : X → Y) :
    permMat g * permMat f = permMat (g ∘ f) := by
  ext z x
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro y _ hy; simp [hy]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma circUnitary_nil {n : ℕ} : circUnitary ([] : List (Instr n)) = 1 := by
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_append {n : ℕ} (c₁ c₂ : List (Instr n)) :
    circUnitary (c₁ ++ c₂) = circUnitary c₂ * circUnitary c₁ := by
  simp [circUnitary, Circuit.unitary, List.map_append, List.reverse_append, List.prod_append]

lemma embedOp_one {k n : ℕ} (w : Fin k ↪ Fin n) :
    embedOp (1 : Matrix (Qubits k) (Qubits k) ℂ) w = 1 := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.one_apply]
  by_cases hyz : y = z
  · subst hyz; simp
  · rw [if_neg hyz]
    split_ifs with h1 h2
    · exfalso; apply hyz; funext a
      by_cases ha : ∃ i, w i = a
      · rcases ha with ⟨i, rfl⟩; exact congrFun h2 i
      · exact h1 a (fun ⟨i, hi⟩ => ha ⟨i, hi⟩)
    · rfl
    · rfl

lemma embedOp_wire1 {n : ℕ} (M : Matrix Bool Bool ℂ) (i : Fin n) (y z : Qubits n) :
    embedOp (Gate.ofMatrix1 M).mat (wire1 i) y z =
      if ∀ a : Fin n, a ≠ i → y a = z a then M (y i) (z i) else 0 := by
  unfold embedOp Gate.ofMatrix1
  rw [Matrix.of_apply]
  have hiff : (∀ a : Fin n, a ∉ Set.range (wire1 i) → y a = z a) ↔ (∀ a : Fin n, a ≠ i → y a = z a) := by
    constructor
    · intro h a ha; exact h a (by rintro ⟨x, rfl⟩; exact ha rfl)
    · intro h a ha; exact h a (fun heq => ha ⟨0, heq.symm⟩)
  by_cases h : ∀ a : Fin n, a ≠ i → y a = z a
  · rw [if_pos (hiff.mpr h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

lemma embedOp_wire2 {n : ℕ} (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) (i j : Fin n) (hij : i ≠ j)
    (y z : Qubits n) :
    embedOp (Gate.ofMatrix2 M).mat (wire2 i j hij) y z =
      if ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a then M (y i, y j) (z i, z j) else 0 := by
  unfold embedOp Gate.ofMatrix2
  rw [Matrix.of_apply]
  have hiff : (∀ a : Fin n, a ∉ Set.range (wire2 i j hij) → y a = z a) ↔
      (∀ a : Fin n, a ≠ i → a ≠ j → y a = z a) := by
    constructor
    · intro h a hai haj
      apply h a
      rintro ⟨b, hb⟩
      fin_cases b
      · exact hai hb.symm
      · exact haj hb.symm
    · intro h a ha
      exact h a (fun heq => ha ⟨0, heq.symm⟩) (fun heq => ha ⟨1, heq.symm⟩)
  by_cases h : ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a
  · rw [if_pos (hiff.mpr h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

lemma instr_x_unitary {n : ℕ} (i : Fin n) :
    circUnitary [.x i] = permMat (fun q : Qubits n => Function.update q i (!q i)) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [embedOp_wire1]
  simp only [pauliX, permMat, Matrix.of_apply]
  by_cases hy : y = Function.update z i (!z i)
  · subst hy
    rw [if_pos rfl, if_pos (fun a ha => by simp [ha])]
    cases hzi : z i <;> simp
  · rw [if_neg hy]
    by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
    · rw [if_pos h1]
      by_cases h2 : y i = z i
      · rw [if_pos h2]
      · exfalso; apply hy; funext a
        by_cases hai : a = i
        · subst hai; cases hza : z a <;> cases hya : y a <;> simp_all
        · simp [hai, h1 a hai]
    · rw [if_neg h1]

lemma instr_cnot_unitary {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    circUnitary [.cnot i j hij] =
      permMat (fun q : Qubits n => Function.update q j (xor (q j) (q i))) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [embedOp_wire2]
  simp only [cnot, permMat, Matrix.of_apply]
  by_cases hy : y = Function.update z j (xor (z j) (z i))
  · subst hy
    rw [if_pos rfl, if_pos (fun a _ haj => by simp [haj])]
    simp [hij]
  · rw [if_neg hy]
    by_cases h1 : ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a
    · rw [if_pos h1]
      by_cases h2 : y i = z i ∧ y j = xor (z j) (z i)
      · exfalso; apply hy; funext a
        by_cases haj : a = j
        · subst haj; simpa using h2.2
        · by_cases hai : a = i
          · subst hai; simpa [haj] using h2.1
          · simpa [haj] using h1 a hai haj
      · rw [if_neg h2]
    · rw [if_neg h1]

lemma instr_s_unitary {n : ℕ} (i : Fin n) :
    circUnitary [.s i] = Matrix.diagonal (fun q : Qubits n => if q i then Complex.I else 1) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [embedOp_wire1]
  simp only [phaseS, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz; rw [if_pos rfl, if_pos (fun _ _ => rfl), if_pos rfl]
  · rw [if_neg hyz]
    by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
    · rw [if_pos h1]
      have hne : y i ≠ z i := by
        intro heq; apply hyz; funext a
        by_cases hai : a = i
        · subst hai; exact heq
        · exact h1 a hai
      rw [if_neg hne]
    · rw [if_neg h1]

lemma instr_t_unitary {n : ℕ} (i : Fin n) :
    circUnitary [.t i] =
      Matrix.diagonal (fun q : Qubits n => if q i then Complex.exp (Complex.I * Real.pi / 4) else 1) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [embedOp_wire1]
  simp only [gateT, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz; rw [if_pos rfl, if_pos (fun _ _ => rfl), if_pos rfl]
  · rw [if_neg hyz]
    by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
    · rw [if_pos h1]
      have hne : y i ≠ z i := by
        intro heq; apply hyz; funext a
        by_cases hai : a = i
        · subst hai; exact heq
        · exact h1 a hai
      rw [if_neg hne]
    · rw [if_neg h1]

lemma act_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (q : ι) :
    act (Matrix.diagonal d) (ket q) = d q • ket q := by
  apply WithLp.ofLp_injective; funext y
  by_cases hy : y = q
  · subst hy; simp [act_ket, ket_apply]
  · simp [act_ket, ket_apply, hy]

lemma act_h_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.h i]) (ket q) =
      ((Real.sqrt 2)⁻¹ : ℂ) •
        (ket (Function.update q i false) +
          (if q i then (-1 : ℂ) else 1) • ket (Function.update q i true)) := by
  apply WithLp.ofLp_injective
  funext y
  simp only [act_ket, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply]
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [embedOp_wire1]
  simp only [hadamard, Matrix.of_apply]
  by_cases hother : ∀ a : Fin n, a ≠ i → y a = q a
  · rw [if_pos hother]
    have hy_false : y = Function.update q i false ↔ y i = false := by
      constructor
      · intro h; simp [h]
      · intro h; funext a; by_cases ha : a = i
        · subst ha; simp [h]
        · simp [ha, hother a ha]
    have hy_true : y = Function.update q i true ↔ y i = true := by
      constructor
      · intro h; simp [h]
      · intro h; funext a; by_cases ha : a = i
        · subst ha; simp [h]
        · simp [ha, hother a ha]
    cases hyi : y i
    · have hf : y = Function.update q i false := hy_false.mpr hyi
      have ht : y ≠ Function.update q i true := fun h => by have := hy_true.mp h; simp_all
      rw [if_pos hf, if_neg ht]
      cases hqi : q i <;> simp
    · have hf : y ≠ Function.update q i false := fun h => by have := hy_false.mp h; simp_all
      have ht : y = Function.update q i true := hy_true.mpr hyi
      rw [if_neg hf, if_pos ht]
      cases hqi : q i <;> simp
  · rw [if_neg hother]
    have hne_f : y ≠ Function.update q i false := by
      intro h; apply hother; intro a hai; simp [h, hai]
    have hne_t : y ≠ Function.update q i true := by
      intro h; apply hother; intro a hai; simp [h, hai]
    rw [if_neg hne_f, if_neg hne_t]
    simp

lemma act_cnot_ket {n : ℕ} (i j : Fin n) (hij : i ≠ j) (q : Qubits n) :
    act (circUnitary [.cnot i j hij]) (ket q) =
      ket (Function.update q j (xor (q j) (q i))) := by
  rw [instr_cnot_unitary, act_permMat]

lemma act_s_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.s i]) (ket q) = (if q i then Complex.I else 1) • ket q := by
  rw [instr_s_unitary, act_diagonal]

lemma act_t_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.t i]) (ket q) =
      (if q i then Complex.exp (Complex.I * Real.pi / 4) else 1) • ket q := by
  rw [instr_t_unitary, act_diagonal]

def tdg {n : ℕ} (i : Fin n) : List (Instr n) := [.s i, .s i, .s i, .t i]

lemma act_tdg_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary (tdg i)) (ket q) =
      (if q i then (-Complex.I) * Complex.exp (Complex.I * Real.pi / 4) else 1) • ket q := by
  have h : tdg i = [.s i] ++ [.s i] ++ [.s i] ++ [.t i] := rfl
  rw [h]
  simp only [circUnitary_append, act_mul, act_s_ket, act_t_ket, act_smul, smul_smul]
  cases q i
  · simp
  · simp only [↓reduceIte]
    congr 1
    calc Complex.I * Complex.I * Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4)
        = (Complex.I * Complex.I) * Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4) := by ring
      _ = (-1) * Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4) := by rw [Complex.I_mul_I]
      _ = -Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4) := by ring

lemma omega_sq :
    Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4) = Complex.I := by
  rw [← Complex.exp_add]
  have harg : Complex.I * Real.pi / 4 + Complex.I * Real.pi / 4 = (Real.pi / 2 : ℂ) * Complex.I := by ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

lemma sqrt2_inv_sq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  simpa using congrArg (fun r : ℝ => (r : ℂ)) hr

def q3 (a b c : Bool) : Qubits 3
  | 0 => a
  | 1 => b
  | 2 => c

@[simp] lemma q3_0 (a b c : Bool) : q3 a b c 0 = a := rfl
@[simp] lemma q3_1 (a b c : Bool) : q3 a b c 1 = b := rfl
@[simp] lemma q3_2 (a b c : Bool) : q3 a b c 2 = c := rfl

lemma q3_eq_iff (q : Qubits 3) : q = q3 (q 0) (q 1) (q 2) := by
  ext i; fin_cases i <;> rfl

lemma update_q3_2 (a b c x : Bool) : Function.update (q3 a b c) 2 x = q3 a b x := by
  ext i; fin_cases i <;> rfl

lemma update_q3_1 (a b c x : Bool) : Function.update (q3 a b c) 1 x = q3 a x c := by
  ext i; fin_cases i <;> rfl

def ket3 (a b : Bool) (α β : ℂ) : EuclideanSpace ℂ (Qubits 3) :=
  α • ket (q3 a b false) + β • ket (q3 a b true)

lemma ket3_h2 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.h 2]) (ket3 a b α β) =
      ket3 a b (((Real.sqrt 2)⁻¹ : ℂ) * (α + β)) (((Real.sqrt 2)⁻¹ : ℂ) * (α - β)) := by
  simp only [ket3, act_add, act_smul, act_h_ket, q3_2, update_q3_2]
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul, smul_add, smul_smul]
  rw [add_add_add_comm]
  congr 1
  · rw [← add_smul]; congr 1; ring
  · rw [← add_smul]; congr 1; ring

lemma ket3_cnot12 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.cnot 1 2 (by decide)]) (ket3 a b α β) =
      if b then ket3 a b β α else ket3 a b α β := by
  simp only [ket3, act_add, act_smul, act_cnot_ket, q3_1, q3_2, update_q3_2]
  cases b <;> simp [add_comm]

lemma ket3_cnot02 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.cnot 0 2 (by decide)]) (ket3 a b α β) =
      if a then ket3 a b β α else ket3 a b α β := by
  simp only [ket3, act_add, act_smul, act_cnot_ket, q3_0, q3_2, update_q3_2]
  cases a <;> simp [add_comm]

lemma ket3_t2 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.t 2]) (ket3 a b α β) =
      ket3 a b α (Complex.exp (Complex.I * Real.pi / 4) * β) := by
  simp only [ket3, act_add, act_smul, act_t_ket, q3_2, Bool.false_eq_true, ↓reduceIte,
    one_smul, smul_smul]
  rw [mul_comm β _]

lemma ket3_tdg2 (a b : Bool) (α β : ℂ) :
    act (circUnitary (tdg 2)) (ket3 a b α β) =
      ket3 a b α ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * β) := by
  simp only [ket3, act_add, act_smul, act_tdg_ket, q3_2, Bool.false_eq_true, ↓reduceIte,
    one_smul, smul_smul]
  rw [mul_comm β _]

def ccx3Mid : List (Instr 3) :=
  [.h 2, .cnot 1 2 (by decide)] ++ tdg 2 ++
  [.cnot 0 2 (by decide), .t 2, .cnot 1 2 (by decide)] ++ tdg 2 ++
  [.cnot 0 2 (by decide), .t 2, .h 2]

def ccx3 : List (Instr 3) :=
  ccx3Mid ++ [.t 1, .cnot 0 1 (by decide), .t 0] ++ tdg 1 ++ [.cnot 0 1 (by decide)]

lemma act_ccx3Mid_ket (a b c : Bool) :
    act (circUnitary ccx3Mid) (ket (q3 a b c)) =
      (if a && b then -Complex.I else 1) • ket (q3 a b (xor c (a && b))) := by
  set s : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)
  have hs2 : s * s = (2 : ℂ)⁻¹ := sqrt2_inv_sq
  have hω2 : ∀ z : ℂ, Complex.exp (Complex.I * Real.pi / 4) * (Complex.exp (Complex.I * Real.pi / 4) * z) = Complex.I * z := by
    intro z; rw [← mul_assoc, omega_sq]
  have hωω' : ∀ z : ℂ, Complex.exp (Complex.I * Real.pi / 4) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z) = z := by
    intro z
    calc Complex.exp (Complex.I * Real.pi / 4) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z)
        = (-Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = (-Complex.I * Complex.I) * z := by rw [omega_sq]
      _ = z := by simp [Complex.I_mul_I]
  have hω'ω : ∀ z : ℂ, (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * (Complex.exp (Complex.I * Real.pi / 4) * z) = z := by
    intro z
    calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * (Complex.exp (Complex.I * Real.pi / 4) * z)
        = (-Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = (-Complex.I * Complex.I) * z := by rw [omega_sq]
      _ = z := by simp [Complex.I_mul_I]
  have hω'2 : ∀ z : ℂ, (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z) = -Complex.I * z := by
    intro z
    calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z)
        = ((Complex.I * Complex.I) * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = ((-1) * Complex.I) * z := by rw [Complex.I_mul_I, omega_sq]
      _ = -Complex.I * z := by ring
  have hsplit : ccx3Mid =
      [.h 2] ++ [.cnot 1 2 (by decide)] ++ tdg 2 ++ [.cnot 0 2 (by decide)] ++
      [.t 2] ++ [.cnot 1 2 (by decide)] ++ tdg 2 ++ [.cnot 0 2 (by decide)] ++
      [.t 2] ++ [.h 2] := by
    simp [ccx3Mid, List.append_assoc]
  set α₀ : ℂ := if c then 0 else 1
  set β₀ : ℂ := if c then 1 else 0
  have hket : ket (q3 a b c) = ket3 a b α₀ β₀ := by
    cases c <;> simp [ket3, α₀, β₀]
  rw [hsplit, hket]
  simp only [circUnitary_append, act_mul]
  change act (circUnitary [.h 2]) (act (circUnitary [.t 2]) (act (circUnitary [.cnot 0 2 (by decide)])
    (act (circUnitary (tdg 2)) (act (circUnitary [.cnot 1 2 (by decide)]) (act (circUnitary [.t 2])
      (act (circUnitary [.cnot 0 2 (by decide)]) (act (circUnitary (tdg 2))
        (act (circUnitary [.cnot 1 2 (by decide)]) (act (circUnitary [.h 2])
          (ket3 a b α₀ β₀)))))))))) = _
  rw [ket3_h2, ket3_cnot12]
  cases b
  · rw [if_neg Bool.false_ne_true, ket3_tdg2, ket3_cnot02]
    cases a
    · rw [if_neg Bool.false_ne_true, ket3_t2, hωω',
        ket3_cnot12, if_neg Bool.false_ne_true, ket3_tdg2, ket3_cnot02,
        if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_h2]
      have h1 : s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = α₀ := by
        calc s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = (s * s) * (2 * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * α₀) := by rw [hs2]
          _ = α₀ := by ring
      have h2 : s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = β₀ := by
        calc s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = (s * s) * (2 * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * β₀) := by rw [hs2]
          _ = β₀ := by ring
      change ket3 false false (s * (s * (α₀ + β₀) + s * (α₀ - β₀))) (s * (s * (α₀ + β₀) - s * (α₀ - β₀))) = _
      rw [h1, h2, ← hket]; simp
    · rw [if_pos rfl, ket3_t2, ket3_cnot12, if_neg Bool.false_ne_true,
        ket3_tdg2, hω'ω, ket3_cnot02, if_pos rfl,
        ket3_t2, hωω', ket3_h2]
      have h1 : s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = α₀ := by
        calc s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = (s * s) * (2 * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * α₀) := by rw [hs2]
          _ = α₀ := by ring
      have h2 : s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = β₀ := by
        calc s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = (s * s) * (2 * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * β₀) := by rw [hs2]
          _ = β₀ := by ring
      change ket3 true false (s * (s * (α₀ + β₀) + s * (α₀ - β₀))) (s * (s * (α₀ + β₀) - s * (α₀ - β₀))) = _
      rw [h1, h2, ← hket]; simp
  · rw [if_pos rfl, ket3_tdg2, ket3_cnot02]
    cases a
    · rw [if_neg Bool.false_ne_true, ket3_t2, hωω',
        ket3_cnot12, if_pos rfl, ket3_tdg2, ket3_cnot02, if_neg Bool.false_ne_true,
        ket3_t2, hωω', ket3_h2]
      have h1 : s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = α₀ := by
        calc s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = (s * s) * (2 * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * α₀) := by rw [hs2]
          _ = α₀ := by ring
      have h2 : s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = β₀ := by
        calc s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = (s * s) * (2 * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * β₀) := by rw [hs2]
          _ = β₀ := by ring
      change ket3 false true (s * (s * (α₀ + β₀) + s * (α₀ - β₀))) (s * (s * (α₀ + β₀) - s * (α₀ - β₀))) = _
      rw [h1, h2, ← hket]; simp
    · rw [if_pos rfl, ket3_t2, ket3_cnot12, if_pos rfl,
        ket3_tdg2, hω'2, ket3_cnot02, if_pos rfl,
        ket3_t2, hω2, ket3_h2]
      have h1 : s * (-Complex.I * (s * (α₀ + β₀)) + Complex.I * (s * (α₀ - β₀))) = -Complex.I * β₀ := by
        calc s * (-Complex.I * (s * (α₀ + β₀)) + Complex.I * (s * (α₀ - β₀)))
            = (s * s) * (-2 * Complex.I * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (-2 * Complex.I * β₀) := by rw [hs2]
          _ = -Complex.I * β₀ := by ring
      have h2 : s * (-Complex.I * (s * (α₀ + β₀)) - Complex.I * (s * (α₀ - β₀))) = -Complex.I * α₀ := by
        calc s * (-Complex.I * (s * (α₀ + β₀)) - Complex.I * (s * (α₀ - β₀)))
            = (s * s) * (-2 * Complex.I * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (-2 * Complex.I * α₀) := by rw [hs2]
          _ = -Complex.I * α₀ := by ring
      change ket3 true true (s * (-Complex.I * (s * (α₀ + β₀)) + Complex.I * (s * (α₀ - β₀))))
        (s * (-Complex.I * (s * (α₀ + β₀)) - Complex.I * (s * (α₀ - β₀)))) = _
      rw [h1, h2]
      cases c <;> simp [ket3, α₀, β₀]

lemma act_ccx3_ket (q : Qubits 3) :
    act (circUnitary ccx3) (ket q) =
      ket (Function.update q 2 (xor (q 2) (q 0 && q 1))) := by
  rw [q3_eq_iff q]
  change act (circUnitary ccx3) (ket (q3 (q 0) (q 1) (q 2))) =
      ket (Function.update (q3 (q 0) (q 1) (q 2)) 2 (xor (q 2) (q 0 && q 1)))
  rw [update_q3_2]
  have hsplit : ccx3 =
      ccx3Mid ++ [.t 1] ++ [.cnot 0 1 (by decide)] ++ [.t 0] ++ tdg 1 ++ [.cnot 0 1 (by decide)] := by
    simp [ccx3, List.append_assoc]
  rw [hsplit]
  simp only [circUnitary_append, act_mul, act_ccx3Mid_ket]
  change act (circUnitary [.cnot 0 1 (by decide)]) (act (circUnitary (tdg 1))
    (act (circUnitary [.t 0]) (act (circUnitary [.cnot 0 1 (by decide)])
      (act (circUnitary [.t 1]) ((if q 0 && q 1 then -Complex.I else 1) •
        ket (q3 (q 0) (q 1) (xor (q 2) (q 0 && q 1)))))))) = _
  cases h0 : q 0 <;> cases h1 : q 1
  · simp only [act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Bool.xor_false, one_smul]
  · simp only [act_smul, act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Bool.xor_false, one_smul, smul_smul]
    rw [show Complex.exp (Complex.I * Real.pi / 4) * (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) = 1 by
      calc Complex.exp (Complex.I * Real.pi / 4) * (-Complex.I * Complex.exp (Complex.I * Real.pi / 4))
          = -Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) := by ring
        _ = -Complex.I * Complex.I := by rw [omega_sq]
        _ = 1 := by simp [Complex.I_mul_I]]
    simp [one_smul]
  · simp only [act_smul, act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, one_smul, smul_smul]
    rw [show Complex.exp (Complex.I * Real.pi / 4) * (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) = 1 by
      calc Complex.exp (Complex.I * Real.pi / 4) * (-Complex.I * Complex.exp (Complex.I * Real.pi / 4))
          = -Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) := by ring
        _ = -Complex.I * Complex.I := by rw [omega_sq]
        _ = 1 := by simp [Complex.I_mul_I]]
    simp [one_smul]
  · simp only [act_smul, act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.true_and, ↓reduceIte, Bool.xor_true, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, smul_smul, mul_one]
    rw [show (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * Complex.exp (Complex.I * Real.pi / 4) = 1 by
      calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * Complex.exp (Complex.I * Real.pi / 4)
          = -Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) := by ring
        _ = -Complex.I * Complex.I := by rw [omega_sq]
        _ = 1 := by simp [Complex.I_mul_I]]
    simp [one_smul]

lemma circUnitary_ccx3 :
    circUnitary ccx3 =
      permMat (fun q : Qubits 3 => Function.update q 2 (xor (q 2) (q 0 && q 1))) := by
  apply matrix_eq_of_act_ket
  intro q
  rw [act_ccx3_ket, act_permMat]

lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    let agree (u : Qubits n) : Prop := ∀ a : Fin n, a ∉ Set.range w → y a = u a
    let mkU (v : Qubits k) : Qubits n := fun a => if h : ∃ i, w i = a then v h.choose else y a
    have hmkU_w : ∀ v i, mkU v (w i) = v i := by
      intro v i
      have hex : ∃ j, w j = w i := ⟨i, rfl⟩
      simp only [mkU, dif_pos hex]
      congr 1
      exact w.injective hex.choose_spec
    have hmkU_off : ∀ v, agree (mkU v) := by
      intro v a ha
      have hneg : ¬ ∃ i, w i = a := by simpa [Set.mem_range] using ha
      simp only [mkU, dif_neg hneg]
    have hmkU_id : ∀ u, agree u → mkU (fun i => u (w i)) = u := by
      intro u hu
      funext a
      by_cases hex : ∃ i, w i = a
      · rcases hex with ⟨i, rfl⟩; exact hmkU_w (fun i => u (w i)) i
      · simp only [mkU, dif_neg hex]; exact hu a (fun ⟨i, hi⟩ => hex ⟨i, hi⟩)
    have hsum1 : (∑ u : Qubits n,
          (if agree u then A (y ∘ w) (u ∘ w) else 0) *
          (if ∀ a, a ∉ Set.range w → u a = z a then B (u ∘ w) (z ∘ w) else 0)) =
        ∑ u ∈ Finset.univ.filter agree, A (y ∘ w) (u ∘ w) * B (u ∘ w) (z ∘ w) := by
      have hrew : (∑ u : Qubits n,
            (if agree u then A (y ∘ w) (u ∘ w) else 0) *
            (if ∀ a, a ∉ Set.range w → u a = z a then B (u ∘ w) (z ∘ w) else 0)) =
          ∑ u : Qubits n, if agree u then A (y ∘ w) (u ∘ w) * B (u ∘ w) (z ∘ w) else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hua : agree u
        · have huz : ∀ a, a ∉ Set.range w → u a = z a := fun a ha => (hua a ha).symm.trans (hyz a ha)
          rw [if_pos hua, if_pos huz, if_pos hua]
        · rw [if_neg hua, zero_mul, if_neg hua]
      rw [hrew, ← Finset.sum_filter]
    rw [hsum1]
    refine Finset.sum_nbij' mkU (fun (u : Qubits n) (i : Fin k) => u (w i)) ?_ ?_ ?_ ?_ ?_
    · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmkU_off v⟩
    · intro u _; exact Finset.mem_univ _
    · intro v _; funext i; exact hmkU_w v i
    · intro u hu; exact hmkU_id u (Finset.mem_filter.mp hu).2
    · intro v _
      have hcomp : mkU v ∘ w = v := by funext i; exact hmkU_w v i
      rw [hcomp]
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with h1 h2
    · exfalso; exact hyz fun a ha => (h1 a ha).trans (h2 a ha)
    · simp
    · simp
    · simp

lemma embedOp_trans {k m n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin m) (e : Fin m ↪ Fin n) :
    embedOp (embedOp M w) e = embedOp M (w.trans e) := by
  ext y z
  simp only [embedOp, Matrix.of_apply]
  have hiff : ((∀ a : Fin n, a ∉ Set.range e → y a = z a) ∧
      (∀ b : Fin m, b ∉ Set.range w → y (e b) = z (e b))) ↔
      (∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a) := by
    constructor
    · rintro ⟨h1, h2⟩ a ha
      by_cases hae : a ∈ Set.range e
      · rcases hae with ⟨b, rfl⟩
        exact h2 b fun ⟨i, hi⟩ => ha ⟨i, by simp [hi]⟩
      · exact h1 a hae
    · intro h
      refine ⟨fun a ha => h a fun ⟨i, hi⟩ => ha ⟨w i, by simpa using hi⟩, ?_⟩
      intro b hb
      apply h (e b)
      rintro ⟨i, hi⟩
      exact hb ⟨i, e.injective hi⟩
  have hc1 : (y ∘ e) ∘ w = y ∘ ⇑(w.trans e) := rfl
  have hc2 : (z ∘ e) ∘ w = z ∘ ⇑(w.trans e) := rfl
  by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
  · by_cases h2 : ∀ b : Fin m, b ∉ Set.range w → (y ∘ e) b = (z ∘ e) b
    · have h3 : ∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a := hiff.mp ⟨h1, h2⟩
      rw [if_pos h1, if_pos h2, if_pos h3, hc1, hc2]
    · have h3 : ¬ (∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a) :=
        fun h => h2 (hiff.mpr h).2
      rw [if_pos h1, if_neg h2, if_neg h3]
  · have h3 : ¬ (∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a) :=
      fun h => h1 (hiff.mpr h).1
    rw [if_neg h1, if_neg h3]

lemma instrApp_mapInstr {m n : ℕ} (e : Fin m ↪ Fin n) (ins : Instr m) :
    embedOp (instrApp (mapInstr e ins)).gate.mat (instrApp (mapInstr e ins)).wires =
      embedOp (instrApp ins).gate.mat ((instrApp ins).wires.trans e) := by
  cases ins with
  | h i | s i | t i | x i =>
    simp only [mapInstr, instrApp]
    congr 1
  | cnot i j hij =>
    simp only [mapInstr, instrApp]
    congr 1
    ext a
    fin_cases a <;> rfl

lemma circUnitary_mapCirc {m n : ℕ} (e : Fin m ↪ Fin n) (c : List (Instr m)) :
    circUnitary (mapCirc e c) = embedOp (circUnitary c) e := by
  induction c with
  | nil => simp [mapCirc, circUnitary_nil, embedOp_one]
  | cons g c ih =>
    have hc1 : mapCirc e (g :: c) = [mapInstr e g] ++ mapCirc e c := rfl
    have hc2 : g :: c = [g] ++ c := rfl
    rw [hc1, hc2, circUnitary_append, circUnitary_append, ih, embedOp_mul]
    congr 1
    simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one]
    rw [instrApp_mapInstr, ← embedOp_trans]

def wire3 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Fin 3 ↪ Fin n :=
  ⟨![i, j, k], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

@[simp] lemma wire3_0 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 0 = i := rfl
@[simp] lemma wire3_1 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 1 = j := rfl
@[simp] lemma wire3_2 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 2 = k := rfl

lemma embedOp_wire3_ccx {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    embedOp (permMat (fun q : Qubits 3 => Function.update q 2 (xor (q 2) (q 0 && q 1))))
        (wire3 i j k hij hik hjk) =
      permMat (fun q : Qubits n => Function.update q k (xor (q k) (q i && q j))) := by
  let e := wire3 i j k hij hik hjk
  ext y z
  simp only [embedOp, permMat, Matrix.of_apply]
  by_cases hy : y = Function.update z k (xor (z k) (z i && z j))
  · subst hy
    rw [if_pos rfl, if_pos]
    · rw [if_pos]
      ext a; fin_cases a
      · simp [hik]
      · simp [hjk]
      · simp
    · intro a ha
      have hak : a ≠ k := fun heq => ha ⟨2, by simp [heq]⟩
      simp [hak]
  · rw [if_neg hy]
    by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
    · rw [if_pos h1]
      by_cases h2 : y ∘ e = Function.update (z ∘ e) 2 (xor ((z ∘ e) 2) ((z ∘ e) 0 && (z ∘ e) 1))
      · exfalso
        apply hy
        funext a
        by_cases hak : a = k
        · subst hak
          have h22 := congrFun h2 2
          simpa [e, wire3_0, wire3_1, wire3_2] using h22
        · by_cases hai : a = i
          · subst hai
            have h20 := congrFun h2 0
            simpa [e, wire3_0, hak] using h20
          · by_cases haj : a = j
            · subst haj
              have h21 := congrFun h2 1
              simpa [e, wire3_1, hak] using h21
            · have ha_range : a ∉ Set.range e := by
                rintro ⟨b, hb⟩
                fin_cases b
                · exact hai (by simpa [e, wire3_0] using hb.symm)
                · exact haj (by simpa [e, wire3_1] using hb.symm)
                · exact hak (by simpa [e, wire3_2] using hb.symm)
              simpa [hak] using h1 a ha_range
      · rw [if_neg h2]
    · rw [if_neg h1]

inductive RevGate (n : ℕ) where
  | x (i : Fin n)
  | cnot (i j : Fin n) (hij : i ≠ j)
  | ccx (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)

def RevGate.eval {n : ℕ} : RevGate n → Qubits n → Qubits n
  | .x i, q => Function.update q i (!q i)
  | .cnot i j _, q => Function.update q j (xor (q j) (q i))
  | .ccx i j k _ _ _, q => Function.update q k (xor (q k) (q i && q j))

lemma RevGate.eval_involutive {n : ℕ} (g : RevGate n) (q : Qubits n) :
    g.eval (g.eval q) = q := by
  cases g with
  | x i =>
    funext a; by_cases ha : a = i
    · subst ha; simp [RevGate.eval]
    · simp [RevGate.eval, ha]
  | cnot i j hij =>
    funext a; by_cases ha : a = j
    · subst ha; simp [RevGate.eval, hij]
    · simp [RevGate.eval, ha]
  | ccx i j k hij hik hjk =>
    funext a; by_cases ha : a = k
    · subst ha; simp [RevGate.eval, hik, hjk]
    · simp [RevGate.eval, ha]

def evalRev {n : ℕ} (gs : List (RevGate n)) (q : Qubits n) : Qubits n :=
  gs.foldl (fun s g => g.eval s) q

@[simp] lemma evalRev_nil {n : ℕ} (q : Qubits n) : evalRev [] q = q := rfl

@[simp] lemma evalRev_cons {n : ℕ} (g : RevGate n) (gs : List (RevGate n)) (q : Qubits n) :
    evalRev (g :: gs) q = evalRev gs (g.eval q) := rfl

@[simp] lemma evalRev_append {n : ℕ} (gs₁ gs₂ : List (RevGate n)) (q : Qubits n) :
    evalRev (gs₁ ++ gs₂) q = evalRev gs₂ (evalRev gs₁ q) := by
  simp [evalRev, List.foldl_append]

lemma evalRev_reverse {n : ℕ} (gs : List (RevGate n)) (q : Qubits n) :
    evalRev gs.reverse (evalRev gs q) = q := by
  induction gs generalizing q with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, evalRev_cons, evalRev_append, ih, evalRev_cons, evalRev_nil,
      RevGate.eval_involutive]

def RevGate.compile {n : ℕ} : RevGate n → List (Instr n)
  | .x i => [.x i]
  | .cnot i j hij => [.cnot i j hij]
  | .ccx i j k hij hik hjk => mapCirc (wire3 i j k hij hik hjk) ccx3

def compileRev {n : ℕ} (gs : List (RevGate n)) : List (Instr n) :=
  gs.flatMap RevGate.compile

lemma compileRev_append {n : ℕ} (gs₁ gs₂ : List (RevGate n)) :
    compileRev (gs₁ ++ gs₂) = compileRev gs₁ ++ compileRev gs₂ := by
  simp [compileRev, List.flatMap_append]

lemma circUnitary_compile {n : ℕ} (g : RevGate n) :
    circUnitary g.compile = permMat g.eval := by
  cases g with
  | x i => exact instr_x_unitary i
  | cnot i j hij => exact instr_cnot_unitary i j hij
  | ccx i j k hij hik hjk =>
    dsimp [RevGate.compile, RevGate.eval]
    rw [circUnitary_mapCirc, circUnitary_ccx3, embedOp_wire3_ccx]
    rfl

lemma circUnitary_compileRev {n : ℕ} (gs : List (RevGate n)) :
    circUnitary (compileRev gs) = permMat (evalRev gs) := by
  induction gs with
  | nil =>
    ext y z
    by_cases h : y = z <;>
      simp [compileRev, evalRev, circUnitary_nil, permMat, h]
  | cons g gs ih =>
    have hcons : g :: gs = [g] ++ gs := rfl
    rw [hcons, compileRev_append, circUnitary_append, ih]
    have hg : compileRev [g] = g.compile := List.append_nil _
    rw [hg, circUnitary_compile, permMat_mul]
    rfl

lemma compileRev_length_le {n : ℕ} (gs : List (RevGate n)) :
    (compileRev gs).length ≤ 25 * gs.length := by
  induction gs with
  | nil => simp [compileRev]
  | cons g gs ih =>
    have hg : g.compile.length ≤ 25 := by
      cases g with
      | x i => simp [RevGate.compile]
      | cnot i j hij => simp [RevGate.compile]
      | ccx i j k hij hik hjk =>
        change (mapCirc (wire3 i j k hij hik hjk) ccx3).length ≤ 25
        change (ccx3.map (mapInstr (wire3 i j k hij hik hjk))).length ≤ 25
        rw [List.length_map]
        decide
    simp only [compileRev, List.flatMap_cons, List.length_append, List.length_cons]
    have ih' : (compileRev gs).length ≤ 25 * gs.length := ih
    unfold compileRev at ih'
    omega

lemma implements_of_act_ket_perm {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] {n : ℕ}
    (U : Matrix (Qubits n) (Qubits n) ℂ) (cin : X → Qubits n) (cout : Y → Qubits n)
    (f : X → Y) (h : ∀ x : X, act U (ket (cin x)) = ket (cout (f x))) (ε : ℝ) (hε : 0 ≤ ε) :
    Implements U cin cout (permMat f) ε := by
  intro ψ
  have hembed_in : embedVec cin ψ = ∑ x : X, ψ x • ket (cin x) := by
    apply WithLp.ofLp_injective
    funext q
    rw [ofLp_sum, Finset.sum_apply]
    simp only [embedVec, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, ket_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : cin x = q
    · simp [hx]
    · simp [hx, Ne.symm hx]
  have hembed_out : embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) =
      ∑ x : X, ψ x • ket (cout (f x)) := by
    apply WithLp.ofLp_injective
    funext q
    rw [ofLp_sum, Finset.sum_apply]
    simp only [embedVec, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, ket_apply,
      Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
    calc (∑ y : Y, if cout y = q then ∑ x : X, (if y = f x then (1 : ℂ) else 0) * ψ x else 0)
        = ∑ y : Y, ∑ x : X, (if cout y = q then if y = f x then ψ x else 0 else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            split_ifs with hy
            · refine Finset.sum_congr rfl fun x _ => ?_
              split_ifs <;> simp
            · simp
      _ = ∑ x : X, ∑ y : Y, (if y = f x then if cout y = q then ψ x else 0 else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            by_cases h1 : cout y = q <;> by_cases h2 : y = f x <;> simp [h1, h2]
      _ = ∑ x : X, if cout (f x) = q then ψ x else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single (f x)]
            · simp
            · intro y _ hy; simp [hy]
            · intro hm; exact absurd (Finset.mem_univ (f x)) hm
      _ = ∑ x : X, ψ x * (if q = cout (f x) then 1 else 0) := by
            refine Finset.sum_congr rfl fun x _ => by
              by_cases hq : q = cout (f x) <;> simp [hq, eq_comm]
  have hact : act U (embedVec cin ψ) =
      embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) := by
    rw [hembed_in, hembed_out, act_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [act_smul, h x]
  rw [hact, sub_self, norm_zero]
  exact mul_nonneg hε (norm_nonneg ψ)

def swapRev {n : ℕ} (a b : Fin n) (hab : a ≠ b) : List (RevGate n) :=
  [.cnot a b hab, .cnot b a hab.symm, .cnot a b hab]

@[simp]
lemma evalRev_swapRev {n : ℕ} (a b : Fin n) (hab : a ≠ b) (q : Qubits n) :
    evalRev (swapRev a b hab) q = fun i => if i = a then q b else if i = b then q a else q i := by
  simp only [swapRev, evalRev_cons, evalRev_nil, RevGate.eval]
  funext i
  by_cases ha : i = a
  · subst ha
    simp only [Function.update_apply, hab, hab.symm, ↓reduceIte]
    cases q i <;> cases q b <;> rfl
  · by_cases hb : i = b
    · subst hb
      simp only [Function.update_apply, ha, Ne.symm ha, ↓reduceIte]
      cases q a <;> cases q i <;> rfl
    · simp [ha, hb]

lemma embedOp_conjTranspose {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    (embedOp M w).conjTranspose = embedOp M.conjTranspose w := by
  ext y z
  simp only [Matrix.conjTranspose_apply, embedOp, Matrix.of_apply]
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → z a = y a
  · have h' : ∀ a : Fin n, a ∉ Set.range w → y a = z a := fun a ha => (h a ha).symm
    rw [if_pos h, if_pos h']
  · have h' : ¬ (∀ a : Fin n, a ∉ Set.range w → y a = z a) := fun h1 => h fun a ha => (h1 a ha).symm
    rw [if_neg h, if_neg h', star_zero]

lemma embedOp_iso {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    (hM : M.conjTranspose * M = 1) :
    (embedOp M w).conjTranspose * embedOp M w = 1 := by
  rw [embedOp_conjTranspose, ← embedOp_mul, hM, embedOp_one]

lemma submatrix1_iso (M : Matrix Bool Bool ℂ) (hM : M.conjTranspose * M = 1) :
    (M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)).conjTranspose *
      (M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) = 1 := by
  ext y z
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply]
  let e1 : Qubits 1 ≃ Bool :=
    ⟨fun q => q 0, fun b _ => b, fun q => funext fun a => by fin_cases a; rfl, fun _ => rfl⟩
  have hm := congrFun (congrFun hM (y 0)) (z 0)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hm
  rw [Fintype.sum_equiv e1 (fun q => star (M (q 0) (y 0)) * M (q 0) (z 0))
    (fun b => star (M b (y 0)) * M b (z 0)) (fun _ => rfl), hm]
  by_cases hyz : y = z
  · subst hyz; simp
  · have hne : y 0 ≠ z 0 := fun h => hyz (funext fun a => by fin_cases a; exact h)
    simp [hyz, hne]

lemma hadamard_unitary : hadamard.conjTranspose * hadamard = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hadamard, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_bool]
  have hsq : star ((Complex.ofReal (Real.sqrt 2))⁻¹ : ℂ) * ((Complex.ofReal (Real.sqrt 2))⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    rw [RCLike.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  cases a <;> cases b <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    Bool.and_true, Bool.and_false, star_neg, neg_mul, mul_neg, neg_neg]
  · rw [hsq]; norm_num
  · ring
  · ring
  · rw [hsq]; norm_num

lemma phaseS_unitary : phaseS.conjTranspose * phaseS = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, phaseS, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Fintype.sum_bool]
  cases a <;> cases b <;> simp [Complex.I_mul_I]

lemma gateT_unitary : gateT.conjTranspose * gateT = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gateT, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Fintype.sum_bool]
  cases a <;> cases b <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, one_mul,
    star_one, mul_zero, add_zero] <;> try (first | rfl | norm_num)
  rw [← Complex.exp_conj]
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, ← Complex.exp_add]
  have h0 : -Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 = 0 := by ring
  rw [h0, Complex.exp_zero]

lemma pauliX_unitary : pauliX.conjTranspose * pauliX = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pauliX, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_bool]
  cases a <;> cases b <;> simp

lemma cnot_unitary :
    (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1))).conjTranspose *
      (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1))) = 1 := by
  ext y z
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply, cnot, Matrix.of_apply]
  let e2 : Qubits 2 ≃ Bool × Bool :=
    ⟨fun q => (q 0, q 1), fun p a => if a = 0 then p.1 else p.2,
      fun q => funext fun a => by fin_cases a <;> rfl,
      fun p => by ext <;> rfl⟩
  rw [Fintype.sum_equiv e2
    (fun q => star (if q 0 = y 0 ∧ q 1 = xor (y 1) (y 0) then (1 : ℂ) else 0) *
      (if q 0 = z 0 ∧ q 1 = xor (z 1) (z 0) then (1 : ℂ) else 0))
    (fun p => star (if p.1 = y 0 ∧ p.2 = xor (y 1) (y 0) then (1 : ℂ) else 0) *
      (if p.1 = z 0 ∧ p.2 = xor (z 1) (z 0) then (1 : ℂ) else 0))
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  by_cases hyz : y = z
  · subst hyz; cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp [hy0, hy1]
  · have hne : y 0 ≠ z 0 ∨ y 1 ≠ z 1 := by
      by_contra h; push_neg at h
      apply hyz; funext a; fin_cases a <;> simp [h.1, h.2]
    rw [if_neg hyz]
    cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hz0 : z 0 <;> cases hz1 : z 1 <;> simp_all

lemma instrApp_iso {n : ℕ} (ins : Instr n) :
    (embedOp (instrApp ins).gate.mat (instrApp ins).wires).conjTranspose *
      embedOp (instrApp ins).gate.mat (instrApp ins).wires = 1 := by
  cases ins with
  | h i => exact embedOp_iso _ _ (submatrix1_iso hadamard hadamard_unitary)
  | s i => exact embedOp_iso _ _ (submatrix1_iso phaseS phaseS_unitary)
  | t i => exact embedOp_iso _ _ (submatrix1_iso gateT gateT_unitary)
  | x i => exact embedOp_iso _ _ (submatrix1_iso pauliX pauliX_unitary)
  | cnot i j hij => exact embedOp_iso _ _ cnot_unitary

lemma circUnitary_iso {n : ℕ} (c : List (Instr n)) :
    (circUnitary c).conjTranspose * circUnitary c = 1 := by
  induction c with
  | nil => simp [circUnitary_nil]
  | cons g gs ih =>
    have hcons : g :: gs = [g] ++ gs := rfl
    rw [hcons, circUnitary_append, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (circUnitary gs).conjTranspose (circUnitary gs), ih, Matrix.one_mul]
    have hg : circUnitary [g] = embedOp (instrApp g).gate.mat (instrApp g).wires := by
      simp [circUnitary, Circuit.unitary]
    rw [hg]
    exact instrApp_iso g


/-! ### Section 2: Hard-block input routing map and code injectivity -/

def hardInMap (D : FieldData) (x : InRegHard D) : D.Lab × Option D.Lab :=
  match x.1.1.1 with
  | .inr γ => (γ, if x.1.1.2.2.1 then (match x.1.1.2.1 with | .inl ab => some ab.1 | .inr _ => none) else none)
  | .inl _ => (0, none)

lemma validIn_hard_eq (D : FieldData) (x : InRegHard D) :
    ∃ (γ : D.Lab) (κ : D.BIrr) (ω : Bool) (hv : ValidIn D (.inr γ) κ ω (.inr γ)),
      x.1 = ⟨(.inr γ, κ, ω, .inr γ), hv⟩ ∧
      (ω = false → κ = .inr γ) ∧
      (∀ ab, ω = true → κ = .inl ab → ab.1 + ab.2 = γ) := by
  rcases x with ⟨⟨⟨l, κ, ω, lt⟩, hv⟩, hh⟩
  cases l with
  | inl _ => simp [isHardIn] at hh
  | inr γ =>
    cases lt with
    | inl _ => simp [isHardIn] at hh
    | inr γ' =>
      have hγγ' : γ' = γ := by
        cases ω
        · simp only [ValidIn, Bool.false_eq_true, ↓reduceIte] at hv
          exact congrArg (fun b : D.BIrr => match b with | .inr x => x | .inl _ => 0) hv.2
        · simp only [ValidIn, ↓reduceIte] at hv
          rcases hv with ⟨ab, _, h1, h2⟩
          exact h2.symm.trans h1
      subst γ'
      refine ⟨γ, κ, ω, hv, rfl, ?_, ?_⟩
      · intro hω
        subst hω
        simp only [ValidIn, Bool.false_eq_true, ↓reduceIte] at hv
        exact hv.1
      · intro ab hω hκ
        subst hω hκ
        simp only [ValidIn, ↓reduceIte] at hv
        rcases hv with ⟨ab', h1, hsum, _⟩
        cases h1
        exact hsum

lemma two_le_labW (D : FieldData) : 2 ≤ D.labW := by
  by_contra h
  have hle : D.labW ≤ 1 := by omega
  have hpow : D.q ^ 2 ≤ 2 ^ 1 := (Nat.clog_le_iff_le_pow (by decide)).mp hle
  have := D.one_lt_q
  nlinarith

lemma four_le_labW (D : FieldData) (hq : 2 < D.q) : 4 ≤ D.labW := by
  by_contra h
  have hle : D.labW ≤ 3 := by omega
  have hpow : D.q ^ 2 ≤ 2 ^ 3 := (Nat.clog_le_iff_le_pow (by decide)).mp hle
  nlinarith

lemma q_sq_le_two_pow_labW (D : FieldData) : D.q ^ 2 ≤ 2 ^ D.labW :=
  (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl

lemma packNat_inj {m W : ℕ} {v₁ v₂ : Fin m → ℕ}
    (h₁ : ∀ j, v₁ j < 2 ^ W) (h₂ : ∀ j, v₂ j < 2 ^ W)
    (heq : packNat m W v₁ = packNat m W v₂) : v₁ = v₂ := by
  funext j
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < W
  · have hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
    have hidx : j.val * W + k < m * W := by
      have hj : j.val + 1 ≤ m := j.isLt
      calc j.val * W + k < j.val * W + W := Nat.add_lt_add_left hk _
        _ = (j.val + 1) * W := by ring
        _ ≤ m * W := Nat.mul_le_mul_right W hj
    have hbit := congrFun heq ⟨j.val * W + k, hidx⟩
    simp only [packNat] at hbit
    have hdiv : (j.val * W + k) / W = j.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hk, zero_add]
    have hmod : (j.val * W + k) % W = k := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk]
    simpa [hdiv, hmod] using hbit
  · have hk1 : 2 ^ W ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1' : v₁ j < 2 ^ k := lt_of_lt_of_le (h₁ j) hk1
    have h2' : v₂ j < 2 ^ k := lt_of_lt_of_le (h₂ j) hk1
    rw [Nat.testBit_lt_two_pow h1', Nat.testBit_lt_two_pow h2']

lemma append_castAdd {m n : ℕ} (u : Qubits m) (v : Qubits n) (i : Fin m) :
    Fin.append u v (Fin.castAdd n i) = u i := by
  simp [Fin.append, Fin.addCases]

lemma append_natAdd {m n : ℕ} (u : Qubits m) (v : Qubits n) (j : Fin n) :
    Fin.append u v (Fin.natAdd m j) = v j := by
  simp [Fin.append, Fin.addCases]

lemma gammaInCode_inj (D : FieldData) (hq : 2 < D.q) : Function.Injective D.gammaInCode := by
  haveI : NeZero (D.q - 1) := ⟨by omega⟩
  have hq_le_sq : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
  have hq_sq_lt : D.q - 1 < D.q ^ 2 := by omega
  have hpow : D.q ^ 2 ≤ 2 ^ D.labW := q_sq_le_two_pow_labW D
  have hlab_lt : ∀ α : D.Lab, α.val < 2 ^ D.labW := fun α =>
    lt_of_lt_of_le (lt_trans (ZMod.val_lt α) hq_sq_lt) hpow
  have h1_lt : 1 < 2 ^ D.labW := by have := two_le_labW D; exact lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) this)
  have h0_lt : 0 < 2 ^ D.labW := Nat.pos_of_ne_zero (by positivity)
  intro ⟨γ₁, c₁⟩ ⟨γ₂, c₂⟩ heq
  have hfst : packNat 1 D.labW ![γ₁.val] = packNat 1 D.labW ![γ₂.val] := by
    funext i
    have hi := congrFun heq (Fin.castAdd ((D.r + 1) * D.labW) i)
    simpa [FieldData.gammaInCode, append_castAdd] using hi
  have hsnd : D.tagCode (D.xEmb c₁) = D.tagCode (D.xEmb c₂) := by
    funext j
    have hj := congrFun heq (Fin.natAdd (1 * D.labW) j)
    simpa [FieldData.gammaInCode, append_natAdd] using hj
  have hγ_fn := packNat_inj (m := 1) (W := D.labW)
    (fun j => by fin_cases j; exact hlab_lt γ₁)
    (fun j => by fin_cases j; exact hlab_lt γ₂) hfst
  have hγ : γ₁ = γ₂ := ZMod.val_injective _ (congrFun hγ_fn 0)
  subst hγ
  have hc : c₁ = c₂ := by
    cases c₁ with
    | none =>
      cases c₂ with
      | none => rfl
      | some α₂ =>
        exfalso
        unfold FieldData.tagCode FieldData.xEmb at hsnd
        have htag := packNat_inj (m := D.r + 1) (W := D.labW)
          (fun j => by by_cases hj : j.val = 0 <;> simp [hj, FieldData.digit, h0_lt])
          (fun j => by by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;> simp [hj0, hj1, FieldData.digit, h1_lt, hlab_lt, h0_lt])
          hsnd
        have h0 := congrFun htag ⟨0, Nat.zero_lt_succ D.r⟩
        simp at h0
    | some α₁ =>
      cases c₂ with
      | none =>
        exfalso
        unfold FieldData.tagCode FieldData.xEmb at hsnd
        have htag := packNat_inj (m := D.r + 1) (W := D.labW)
          (fun j => by by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;> simp [hj0, hj1, FieldData.digit, h1_lt, hlab_lt, h0_lt])
          (fun j => by by_cases hj : j.val = 0 <;> simp [hj, FieldData.digit, h0_lt])
          hsnd
        have h0 := congrFun htag ⟨0, Nat.zero_lt_succ D.r⟩
        simp at h0
      | some α₂ =>
        unfold FieldData.tagCode FieldData.xEmb at hsnd
        have htag := packNat_inj (m := D.r + 1) (W := D.labW)
          (fun j => by by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;> simp [hj0, hj1, FieldData.digit, h1_lt, hlab_lt, h0_lt])
          (fun j => by by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;> simp [hj0, hj1, FieldData.digit, h1_lt, hlab_lt, h0_lt])
          hsnd
        have h1 := congrFun htag ⟨1, by have := D.hr; omega⟩
        simp only [Fin.val_one] at h1
        have hval : α₁.val = α₂.val := by simpa using h1
        exact congrArg some (ZMod.val_injective _ hval)
  subst hc
  rfl

lemma padTo_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (padTo n (m := m)) := by
  intro a b hab
  funext i
  have hi := congrFun hab ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  simpa [padTo, i.isLt] using hi


/-! ### Section 3: Reversible field primitives -/

def fieldSwapRev {W : ℕ} (L f1 f2 : ℕ) (h1 : (f1 + 1) * L ≤ W) (h2 : (f2 + 1) * L ≤ W)
    (hne : f1 ≠ f2) : List (RevGate W) :=
  (List.range L).attach.flatMap fun ⟨k, hk⟩ =>
    have hkL : k < L := List.mem_range.mp hk
    swapRev ⟨f1 * L + k, by nlinarith⟩ ⟨f2 * L + k, by nlinarith⟩
      (by
        intro heq
        have heq' : f1 * L + k = f2 * L + k := congrArg Fin.val heq
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : f1 * L + k < f2 * L := by
            calc f1 * L + k < f1 * L + L := by omega
              _ = (f1 + 1) * L := by ring
              _ ≤ f2 * L := Nat.mul_le_mul_right L hlt
          omega
        · have : f2 * L + k < f1 * L := by
            calc f2 * L + k < f2 * L + L := by omega
              _ = (f2 + 1) * L := by ring
              _ ≤ f1 * L := Nat.mul_le_mul_right L hgt
          omega)

lemma attach_flatMap_eq {α β : Type} (l : List α) (F : {x // x ∈ l} → List β) (g : α → List β)
    (h : ∀ x hx, F ⟨x, hx⟩ = g x) : l.attach.flatMap F = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.attach_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_map, h a List.mem_cons_self]
    congr 1
    exact ih (fun x => F ⟨x.1, List.mem_cons_of_mem a x.2⟩) (fun x hx => h x (List.mem_cons_of_mem a hx))

lemma attach_map_eq {α β : Type} (l : List α) (F : {x // x ∈ l} → β) (g : α → β)
    (h : ∀ x hx, F ⟨x, hx⟩ = g x) : l.attach.map F = l.map g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.attach_cons, List.map_cons, List.map_cons, List.map_map, h a List.mem_cons_self]
    congr 1
    exact ih (fun x => F ⟨x.1, List.mem_cons_of_mem a x.2⟩) (fun x hx => h x (List.mem_cons_of_mem a hx))

lemma field_shift_lt {W f1 f2 L i : ℕ} (h1 : f1 * L ≤ i) (h2 : i < f1 * L + L)
    (hW : (f2 + 1) * L ≤ W) : f2 * L + (i - f1 * L) < W := by
  have : i - f1 * L < L := by omega
  nlinarith

lemma field_shift_lt_m {W f1 f2 L m i : ℕ} (h1 : f1 * L ≤ i) (h2 : i < f1 * L + m)
    (hm : m ≤ L) (hW : (f2 + 1) * L ≤ W) : f2 * L + (i - f1 * L) < W := by
  have : i - f1 * L < L := by omega
  nlinarith

lemma evalRev_fieldSwapRev {W : ℕ} (L f1 f2 : ℕ) (h1 : (f1 + 1) * L ≤ W) (h2 : (f2 + 1) * L ≤ W)
    (hne : f1 ≠ f2) (q : Qubits W) :
    evalRev (fieldSwapRev L f1 f2 h1 h2 hne) q = fun i : Fin W =>
      if h1i : f1 * L ≤ i.val ∧ i.val < f1 * L + L then
        q ⟨f2 * L + (i.val - f1 * L), field_shift_lt h1i.1 h1i.2 h2⟩
      else if h2i : f2 * L ≤ i.val ∧ i.val < f2 * L + L then
        q ⟨f1 * L + (i.val - f2 * L), field_shift_lt h2i.1 h2i.2 h1⟩
      else q i := by
  let step : ℕ → List (RevGate W) := fun k =>
    if hk : k < L then
      swapRev ⟨f1 * L + k, by nlinarith⟩ ⟨f2 * L + k, by nlinarith⟩ (by
        intro heq; have heq' := congrArg Fin.val heq; dsimp only at heq'
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : f1 * L + k < f2 * L := by
            calc f1 * L + k < f1 * L + L := by omega
              _ = (f1 + 1) * L := by ring
              _ ≤ f2 * L := Nat.mul_le_mul_right L hlt
          omega
        · have : f2 * L + k < f1 * L := by
            calc f2 * L + k < f2 * L + L := by omega
              _ = (f2 + 1) * L := by ring
              _ ≤ f1 * L := Nat.mul_le_mul_right L hgt
          omega)
    else []
  have hflat_eq : fieldSwapRev L f1 f2 h1 h2 hne = (List.range L).flatMap step := by
    refine attach_flatMap_eq (List.range L) _ step fun k hk => ?_
    simp only [step, dif_pos (List.mem_range.mp hk)]
  have hloop : ∀ (m : ℕ) (hm : m ≤ L),
      evalRev ((List.range m).flatMap step) q = fun i : Fin W =>
        if h1i : f1 * L ≤ i.val ∧ i.val < f1 * L + m then
          q ⟨f2 * L + (i.val - f1 * L), field_shift_lt_m h1i.1 h1i.2 hm h2⟩
        else if h2i : f2 * L ≤ i.val ∧ i.val < f2 * L + m then
          q ⟨f1 * L + (i.val - f2 * L), field_shift_lt_m h2i.1 h2i.2 hm h1⟩
        else q i := by
    intro m
    induction m with
    | zero =>
      intro _
      ext i
      simp only [List.range_zero, List.flatMap_nil, evalRev_nil]
      rw [dif_neg (by omega), dif_neg (by omega)]
    | succ m ih =>
      intro hm
      have hm_lt : m < L := by omega
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalRev_append, ih (by omega)]
      simp only [step, dif_pos hm_lt, evalRev_swapRev]
      ext i
      by_cases hi1 : i = ⟨f1 * L + m, by nlinarith⟩
      · subst hi1
        have hdisj : ¬ (f1 * L ≤ f2 * L + m ∧ f2 * L + m < f1 * L + m) := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : f1 * L + m < f2 * L := by
              calc f1 * L + m < f1 * L + L := by omega
                _ = (f1 + 1) * L := by ring
                _ ≤ f2 * L := Nat.mul_le_mul_right L hlt
            omega
          · have : f2 * L + m < f1 * L := by
              calc f2 * L + m < f2 * L + L := by omega
                _ = (f2 + 1) * L := by ring
                _ ≤ f1 * L := Nat.mul_le_mul_right L hgt
            omega
        have h2not : ¬ (f2 * L ≤ f2 * L + m ∧ f2 * L + m < f2 * L + m) := by omega
        dsimp only
        rw [if_pos rfl, dif_neg hdisj, dif_neg h2not,
          dif_pos ⟨Nat.le_add_right _ _, by omega⟩]
        exact congrArg q (Fin.ext (by simp [Nat.add_sub_cancel_left]))
      · rw [if_neg hi1]
        by_cases hi2 : i = ⟨f2 * L + m, by nlinarith⟩
        · subst hi2
          have h1not : ¬ (f1 * L ≤ f1 * L + m ∧ f1 * L + m < f1 * L + m) := by omega
          have hdisj : ¬ (f2 * L ≤ f1 * L + m ∧ f1 * L + m < f2 * L + m) := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : f1 * L + m < f2 * L := by
                calc f1 * L + m < f1 * L + L := by omega
                  _ = (f1 + 1) * L := by ring
                  _ ≤ f2 * L := Nat.mul_le_mul_right L hlt
              omega
            · have : f2 * L + m < f1 * L := by
                calc f2 * L + m < f2 * L + L := by omega
                  _ = (f2 + 1) * L := by ring
                  _ ≤ f1 * L := Nat.mul_le_mul_right L hgt
              omega
          have h1not_s : ¬ (f1 * L ≤ f2 * L + m ∧ f2 * L + m < f1 * L + (m + 1)) := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : f1 * L + (m + 1) ≤ f2 * L := by
                calc f1 * L + (m + 1) ≤ f1 * L + L := by omega
                  _ = (f1 + 1) * L := by ring
                  _ ≤ f2 * L := Nat.mul_le_mul_right L hlt
              omega
            · have : f2 * L + m < f1 * L := by
                calc f2 * L + m < f2 * L + L := by omega
                  _ = (f2 + 1) * L := by ring
                  _ ≤ f1 * L := Nat.mul_le_mul_right L hgt
              omega
          dsimp only
          rw [if_pos rfl, dif_neg h1not, dif_neg hdisj, dif_neg h1not_s,
            dif_pos ⟨Nat.le_add_right _ _, by omega⟩]
          exact congrArg q (Fin.ext (by simp [Nat.add_sub_cancel_left]))
        · rw [if_neg hi2]
          have hiv1 : i.val ≠ f1 * L + m := fun h => hi1 (Fin.ext h)
          have hiv2 : i.val ≠ f2 * L + m := fun h => hi2 (Fin.ext h)
          by_cases h1m : f1 * L ≤ i.val ∧ i.val < f1 * L + m
          · have h1m' : f1 * L ≤ i.val ∧ i.val < f1 * L + (m + 1) := ⟨h1m.1, by omega⟩
            rw [dif_pos h1m, dif_pos h1m']
          · have h1m' : ¬ (f1 * L ≤ i.val ∧ i.val < f1 * L + (m + 1)) := by omega
            rw [dif_neg h1m, dif_neg h1m']
            by_cases h2m : f2 * L ≤ i.val ∧ i.val < f2 * L + m
            · have h2m' : f2 * L ≤ i.val ∧ i.val < f2 * L + (m + 1) := ⟨h2m.1, by omega⟩
              rw [dif_pos h2m, dif_pos h2m']
            · have h2m' : ¬ (f2 * L ≤ i.val ∧ i.val < f2 * L + (m + 1)) := by omega
              rw [dif_neg h2m, dif_neg h2m']
  rw [hflat_eq, hloop L le_rfl]

def fieldCopyRev {W : ℕ} (L f1 f2 : ℕ) (h1 : (f1 + 1) * L ≤ W) (h2 : (f2 + 1) * L ≤ W)
    (hne : f1 ≠ f2) : List (RevGate W) :=
  (List.range L).attach.map fun ⟨k, hk⟩ =>
    have hkL : k < L := List.mem_range.mp hk
    RevGate.cnot ⟨f1 * L + k, by nlinarith⟩ ⟨f2 * L + k, by nlinarith⟩
      (by
        intro heq
        have heq' := congrArg Fin.val heq; dsimp only at heq'
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : f1 * L + k < f2 * L := by
            calc f1 * L + k < f1 * L + L := by omega
              _ = (f1 + 1) * L := by ring
              _ ≤ f2 * L := Nat.mul_le_mul_right L hlt
          omega
        · have : f2 * L + k < f1 * L := by
            calc f2 * L + k < f2 * L + L := by omega
              _ = (f2 + 1) * L := by ring
              _ ≤ f1 * L := Nat.mul_le_mul_right L hgt
          omega)

lemma evalRev_fieldCopyRev {W : ℕ} (L f1 f2 : ℕ) (h1 : (f1 + 1) * L ≤ W) (h2 : (f2 + 1) * L ≤ W)
    (hne : f1 ≠ f2) (q : Qubits W) :
    evalRev (fieldCopyRev L f1 f2 h1 h2 hne) q = fun i : Fin W =>
      if h2i : f2 * L ≤ i.val ∧ i.val < f2 * L + L then
        xor (q i) (q ⟨f1 * L + (i.val - f2 * L), field_shift_lt h2i.1 h2i.2 h1⟩)
      else q i := by
  let step : ℕ → List (RevGate W) := fun k =>
    if hk : k < L then
      [RevGate.cnot ⟨f1 * L + k, by nlinarith⟩ ⟨f2 * L + k, by nlinarith⟩ (by
        intro heq; have heq' := congrArg Fin.val heq; dsimp only at heq'
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : f1 * L + k < f2 * L := by
            calc f1 * L + k < f1 * L + L := by omega
              _ = (f1 + 1) * L := by ring
              _ ≤ f2 * L := Nat.mul_le_mul_right L hlt
          omega
        · have : f2 * L + k < f1 * L := by
            calc f2 * L + k < f2 * L + L := by omega
              _ = (f2 + 1) * L := by ring
              _ ≤ f1 * L := Nat.mul_le_mul_right L hgt
          omega)]
    else []
  have hflat_eq : fieldCopyRev L f1 f2 h1 h2 hne = (List.range L).flatMap step := by
    change (List.range L).attach.map _ = (List.range L).flatMap step
    have hr : ∀ l : List ℕ, (hl : ∀ k ∈ l, k < L) →
        (l.attach.map fun ⟨k, hk⟩ =>
          RevGate.cnot (n := W) ⟨f1 * L + k, by have := hl k hk; nlinarith⟩
            ⟨f2 * L + k, by have := hl k hk; nlinarith⟩ (by
              intro heq; have heq' := congrArg Fin.val heq; dsimp only at heq'
              have := hl k hk
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : f1 * L + k < f2 * L := by
                  calc f1 * L + k < f1 * L + L := by omega
                    _ = (f1 + 1) * L := by ring
                    _ ≤ f2 * L := Nat.mul_le_mul_right L hlt
                omega
              · have : f2 * L + k < f1 * L := by
                  calc f2 * L + k < f2 * L + L := by omega
                    _ = (f2 + 1) * L := by ring
                    _ ≤ f1 * L := Nat.mul_le_mul_right L hgt
                omega)) = l.flatMap step := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a t ih =>
        intro hl
        have ha : a < L := hl a List.mem_cons_self
        rw [List.attach_cons, List.map_cons, List.map_map, List.flatMap_cons]
        simp only [step, dif_pos ha, List.singleton_append]
        congr 1
        exact ih (fun k hk => hl k (List.mem_cons_of_mem a hk))
    exact hr (List.range L) (fun k hk => List.mem_range.mp hk)
  have hloop : ∀ (m : ℕ) (hm : m ≤ L),
      evalRev ((List.range m).flatMap step) q = fun i : Fin W =>
        if h2i : f2 * L ≤ i.val ∧ i.val < f2 * L + m then
          xor (q i) (q ⟨f1 * L + (i.val - f2 * L), field_shift_lt_m h2i.1 h2i.2 hm h1⟩)
        else q i := by
    intro m
    induction m with
    | zero =>
      intro _
      ext i
      simp only [List.range_zero, List.flatMap_nil, evalRev_nil]
      rw [dif_neg (by omega)]
    | succ m ih =>
      intro hm
      have hm_lt : m < L := by omega
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalRev_append, ih (by omega)]
      simp only [step, dif_pos hm_lt, evalRev_cons, evalRev_nil, RevGate.eval]
      ext i
      by_cases hi : i = ⟨f2 * L + m, by nlinarith⟩
      · subst hi
        have hnot2 : ¬ (f2 * L ≤ f2 * L + m ∧ f2 * L + m < f2 * L + m) := by omega
        have hnot1 : ¬ (f2 * L ≤ f1 * L + m ∧ f1 * L + m < f2 * L + m) := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : f1 * L + m < f2 * L := by
              calc f1 * L + m < f1 * L + L := by omega
                _ = (f1 + 1) * L := by ring
                _ ≤ f2 * L := Nat.mul_le_mul_right L hlt
            omega
          · have : f2 * L + m < f1 * L := by
              calc f2 * L + m < f2 * L + L := by omega
                _ = (f2 + 1) * L := by ring
                _ ≤ f1 * L := Nat.mul_le_mul_right L hgt
            omega
        dsimp only
        rw [Function.update_self, dif_neg hnot2, dif_neg hnot1,
          dif_pos ⟨Nat.le_add_right _ _, by omega⟩]
        congr 2
        exact Fin.ext (by simp [Nat.add_sub_cancel_left])
      · rw [Function.update_of_ne hi]
        have hiv : i.val ≠ f2 * L + m := fun h => hi (Fin.ext h)
        by_cases h2m : f2 * L ≤ i.val ∧ i.val < f2 * L + m
        · have h2m' : f2 * L ≤ i.val ∧ i.val < f2 * L + (m + 1) := ⟨h2m.1, by omega⟩
          rw [dif_pos h2m, dif_pos h2m']
        · have h2m' : ¬ (f2 * L ≤ i.val ∧ i.val < f2 * L + (m + 1)) := by omega
          rw [dif_neg h2m, dif_neg h2m']
  rw [hflat_eq, hloop L le_rfl]

lemma packNat_field {m W : ℕ} (hW : 0 < W) (v : Fin m → ℕ) (f : Fin m) (k : ℕ) (hk : k < W) :
    packNat m W v ⟨f.val * W + k, by
      have hf := f.isLt
      calc f.val * W + k < f.val * W + W := Nat.add_lt_add_left hk _
        _ = (f.val + 1) * W := by ring
        _ ≤ m * W := Nat.mul_le_mul_right W hf⟩ = Nat.testBit (v f) k := by
  simp only [packNat]
  have hdiv : (f.val * W + k) / W = f.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hk, zero_add]
  have hmod : (f.val * W + k) % W = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  simp [hdiv, hmod]

lemma evalRev_fieldSwapRev_at {W : ℕ} (L f1 f2 : ℕ) (h1 : (f1 + 1) * L ≤ W) (h2 : (f2 + 1) * L ≤ W)
    (hne : f1 ≠ f2) (q : Qubits W) (f k : ℕ) (hf : (f + 1) * L ≤ W) (hk : k < L) :
    evalRev (fieldSwapRev L f1 f2 h1 h2 hne) q ⟨f * L + k, by nlinarith⟩ =
      if f = f1 then q ⟨f2 * L + k, by nlinarith⟩
      else if f = f2 then q ⟨f1 * L + k, by nlinarith⟩
      else q ⟨f * L + k, by nlinarith⟩ := by
  rw [evalRev_fieldSwapRev]
  dsimp only
  by_cases hf1 : f = f1
  · subst hf1
    rw [if_pos rfl, dif_pos ⟨Nat.le_add_right _ _, by omega⟩]
    exact congrArg q (Fin.ext (by simp [Nat.add_sub_cancel_left]))
  · rw [if_neg hf1]
    have hnot1 : ¬ (f1 * L ≤ f * L + k ∧ f * L + k < f1 * L + L) := by
      intro ⟨hlo, hhi⟩
      rcases lt_or_gt_of_ne hf1 with hlt | hgt
      · have : f * L + k < f1 * L := by
          calc f * L + k < f * L + L := by omega
            _ = (f + 1) * L := by ring
            _ ≤ f1 * L := Nat.mul_le_mul_right L hlt
        omega
      · have : f1 * L + L ≤ f * L := by
          calc f1 * L + L = (f1 + 1) * L := by ring
            _ ≤ f * L := Nat.mul_le_mul_right L hgt
        omega
    rw [dif_neg hnot1]
    by_cases hf2 : f = f2
    · subst hf2
      rw [if_pos rfl, dif_pos ⟨Nat.le_add_right _ _, by omega⟩]
      exact congrArg q (Fin.ext (by simp [Nat.add_sub_cancel_left]))
    · rw [if_neg hf2]
      have hnot2 : ¬ (f2 * L ≤ f * L + k ∧ f * L + k < f2 * L + L) := by
        intro ⟨hlo, hhi⟩
        rcases lt_or_gt_of_ne hf2 with hlt | hgt
        · have : f * L + k < f2 * L := by
            calc f * L + k < f * L + L := by omega
              _ = (f + 1) * L := by ring
              _ ≤ f2 * L := Nat.mul_le_mul_right L hlt
          omega
        · have : f2 * L + L ≤ f * L := by
            calc f2 * L + L = (f2 + 1) * L := by ring
              _ ≤ f * L := Nat.mul_le_mul_right L hgt
          omega
      rw [dif_neg hnot2]

lemma evalRev_fieldCopyRev_at {W : ℕ} (L f1 f2 : ℕ) (h1 : (f1 + 1) * L ≤ W) (h2 : (f2 + 1) * L ≤ W)
    (hne : f1 ≠ f2) (q : Qubits W) (f k : ℕ) (hf : (f + 1) * L ≤ W) (hk : k < L) :
    evalRev (fieldCopyRev L f1 f2 h1 h2 hne) q ⟨f * L + k, by nlinarith⟩ =
      if f = f2 then xor (q ⟨f * L + k, by nlinarith⟩) (q ⟨f1 * L + k, by nlinarith⟩)
      else q ⟨f * L + k, by nlinarith⟩ := by
  rw [evalRev_fieldCopyRev]
  dsimp only
  by_cases hf2 : f = f2
  · subst hf2
    rw [if_pos rfl, dif_pos ⟨Nat.le_add_right _ _, by omega⟩]
    congr 2
    exact Fin.ext (by simp [Nat.add_sub_cancel_left])
  · rw [if_neg hf2]
    have hnot2 : ¬ (f2 * L ≤ f * L + k ∧ f * L + k < f2 * L + L) := by
      intro ⟨hlo, hhi⟩
      rcases lt_or_gt_of_ne hf2 with hlt | hgt
      · have : f * L + k < f2 * L := by
          calc f * L + k < f * L + L := by omega
            _ = (f + 1) * L := by ring
            _ ≤ f2 * L := Nat.mul_le_mul_right L hlt
        omega
      · have : f2 * L + L ≤ f * L := by
          calc f2 * L + L = (f2 + 1) * L := by ring
            _ ≤ f * L := Nat.mul_le_mul_right L hgt
        omega
    rw [dif_neg hnot2]


/-! ### Section 4: Exact reversible input routing (`inCodeA → gammaInCode`) -/

def W_in (D : FieldData) : ℕ := max (10 * D.labW) ((D.r + 2) * D.labW)

def wireIn (D : FieldData) (f k : ℕ) (hf : f < 10) (hk : k < D.labW) : Fin (W_in D) :=
  ⟨f * D.labW + k, by
    have hle : 10 * D.labW ≤ W_in D := le_max_left _ _
    nlinarith⟩

lemma wireIn_ne (D : FieldData) {f₁ f₂ k₁ k₂ : ℕ} {hf₁ : f₁ < 10} {hf₂ : f₂ < 10}
    {hk₁ : k₁ < D.labW} {hk₂ : k₂ < D.labW} (hne : f₁ ≠ f₂ ∨ k₁ ≠ k₂) :
    wireIn D f₁ k₁ hf₁ hk₁ ≠ wireIn D f₂ k₂ hf₂ hk₂ := by
  simp only [wireIn, ne_eq, Fin.mk.injEq]
  intro heq
  by_cases hf : f₁ = f₂
  · subst hf
    have hk : k₁ ≠ k₂ := hne.resolve_left (fun h => h rfl)
    omega
  · rcases lt_or_gt_of_ne hf with hlt | hgt
    · have : f₁ * D.labW + k₁ < f₂ * D.labW := by
        calc f₁ * D.labW + k₁ < f₁ * D.labW + D.labW := by omega
          _ = (f₁ + 1) * D.labW := by ring
          _ ≤ f₂ * D.labW := Nat.mul_le_mul_right D.labW hlt
      omega
    · have : f₂ * D.labW + k₂ < f₁ * D.labW := by
        calc f₂ * D.labW + k₂ < f₂ * D.labW + D.labW := by omega
          _ = (f₂ + 1) * D.labW := by ring
          _ ≤ f₁ * D.labW := Nat.mul_le_mul_right D.labW hgt
      omega

def ctrlFieldCopyRev {W : ℕ} (L ctrl f1 f2 : ℕ) (hc : ctrl < W)
    (h1 : (f1 + 1) * L ≤ W) (h2 : (f2 + 1) * L ≤ W)
    (hc1 : ∀ k < L, ctrl ≠ f1 * L + k) (hc2 : ∀ k < L, ctrl ≠ f2 * L + k)
    (hne : f1 ≠ f2) : List (RevGate W) :=
  (List.range L).attach.map fun ⟨k, hk⟩ =>
    have hkL : k < L := List.mem_range.mp hk
    RevGate.ccx ⟨ctrl, hc⟩ ⟨f1 * L + k, by nlinarith⟩ ⟨f2 * L + k, by nlinarith⟩
      (by intro heq; exact hc1 k hkL (congrArg Fin.val heq))
      (by intro heq; exact hc2 k hkL (congrArg Fin.val heq))
      (by
        intro heq
        have heq' := congrArg Fin.val heq; dsimp only at heq'
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : f1 * L + k < f2 * L := by
            calc f1 * L + k < f1 * L + L := by omega
              _ = (f1 + 1) * L := by ring
              _ ≤ f2 * L := Nat.mul_le_mul_right L hlt
          omega
        · have : f2 * L + k < f1 * L := by
            calc f2 * L + k < f2 * L + L := by omega
              _ = (f2 + 1) * L := by ring
              _ ≤ f1 * L := Nat.mul_le_mul_right L hgt
          omega)

lemma evalRev_ctrlFieldCopyRev_at {W : ℕ} (L ctrl f1 f2 : ℕ) (hc : ctrl < W)
    (h1 : (f1 + 1) * L ≤ W) (h2 : (f2 + 1) * L ≤ W)
    (hc1 : ∀ k < L, ctrl ≠ f1 * L + k) (hc2 : ∀ k < L, ctrl ≠ f2 * L + k)
    (hne : f1 ≠ f2) (q : Qubits W) (i : Fin W) :
    evalRev (ctrlFieldCopyRev L ctrl f1 f2 hc h1 h2 hc1 hc2 hne) q i =
      if h2i : f2 * L ≤ i.val ∧ i.val < f2 * L + L then
        xor (q i) (q ⟨ctrl, hc⟩ && q ⟨f1 * L + (i.val - f2 * L), field_shift_lt h2i.1 h2i.2 h1⟩)
      else q i := by
  let step : ℕ → List (RevGate W) := fun k =>
    if hk : k < L then
      [RevGate.ccx ⟨ctrl, hc⟩ ⟨f1 * L + k, by nlinarith⟩ ⟨f2 * L + k, by nlinarith⟩
        (by intro heq; exact hc1 k hk (congrArg Fin.val heq))
        (by intro heq; exact hc2 k hk (congrArg Fin.val heq))
        (by
          intro heq; have heq' := congrArg Fin.val heq; dsimp only at heq'
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : f1 * L + k < f2 * L := by
              calc f1 * L + k < f1 * L + L := by omega
                _ = (f1 + 1) * L := by ring
                _ ≤ f2 * L := Nat.mul_le_mul_right L hlt
            omega
          · have : f2 * L + k < f1 * L := by
              calc f2 * L + k < f2 * L + L := by omega
                _ = (f2 + 1) * L := by ring
                _ ≤ f1 * L := Nat.mul_le_mul_right L hgt
            omega)]
    else []
  have hflat_eq : ctrlFieldCopyRev L ctrl f1 f2 hc h1 h2 hc1 hc2 hne = (List.range L).flatMap step := by
    change (List.range L).attach.map _ = (List.range L).flatMap step
    have hr : ∀ l : List ℕ, (hl : ∀ k ∈ l, k < L) →
        (l.attach.map fun ⟨k, hk⟩ =>
          RevGate.ccx (n := W) ⟨ctrl, hc⟩ ⟨f1 * L + k, by have := hl k hk; nlinarith⟩
            ⟨f2 * L + k, by have := hl k hk; nlinarith⟩
            (by intro heq; exact hc1 k (hl k hk) (congrArg Fin.val heq))
            (by intro heq; exact hc2 k (hl k hk) (congrArg Fin.val heq))
            (by
              intro heq; have heq' := congrArg Fin.val heq; dsimp only at heq'
              have := hl k hk
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : f1 * L + k < f2 * L := by
                  calc f1 * L + k < f1 * L + L := by omega
                    _ = (f1 + 1) * L := by ring
                    _ ≤ f2 * L := Nat.mul_le_mul_right L hlt
                omega
              · have : f2 * L + k < f1 * L := by
                  calc f2 * L + k < f2 * L + L := by omega
                    _ = (f2 + 1) * L := by ring
                    _ ≤ f1 * L := Nat.mul_le_mul_right L hgt
                omega)) = l.flatMap step := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a t ih =>
        intro hl
        have ha : a < L := hl a List.mem_cons_self
        rw [List.attach_cons, List.map_cons, List.map_map, List.flatMap_cons]
        simp only [step, dif_pos ha, List.singleton_append]
        congr 1
        exact ih (fun k hk => hl k (List.mem_cons_of_mem a hk))
    exact hr (List.range L) (fun k hk => List.mem_range.mp hk)
  have hloop : ∀ (m : ℕ) (hm : m ≤ L),
      evalRev ((List.range m).flatMap step) q = fun j : Fin W =>
        if h2j : f2 * L ≤ j.val ∧ j.val < f2 * L + m then
          xor (q j) (q ⟨ctrl, hc⟩ && q ⟨f1 * L + (j.val - f2 * L), field_shift_lt_m h2j.1 h2j.2 hm h1⟩)
        else q j := by
    intro m
    induction m with
    | zero =>
      intro _
      ext j
      simp only [List.range_zero, List.flatMap_nil, evalRev_nil]
      rw [dif_neg (by omega)]
    | succ m ih =>
      intro hm
      have hm_lt : m < L := by omega
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalRev_append, ih (by omega)]
      simp only [step, dif_pos hm_lt, evalRev_cons, evalRev_nil, RevGate.eval]
      ext j
      by_cases hj : j = ⟨f2 * L + m, by nlinarith⟩
      · subst hj
        have hnot2 : ¬ (f2 * L ≤ f2 * L + m ∧ f2 * L + m < f2 * L + m) := by omega
        have hnot_c : ¬ (f2 * L ≤ ctrl ∧ ctrl < f2 * L + m) := fun ⟨hlo, hhi⟩ =>
          hc2 (ctrl - f2 * L) (by omega) (by omega)
        have hnot1 : ¬ (f2 * L ≤ f1 * L + m ∧ f1 * L + m < f2 * L + m) := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : f1 * L + m < f2 * L := by
              calc f1 * L + m < f1 * L + L := by omega
                _ = (f1 + 1) * L := by ring
                _ ≤ f2 * L := Nat.mul_le_mul_right L hlt
            omega
          · have : f2 * L + m < f1 * L := by
              calc f2 * L + m < f2 * L + L := by omega
                _ = (f2 + 1) * L := by ring
                _ ≤ f1 * L := Nat.mul_le_mul_right L hgt
            omega
        dsimp only
        rw [Function.update_self, dif_neg hnot2, dif_neg hnot_c, dif_neg hnot1,
          dif_pos ⟨Nat.le_add_right _ _, by omega⟩]
        congr 2; congr 1
        exact Fin.ext (by simp [Nat.add_sub_cancel_left])
      · rw [Function.update_of_ne hj]
        have hjv : j.val ≠ f2 * L + m := fun h => hj (Fin.ext h)
        by_cases h2m : f2 * L ≤ j.val ∧ j.val < f2 * L + m
        · have h2m' : f2 * L ≤ j.val ∧ j.val < f2 * L + (m + 1) := ⟨h2m.1, by omega⟩
          rw [dif_pos h2m, dif_pos h2m']
        · have h2m' : ¬ (f2 * L ≤ j.val ∧ j.val < f2 * L + (m + 1)) := by omega
          rw [dif_neg h2m, dif_neg h2m']
  exact congrFun (hflat_eq ▸ hloop L le_rfl) i

def RevGate.writes {n : ℕ} : RevGate n → Fin n
  | .x i => i
  | .cnot _ j _ => j
  | .ccx _ _ k _ _ _ => k

def RevGate.support {n : ℕ} : RevGate n → Finset (Fin n)
  | .x i => {i}
  | .cnot i j _ => {i, j}
  | .ccx i j k _ _ _ => {i, j, k}

lemma evalRev_eq_of_notin_writes {n : ℕ} (gs : List (RevGate n)) (q : Qubits n) (a : Fin n)
    (h : ∀ g ∈ gs, g.writes ≠ a) : evalRev gs q a = q a := by
  induction gs generalizing q with
  | nil => rfl
  | cons g gs ih =>
    rw [evalRev_cons, ih (RevGate.eval g q) (fun g' hg' => h g' (List.mem_cons_of_mem g hg'))]
    have hg : g.writes ≠ a := h g List.mem_cons_self
    cases g with
    | x i => simp [RevGate.writes] at hg; simp [RevGate.eval, Ne.symm hg]
    | cnot i j _ => simp [RevGate.writes] at hg; simp [RevGate.eval, Ne.symm hg]
    | ccx i j k _ _ _ => simp [RevGate.writes] at hg; simp [RevGate.eval, Ne.symm hg]

lemma evalRev_congr_support {n : ℕ} (gs : List (RevGate n)) (S : Finset (Fin n))
    (hsupp : ∀ g ∈ gs, ∀ x ∈ g.support, x ∈ S)
    (q₁ q₂ : Qubits n) (hag : ∀ x ∈ S, q₁ x = q₂ x) :
    ∀ x ∈ S, evalRev gs q₁ x = evalRev gs q₂ x := by
  induction gs generalizing q₁ q₂ with
  | nil => exact hag
  | cons g gs ih =>
    intro x hx
    rw [evalRev_cons, evalRev_cons]
    refine ih (fun g' hg' => hsupp g' (List.mem_cons_of_mem _ hg')) _ _ (fun y hy => ?_) x hx
    have hg := hsupp g List.mem_cons_self
    cases g with
    | x i =>
      have hi : i ∈ S := hg i (by simp [RevGate.support])
      by_cases hyi : y = i
      · rw [hyi]; simp [RevGate.eval, hag i hi]
      · simp [RevGate.eval, hyi, hag y hy]
    | cnot i j _ =>
      have hi : i ∈ S := hg i (by simp [RevGate.support])
      have hj : j ∈ S := hg j (by simp [RevGate.support])
      by_cases hyj : y = j
      · rw [hyj]; simp [RevGate.eval, hag i hi, hag j hj]
      · simp [RevGate.eval, hyj, hag y hy]
    | ccx i j k _ _ _ =>
      have hi : i ∈ S := hg i (by simp [RevGate.support])
      have hj : j ∈ S := hg j (by simp [RevGate.support])
      have hk : k ∈ S := hg k (by simp [RevGate.support])
      by_cases hyk : y = k
      · rw [hyk]; simp [RevGate.eval, hag i hi, hag j hj, hag k hk]
      · simp [RevGate.eval, hyk, hag y hy]

def subStepRev (D : FieldData) (h4 : 4 ≤ D.labW) (k : ℕ) (hk : k < D.labW) :
    List (RevGate (W_in D)) :=
  let L := D.labW
  let w := fun f j hf hj => wireIn D f j hf hj
  let targ := if h : k + 1 < L then w 2 (k + 1) (by omega) h else w 9 0 (by omega) (by omega)
  have htarg_ne1 : w 9 1 (by omega) (by omega) ≠ targ := by
    dsimp [targ]; split_ifs
    · exact wireIn_ne D (Or.inl (by decide))
    · exact wireIn_ne D (Or.inr (by omega))
  have htarg_ne4 : w 4 k (by omega) hk ≠ targ := by
    dsimp [targ]; split_ifs
    · exact wireIn_ne D (Or.inl (by decide))
    · exact wireIn_ne D (Or.inl (by decide))
  have htarg_ne2 : w 2 k (by omega) hk ≠ targ := by
    dsimp [targ]; split_ifs
    · exact wireIn_ne D (Or.inr (by omega))
    · exact wireIn_ne D (Or.inl (by decide))
  have htarg_ne92 : w 9 2 (by omega) (by omega) ≠ targ := by
    dsimp [targ]; split_ifs
    · exact wireIn_ne D (Or.inl (by decide))
    · exact wireIn_ne D (Or.inr (by omega))
  [ RevGate.cnot (w 1 k (by omega) hk) (w 0 k (by omega) hk) (wireIn_ne D (Or.inl (by decide))),
    RevGate.cnot (w 4 k (by omega) hk) (w 0 k (by omega) hk) (wireIn_ne D (Or.inl (by decide))),
    RevGate.cnot (w 2 k (by omega) hk) (w 0 k (by omega) hk) (wireIn_ne D (Or.inl (by decide))),
    RevGate.x (w 9 1 (by omega) (by omega)),
    RevGate.cnot (w 1 k (by omega) hk) (w 9 1 (by omega) (by omega)) (wireIn_ne D (Or.inl (by decide))),
    RevGate.cnot (w 9 1 (by omega) (by omega)) (w 9 2 (by omega) (by omega)) (wireIn_ne D (Or.inr (by decide))),
    RevGate.cnot (w 4 k (by omega) hk) (w 9 2 (by omega) (by omega)) (wireIn_ne D (Or.inl (by decide))),
    RevGate.ccx (w 9 1 (by omega) (by omega)) (w 4 k (by omega) hk) targ
      (wireIn_ne D (Or.inl (by decide))) htarg_ne1 htarg_ne4,
    RevGate.ccx (w 2 k (by omega) hk) (w 9 2 (by omega) (by omega)) targ
      (wireIn_ne D (Or.inl (by decide))) htarg_ne2 htarg_ne92,
    RevGate.cnot (w 4 k (by omega) hk) (w 9 2 (by omega) (by omega)) (wireIn_ne D (Or.inl (by decide))),
    RevGate.cnot (w 9 1 (by omega) (by omega)) (w 9 2 (by omega) (by omega)) (wireIn_ne D (Or.inr (by decide))),
    RevGate.cnot (w 1 k (by omega) hk) (w 9 1 (by omega) (by omega)) (wireIn_ne D (Or.inl (by decide))),
    RevGate.x (w 9 1 (by omega) (by omega)) ]

def subLoopRev (D : FieldData) (h4 : 4 ≤ D.labW) : (m : ℕ) → m ≤ D.labW → List (RevGate (W_in D))
  | 0, _ => []
  | m + 1, hm => subLoopRev D h4 m (by omega) ++ subStepRev D h4 m (by omega)

def loadNRev (D : FieldData) (h4 : 4 ≤ D.labW) : List (RevGate (W_in D)) :=
  (List.range D.labW).attach.flatMap fun ⟨k, hk⟩ =>
    have hkL : k < D.labW := List.mem_range.mp hk
    if (D.q - 1).testBit k then
      [RevGate.cnot (wireIn D 9 0 (by omega) (by omega)) (wireIn D 3 k (by omega) hkL)
        (wireIn_ne D (Or.inl (by decide)))]
    else []

def addStepRev (D : FieldData) (h4 : 4 ≤ D.labW) (k : ℕ) (hk : k < D.labW) :
    List (RevGate (W_in D)) :=
  let w := fun f j hf hj => wireIn D f j hf hj
  let base : List (RevGate (W_in D)) :=
    [ RevGate.ccx (w 6 0 (by omega) (by omega)) (w 0 k (by omega) hk) (w 7 k (by omega) hk)
        (wireIn_ne D (Or.inl (by decide))) (wireIn_ne D (Or.inl (by decide)))
        (wireIn_ne D (Or.inl (by decide))),
      RevGate.ccx (w 6 0 (by omega) (by omega)) (w 3 k (by omega) hk) (w 7 k (by omega) hk)
        (wireIn_ne D (Or.inl (by decide))) (wireIn_ne D (Or.inl (by decide)))
        (wireIn_ne D (Or.inl (by decide))),
      RevGate.ccx (w 6 0 (by omega) (by omega)) (w 8 k (by omega) hk) (w 7 k (by omega) hk)
        (wireIn_ne D (Or.inl (by decide))) (wireIn_ne D (Or.inl (by decide)))
        (wireIn_ne D (Or.inl (by decide))) ]
  if h : k + 1 < D.labW then
    base ++
    [ RevGate.cnot (w 0 k (by omega) hk) (w 9 1 (by omega) (by omega)) (wireIn_ne D (Or.inl (by decide))),
      RevGate.cnot (w 3 k (by omega) hk) (w 9 1 (by omega) (by omega)) (wireIn_ne D (Or.inl (by decide))),
      RevGate.ccx (w 0 k (by omega) hk) (w 3 k (by omega) hk) (w 8 (k + 1) (by omega) h)
        (wireIn_ne D (Or.inl (by decide))) (wireIn_ne D (Or.inl (by decide)))
        (wireIn_ne D (Or.inl (by decide))),
      RevGate.ccx (w 8 k (by omega) hk) (w 9 1 (by omega) (by omega)) (w 8 (k + 1) (by omega) h)
        (wireIn_ne D (Or.inl (by decide))) (wireIn_ne D (Or.inr (by omega)))
        (wireIn_ne D (Or.inl (by decide))),
      RevGate.cnot (w 3 k (by omega) hk) (w 9 1 (by omega) (by omega)) (wireIn_ne D (Or.inl (by decide))),
      RevGate.cnot (w 0 k (by omega) hk) (w 9 1 (by omega) (by omega)) (wireIn_ne D (Or.inl (by decide))) ]
  else base

def addLoopRev (D : FieldData) (h4 : 4 ≤ D.labW) : (m : ℕ) → m ≤ D.labW → List (RevGate (W_in D))
  | 0, _ => []
  | m + 1, hm => addLoopRev D h4 m (by omega) ++ addStepRev D h4 m (by omega)

def subModComputeRev (D : FieldData) (h4 : 4 ≤ D.labW) : List (RevGate (W_in D)) :=
  subLoopRev D h4 D.labW le_rfl ++ loadNRev D h4 ++ addLoopRev D h4 D.labW le_rfl

def hardInRev (D : FieldData) (h4 : 4 ≤ D.labW) : List (RevGate (W_in D)) :=
  let w := fun f j hf hj => wireIn D f j hf hj
  have hW : 10 * D.labW ≤ W_in D := le_max_left _ _
  [ RevGate.x (w 0 0 (by omega) (by omega)),
    RevGate.x (w 7 0 (by omega) (by omega)) ] ++
  fieldCopyRev D.labW 1 8 (by nlinarith) (by nlinarith) (by decide) ++
  [ RevGate.x (w 3 0 (by omega) (by omega)),
    RevGate.cnot (w 6 0 (by omega) (by omega)) (w 3 0 (by omega) (by omega))
      (wireIn_ne D (Or.inl (by decide))),
    RevGate.x (w 6 0 (by omega) (by omega)) ] ++
  ctrlFieldCopyRev D.labW (6 * D.labW) 1 4
    (by nlinarith) (by nlinarith) (by nlinarith)
    (fun k hk => by nlinarith)
    (fun k hk => by nlinarith)
    (by decide) ++
  [ RevGate.x (w 6 0 (by omega) (by omega)) ] ++
  subModComputeRev D h4 ++
  fieldCopyRev D.labW 7 5 (by nlinarith) (by nlinarith) (by decide) ++
  (subModComputeRev D h4).reverse ++
  fieldSwapRev D.labW 0 1 (by nlinarith) (by nlinarith) (by decide) ++
  swapRev (w 1 0 (by omega) (by omega)) (w 6 0 (by omega) (by omega))
    (wireIn_ne D (Or.inl (by decide))) ++
  fieldSwapRev D.labW 2 4 (by nlinarith) (by nlinarith) (by decide)

def hardInCirc (D : FieldData) : List (Instr (W_in D)) :=
  if h4 : 4 ≤ D.labW then compileRev (hardInRev D h4) else []

def borrowBit (x y : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => (!(x.testBit k) && y.testBit k) != (borrowBit x y k && (!(x.testBit k) != y.testBit k))

def carryBit (x y : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => (x.testBit k && y.testBit k) != (carryBit x y k && (x.testBit k != y.testBit k))

lemma mod_two_pow_succ (x m : ℕ) :
    x % 2 ^ (m + 1) = x % 2 ^ m + (if x.testBit m then 2 ^ m else 0) := by
  have h1 : x % (2 ^ m * 2) = x % 2 ^ m + 2 ^ m * (x / 2 ^ m % 2) := by
    have hd : x = 2 ^ m * (x / 2 ^ m) + x % 2 ^ m := (Nat.div_add_mod x (2 ^ m)).symm
    have h2 : x / 2 ^ m = 2 * (x / 2 ^ m / 2) + (x / 2 ^ m % 2) := (Nat.div_add_mod (x / 2 ^ m) 2).symm
    have heq : x = (2 ^ m * 2) * (x / 2 ^ m / 2) + (x % 2 ^ m + 2 ^ m * (x / 2 ^ m % 2)) := by
      calc x = 2 ^ m * (2 * (x / 2 ^ m / 2) + (x / 2 ^ m % 2)) + x % 2 ^ m := by rw [← h2]; exact hd
        _ = (2 ^ m * 2) * (x / 2 ^ m / 2) + (x % 2 ^ m + 2 ^ m * (x / 2 ^ m % 2)) := by ring
    have hlt : x % 2 ^ m + 2 ^ m * (x / 2 ^ m % 2) < 2 ^ m * 2 := by
      have hm1 : x % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
      rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ m) with h0 | h1' <;>
        [ (simp [h0]; omega); (simp [h1']; omega) ]
    conv_lhs => rw [heq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hbit : x.testBit m = decide (x / 2 ^ m % 2 = 1) := by
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ m) with h0 | h1'
    · simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, h0]
    · simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, h1']
  rw [Nat.pow_succ, h1, hbit]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ m) with h0 | h1'
  · simp [h0]
  · simp [h1']

lemma borrowBit_eq (x y k : ℕ) : borrowBit x y k = decide (x % 2 ^ k < y % 2 ^ k) := by
  induction k with
  | zero => simp [borrowBit, Nat.mod_one]
  | succ k ih =>
    simp only [borrowBit, ih, mod_two_pow_succ]
    cases hx : x.testBit k <;> cases hy : y.testBit k <;>
      by_cases hlt : x % 2 ^ k < y % 2 ^ k <;>
      have hxm : x % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity) <;>
      have hym : y % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity) <;>
      simp [hlt] <;> omega

lemma carryBit_eq (x y k : ℕ) : carryBit x y k = decide (2 ^ k ≤ x % 2 ^ k + y % 2 ^ k) := by
  induction k with
  | zero => simp [carryBit, Nat.mod_one]
  | succ k ih =>
    simp only [carryBit, ih, mod_two_pow_succ]
    cases hx : x.testBit k <;> cases hy : y.testBit k <;>
      by_cases hle : 2 ^ k ≤ x % 2 ^ k + y % 2 ^ k <;>
      have hxm : x % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity) <;>
      have hym : y % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity) <;>
      simp [hle, Nat.pow_succ] <;> omega

lemma sum_bits_lt (f : ℕ → Bool) (m : ℕ) :
    (∑ j ∈ Finset.range m, if f j then 2 ^ j else 0) < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.pow_succ']
    cases f m <;> simp <;> omega

lemma testBit_sum_bits (f : ℕ → Bool) (m k : ℕ) (hk : k < m) :
    (∑ j ∈ Finset.range m, if f j then 2 ^ j else 0).testBit k = f k := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    set S := ∑ j ∈ Finset.range m, if f j then 2 ^ j else 0
    have hS : S < 2 ^ m := sum_bits_lt f m
    have hbit : ∀ n : ℕ, n.testBit k = decide (n / 2 ^ k % 2 = 1) := by
      intro n
      rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h | h <;>
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, h]
    by_cases hkm : k = m
    · subst hkm
      rw [hbit]
      cases hfm : f k
      · simp [Nat.div_eq_of_lt hS]
      · have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
        simp only [↓reduceIte, Nat.add_div_right _ hpos, Nat.div_self hpos,
          Nat.div_eq_of_lt hS, zero_add]
        rfl
    · have hk_lt : k < m := by omega
      have ih' := ih hk_lt
      cases hfm : f m
      · simpa using ih'
      · rw [hbit] at ih' ⊢
        have hpow : 2 ^ m = 2 ^ k * (2 * 2 ^ (m - k - 1)) := by
          have hm_eq : m = k + (1 + (m - k - 1)) := by omega
          conv_lhs => rw [hm_eq, Nat.pow_add, Nat.pow_add, pow_one]
        simp only [↓reduceIte, hpow]
        rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.add_mul_mod_self_left]
        exact ih'

lemma sum_subDiffBit (x y m : ℕ) :
    (∑ j ∈ Finset.range m, if (x.testBit j ^^ y.testBit j ^^ borrowBit x y j) then 2 ^ j else 0) =
      (2 ^ m + x % 2 ^ m - y % 2 ^ m) % 2 ^ m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, borrowBit_eq, mod_two_pow_succ x m, mod_two_pow_succ y m]
    have hxm : x % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
    have hym : y % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := Nat.pow_succ'
    rw [hp]
    cases hx : x.testBit m <;> cases hy : y.testBit m <;>
      by_cases hlt : x % 2 ^ m < y % 2 ^ m <;>
      simp only [hlt, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.xor_true,
        Bool.not_false, Bool.not_true, decide_true, decide_false, add_zero]
    · rw [Nat.mod_eq_of_lt (a := 2 ^ m + x % 2 ^ m - y % 2 ^ m) (by omega),
          Nat.mod_eq_of_lt (a := 2 * 2 ^ m + x % 2 ^ m - y % 2 ^ m) (by omega)]; omega
    · have heqL : 2 ^ m + x % 2 ^ m - y % 2 ^ m = 2 ^ m + (x % 2 ^ m - y % 2 ^ m) := by omega
      have heqR : 2 * 2 ^ m + x % 2 ^ m - y % 2 ^ m = 2 * 2 ^ m + (x % 2 ^ m - y % 2 ^ m) := by omega
      rw [heqL, heqR, Nat.add_mod_left, Nat.add_mod_left,
        Nat.mod_eq_of_lt (a := x % 2 ^ m - y % 2 ^ m) (by omega),
        Nat.mod_eq_of_lt (a := x % 2 ^ m - y % 2 ^ m) (by omega)]
    · have heqR : 2 * 2 ^ m + x % 2 ^ m - (y % 2 ^ m + 2 ^ m) = 2 ^ m + x % 2 ^ m - y % 2 ^ m := by omega
      rw [heqR, Nat.mod_eq_of_lt (a := 2 ^ m + x % 2 ^ m - y % 2 ^ m) (by omega),
        Nat.mod_eq_of_lt (a := 2 ^ m + x % 2 ^ m - y % 2 ^ m) (by omega)]
    · have heqL : 2 ^ m + x % 2 ^ m - y % 2 ^ m = 2 ^ m + (x % 2 ^ m - y % 2 ^ m) := by omega
      have heqR : 2 * 2 ^ m + x % 2 ^ m - (y % 2 ^ m + 2 ^ m) = 2 ^ m + (x % 2 ^ m - y % 2 ^ m) := by omega
      rw [heqL, heqR, Nat.add_mod_left,
        Nat.mod_eq_of_lt (a := x % 2 ^ m - y % 2 ^ m) (by omega),
        Nat.mod_eq_of_lt (a := 2 ^ m + (x % 2 ^ m - y % 2 ^ m)) (by omega)]; omega
    · have heqR : 2 * 2 ^ m + (x % 2 ^ m + 2 ^ m) - y % 2 ^ m = 2 * 2 ^ m + (2 ^ m + x % 2 ^ m - y % 2 ^ m) := by omega
      rw [heqR, Nat.add_mod_left,
        Nat.mod_eq_of_lt (a := 2 ^ m + x % 2 ^ m - y % 2 ^ m) (by omega),
        Nat.mod_eq_of_lt (a := 2 ^ m + x % 2 ^ m - y % 2 ^ m) (by omega)]
    · have heqL : 2 ^ m + x % 2 ^ m - y % 2 ^ m = 2 ^ m + (x % 2 ^ m - y % 2 ^ m) := by omega
      have heqR : 2 * 2 ^ m + (x % 2 ^ m + 2 ^ m) - y % 2 ^ m = 2 * 2 ^ m + (2 ^ m + (x % 2 ^ m - y % 2 ^ m)) := by omega
      rw [heqL, heqR, Nat.add_mod_left, Nat.add_mod_left,
        Nat.mod_eq_of_lt (a := x % 2 ^ m - y % 2 ^ m) (by omega),
        Nat.mod_eq_of_lt (a := 2 ^ m + (x % 2 ^ m - y % 2 ^ m)) (by omega)]; omega
    · have heqR : 2 * 2 ^ m + (x % 2 ^ m + 2 ^ m) - (y % 2 ^ m + 2 ^ m) = 2 * 2 ^ m + x % 2 ^ m - y % 2 ^ m := by omega
      rw [heqR,
        Nat.mod_eq_of_lt (a := 2 ^ m + x % 2 ^ m - y % 2 ^ m) (by omega),
        Nat.mod_eq_of_lt (a := 2 * 2 ^ m + x % 2 ^ m - y % 2 ^ m) (by omega)]; omega
    · have heqL : 2 ^ m + x % 2 ^ m - y % 2 ^ m = 2 ^ m + (x % 2 ^ m - y % 2 ^ m) := by omega
      have heqR : 2 * 2 ^ m + (x % 2 ^ m + 2 ^ m) - (y % 2 ^ m + 2 ^ m) = 2 * 2 ^ m + (x % 2 ^ m - y % 2 ^ m) := by omega
      rw [heqL, heqR, Nat.add_mod_left, Nat.add_mod_left,
        Nat.mod_eq_of_lt (a := x % 2 ^ m - y % 2 ^ m) (by omega),
        Nat.mod_eq_of_lt (a := x % 2 ^ m - y % 2 ^ m) (by omega)]

lemma sum_addSumBit (x y m : ℕ) :
    (∑ j ∈ Finset.range m, if (x.testBit j ^^ y.testBit j ^^ carryBit x y j) then 2 ^ j else 0) =
      (x % 2 ^ m + y % 2 ^ m) % 2 ^ m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, carryBit_eq, mod_two_pow_succ x m, mod_two_pow_succ y m]
    have hxm : x % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
    have hym : y % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := Nat.pow_succ'
    rw [hp]
    cases hx : x.testBit m <;> cases hy : y.testBit m <;>
      by_cases hle : 2 ^ m ≤ x % 2 ^ m + y % 2 ^ m <;>
      simp only [hle, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.xor_true,
        Bool.not_false, Bool.not_true, decide_true, decide_false, add_zero]
    · have heqL : x % 2 ^ m + y % 2 ^ m = 2 ^ m + (x % 2 ^ m + y % 2 ^ m - 2 ^ m) := by omega
      rw [heqL, Nat.add_mod_left,
        Nat.mod_eq_of_lt (a := x % 2 ^ m + y % 2 ^ m - 2 ^ m) (by omega),
        Nat.mod_eq_of_lt (a := 2 ^ m + (x % 2 ^ m + y % 2 ^ m - 2 ^ m)) (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (a := x % 2 ^ m + y % 2 ^ m) (by omega),
          Nat.mod_eq_of_lt (a := x % 2 ^ m + y % 2 ^ m) (by omega)]
    · have heqL : x % 2 ^ m + y % 2 ^ m = 2 ^ m + (x % 2 ^ m + y % 2 ^ m - 2 ^ m) := by omega
      have heqR : x % 2 ^ m + (y % 2 ^ m + 2 ^ m) = 2 * 2 ^ m + (x % 2 ^ m + y % 2 ^ m - 2 ^ m) := by omega
      rw [heqL, heqR, Nat.add_mod_left, Nat.add_mod_left,
        Nat.mod_eq_of_lt (a := x % 2 ^ m + y % 2 ^ m - 2 ^ m) (by omega),
        Nat.mod_eq_of_lt (a := x % 2 ^ m + y % 2 ^ m - 2 ^ m) (by omega)]
    · rw [Nat.mod_eq_of_lt (a := x % 2 ^ m + y % 2 ^ m) (by omega),
          Nat.mod_eq_of_lt (a := x % 2 ^ m + (y % 2 ^ m + 2 ^ m)) (by omega)]; omega
    · have heqL : x % 2 ^ m + y % 2 ^ m = 2 ^ m + (x % 2 ^ m + y % 2 ^ m - 2 ^ m) := by omega
      have heqR : x % 2 ^ m + 2 ^ m + y % 2 ^ m = 2 * 2 ^ m + (x % 2 ^ m + y % 2 ^ m - 2 ^ m) := by omega
      rw [heqL, heqR, Nat.add_mod_left, Nat.add_mod_left,
        Nat.mod_eq_of_lt (a := x % 2 ^ m + y % 2 ^ m - 2 ^ m) (by omega),
        Nat.mod_eq_of_lt (a := x % 2 ^ m + y % 2 ^ m - 2 ^ m) (by omega)]
    · rw [Nat.mod_eq_of_lt (a := x % 2 ^ m + y % 2 ^ m) (by omega),
          Nat.mod_eq_of_lt (a := x % 2 ^ m + 2 ^ m + y % 2 ^ m) (by omega)]; omega
    · have heqL : x % 2 ^ m + y % 2 ^ m = 2 ^ m + (x % 2 ^ m + y % 2 ^ m - 2 ^ m) := by omega
      have heqR : x % 2 ^ m + 2 ^ m + (y % 2 ^ m + 2 ^ m) = 2 * 2 ^ m + (x % 2 ^ m + y % 2 ^ m) := by omega
      rw [heqL, heqR, Nat.add_mod_left, Nat.add_mod_left,
        Nat.mod_eq_of_lt (a := x % 2 ^ m + y % 2 ^ m - 2 ^ m) (by omega),
        Nat.mod_eq_of_lt (a := x % 2 ^ m + y % 2 ^ m) (by omega)]; omega
    · have heqR : x % 2 ^ m + 2 ^ m + (y % 2 ^ m + 2 ^ m) = 2 * 2 ^ m + (x % 2 ^ m + y % 2 ^ m) := by omega
      rw [heqR, Nat.add_mod_left,
        Nat.mod_eq_of_lt (a := x % 2 ^ m + y % 2 ^ m) (by omega),
        Nat.mod_eq_of_lt (a := x % 2 ^ m + y % 2 ^ m) (by omega)]

lemma testBit_subDiffBit {L x y k : ℕ} (hx : x < 2 ^ L) (hy : y < 2 ^ L) (hk : k < L) :
    ((2 ^ L + x - y) % 2 ^ L).testBit k = (x.testBit k ^^ y.testBit k ^^ borrowBit x y k) := by
  have h1 := testBit_sum_bits (fun j => x.testBit j ^^ y.testBit j ^^ borrowBit x y j) L k hk
  rw [sum_subDiffBit, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
  exact h1

lemma testBit_addSumBit {L x y k : ℕ} (hx : x < 2 ^ L) (hy : y < 2 ^ L) (hk : k < L) :
    ((x + y) % 2 ^ L).testBit k = (x.testBit k ^^ y.testBit k ^^ carryBit x y k) := by
  have h1 := testBit_sum_bits (fun j => x.testBit j ^^ y.testBit j ^^ carryBit x y j) L k hk
  rw [sum_addSumBit, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
  exact h1

lemma evalRev_subStepRev (D : FieldData) (h4 : 4 ≤ D.labW) (k : ℕ) (hk : k < D.labW)
    (q : Qubits (W_in D)) (γ a : ℕ)
    (hf1 : q (wireIn D 1 k (by omega) hk) = γ.testBit k)
    (hf4 : q (wireIn D 4 k (by omega) hk) = a.testBit k)
    (hf0 : q (wireIn D 0 k (by omega) hk) = false)
    (hf2k : q (wireIn D 2 k (by omega) hk) = borrowBit γ a k)
    (htarg0 : q (if h : k + 1 < D.labW then wireIn D 2 (k + 1) (by omega) h else wireIn D 9 0 (by omega) (by omega)) = false)
    (hf91 : q (wireIn D 9 1 (by omega) (by omega)) = false)
    (hf92 : q (wireIn D 9 2 (by omega) (by omega)) = false) :
    let targ := if h : k + 1 < D.labW then wireIn D 2 (k + 1) (by omega) h else wireIn D 9 0 (by omega) (by omega)
    let q' := evalRev (subStepRev D h4 k hk) q
    q' (wireIn D 0 k (by omega) hk) = (γ.testBit k ^^ a.testBit k ^^ borrowBit γ a k) ∧
    q' targ = borrowBit γ a (k + 1) ∧
    q' (wireIn D 9 1 (by omega) (by omega)) = false ∧
    q' (wireIn D 9 2 (by omega) (by omega)) = false ∧
    (∀ i : Fin (W_in D), i ≠ wireIn D 0 k (by omega) hk → i ≠ targ →
      i ≠ wireIn D 9 1 (by omega) (by omega) → i ≠ wireIn D 9 2 (by omega) (by omega) → q' i = q i) := by
  dsimp only
  set w0 := wireIn D 0 k (by omega) hk
  set w1 := wireIn D 1 k (by omega) hk
  set w2 := wireIn D 2 k (by omega) hk
  set w4 := wireIn D 4 k (by omega) hk
  set w91 := wireIn D 9 1 (by omega) (by omega)
  set w92 := wireIn D 9 2 (by omega) (by omega)
  set targ := if h : k + 1 < D.labW then wireIn D 2 (k + 1) (by omega) h else wireIn D 9 0 (by omega) (by omega)
  have hw0_1 : w0 ≠ w1 := wireIn_ne D (Or.inl (by decide))
  have hw0_4 : w0 ≠ w4 := wireIn_ne D (Or.inl (by decide))
  have hw0_2 : w0 ≠ w2 := wireIn_ne D (Or.inl (by decide))
  have hw0_91 : w0 ≠ w91 := wireIn_ne D (Or.inl (by decide))
  have hw0_92 : w0 ≠ w92 := wireIn_ne D (Or.inl (by decide))
  have hw0_t : w0 ≠ targ := by
    dsimp [targ]; split_ifs <;> exact wireIn_ne D (Or.inl (by decide))
  have hw1_91 : w1 ≠ w91 := wireIn_ne D (Or.inl (by decide))
  have hw1_92 : w1 ≠ w92 := wireIn_ne D (Or.inl (by decide))
  have hw1_t : w1 ≠ targ := by
    dsimp [targ]; split_ifs <;> exact wireIn_ne D (Or.inl (by decide))
  have hw4_91 : w4 ≠ w91 := wireIn_ne D (Or.inl (by decide))
  have hw4_92 : w4 ≠ w92 := wireIn_ne D (Or.inl (by decide))
  have hw4_t : w4 ≠ targ := by
    dsimp [targ]; split_ifs <;> exact wireIn_ne D (Or.inl (by decide))
  have hw2_91 : w2 ≠ w91 := wireIn_ne D (Or.inl (by decide))
  have hw2_92 : w2 ≠ w92 := wireIn_ne D (Or.inl (by decide))
  have hw2_t : w2 ≠ targ := by
    dsimp [targ]; split_ifs
    · exact wireIn_ne D (Or.inr (by omega))
    · exact wireIn_ne D (Or.inl (by decide))
  have hw91_92 : w91 ≠ w92 := wireIn_ne D (Or.inr (by decide))
  have hw91_t : w91 ≠ targ := by
    dsimp [targ]; split_ifs
    · exact wireIn_ne D (Or.inl (by decide))
    · exact wireIn_ne D (Or.inr (by decide))
  have hw92_t : w92 ≠ targ := by
    dsimp [targ]; split_ifs
    · exact wireIn_ne D (Or.inl (by decide))
    · exact wireIn_ne D (Or.inr (by decide))
  let gA : List (RevGate (W_in D)) :=
    [ RevGate.cnot w1 w0 hw0_1.symm, RevGate.cnot w4 w0 hw0_4.symm, RevGate.cnot w2 w0 hw0_2.symm ]
  let gB : List (RevGate (W_in D)) :=
    [ RevGate.x w91, RevGate.cnot w1 w91 hw1_91, RevGate.cnot w91 w92 hw91_92, RevGate.cnot w4 w92 hw4_92 ]
  let gC : List (RevGate (W_in D)) :=
    [ RevGate.ccx w91 w4 targ hw4_91.symm hw91_t hw4_t, RevGate.ccx w2 w92 targ hw2_92 hw2_t hw92_t ]
  let gD : List (RevGate (W_in D)) :=
    [ RevGate.cnot w4 w92 hw4_92, RevGate.cnot w91 w92 hw91_92, RevGate.cnot w1 w91 hw1_91, RevGate.x w91 ]
  have hsub_eq : subStepRev D h4 k hk = gA ++ gB ++ gC ++ gD := by
    simp only [subStepRev, gA, gB, gC, gD, List.cons_append, List.nil_append]
    rfl
  rw [hsub_eq, evalRev_append, evalRev_append, evalRev_append]
  set qA := evalRev gA q
  set qB := evalRev gB qA
  set qC := evalRev gC qB
  set qD := evalRev gD qC
  have hqA_other : ∀ i, i ≠ w0 → qA i = q i := by
    intro i hi; exact evalRev_eq_of_notin_writes gA q i (by
      intro g hg; simp only [gA, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> exact hi.symm)
  have hqA_w0 : qA w0 = (γ.testBit k ^^ a.testBit k ^^ borrowBit γ a k) := by
    dsimp [qA, gA]; simp only [evalRev_cons, evalRev_nil, RevGate.eval, Function.update_apply, if_pos rfl,
      ite_true, ite_false, if_neg hw0_1.symm, if_neg hw0_4.symm, if_neg hw0_2.symm, hf0, hf1, hf4, hf2k]
    cases γ.testBit k <;> cases a.testBit k <;> cases borrowBit γ a k <;> rfl
  have hqB_other : ∀ i, i ≠ w91 → i ≠ w92 → qB i = qA i := by
    intro i h1 h2; exact evalRev_eq_of_notin_writes gB qA i (by
      intro g hg; simp only [gB, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact h1.symm
      · exact h1.symm
      · exact h2.symm
      · exact h2.symm)
  have hqB_w91 : qB w91 = !(γ.testBit k) := by
    dsimp [qB, gB]; simp only [evalRev_cons, evalRev_nil, RevGate.eval, Function.update_apply, if_pos rfl,
      ite_true, ite_false, if_neg hw91_92.symm, if_neg hw91_92, if_neg hw1_91, if_neg hw1_91.symm,
      if_neg hw1_92, if_neg hw4_92, hqA_other w91 hw0_91.symm, hf91, hqA_other w1 hw0_1.symm, hf1]
    cases γ.testBit k <;> rfl
  have hqB_w92 : qB w92 = (!(γ.testBit k) ^^ a.testBit k) := by
    dsimp [qB, gB]; simp only [evalRev_cons, evalRev_nil, RevGate.eval, Function.update_apply, if_pos rfl,
      ite_true, ite_false, if_neg hw91_92, if_neg hw91_92.symm, if_neg hw4_92.symm, if_neg hw4_92,
      if_neg hw1_91, if_neg hw1_91.symm, if_neg hw4_91, if_neg hw1_92,
      hqA_other w92 hw0_92.symm, hf92, hqA_other w91 hw0_91.symm, hf91,
      hqA_other w1 hw0_1.symm, hf1, hqA_other w4 hw0_4.symm, hf4]
    cases γ.testBit k <;> cases a.testBit k <;> rfl
  have hqC_other : ∀ i, i ≠ targ → qC i = qB i := by
    intro i hi; exact evalRev_eq_of_notin_writes gC qB i (by
      intro g hg; simp only [gC, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> exact hi.symm)
  have hqC_targ : qC targ = borrowBit γ a (k + 1) := by
    dsimp [qC, gC]; simp only [evalRev_cons, evalRev_nil, RevGate.eval, Function.update_apply, if_pos rfl,
      ite_true, ite_false, if_neg hw91_t, if_neg hw4_t, if_neg hw2_t, if_neg hw92_t,
      if_neg hw91_t.symm, if_neg hw4_t.symm, if_neg hw2_t.symm, if_neg hw92_t.symm,
      hqB_other targ hw91_t.symm hw92_t.symm, hqA_other targ hw0_t.symm, htarg0,
      hqB_w91, hqB_w92, hqB_other w4 hw4_91 hw4_92, hqA_other w4 hw0_4.symm, hf4,
      hqB_other w2 hw2_91 hw2_92, hqA_other w2 hw0_2.symm, hf2k, borrowBit]
    cases γ.testBit k <;> cases a.testBit k <;> cases borrowBit γ a k <;> rfl
  have hqD_other : ∀ i, i ≠ w91 → i ≠ w92 → qD i = qC i := by
    intro i h1 h2; exact evalRev_eq_of_notin_writes gD qC i (by
      intro g hg; simp only [gD, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact h2.symm
      · exact h2.symm
      · exact h1.symm
      · exact h1.symm)
  have hqD_w91 : qD w91 = false := by
    dsimp [qD, gD]; simp only [evalRev_cons, evalRev_nil, RevGate.eval, Function.update_apply, if_pos rfl,
      ite_true, ite_false, if_neg hw91_92.symm, if_neg hw91_92, if_neg hw1_91.symm, if_neg hw1_91,
      if_neg hw1_92, if_neg hw4_92, if_neg hw4_91,
      hqC_other w91 hw91_t, hqB_w91, hqC_other w1 hw1_t, hqB_other w1 hw1_91 hw1_92, hqA_other w1 hw0_1.symm, hf1]
    cases γ.testBit k <;> rfl
  have hqD_w92 : qD w92 = false := by
    dsimp [qD, gD]; simp only [evalRev_cons, evalRev_nil, RevGate.eval, Function.update_apply, if_pos rfl,
      ite_true, ite_false, if_neg hw91_92, if_neg hw91_92.symm, if_neg hw4_92.symm, if_neg hw4_92,
      if_neg hw4_91, hqC_other w92 hw92_t, hqB_w92,
      hqC_other w4 hw4_t, hqB_other w4 hw4_91 hw4_92, hqA_other w4 hw0_4.symm, hf4,
      hqC_other w91 hw91_t, hqB_w91]
    cases γ.testBit k <;> cases a.testBit k <;> rfl
  refine ⟨?_, ?_, hqD_w91, hqD_w92, ?_⟩
  · rw [hqD_other w0 hw0_91 hw0_92, hqC_other w0 hw0_t, hqB_other w0 hw0_91 hw0_92, hqA_w0]
  · rw [hqD_other targ hw91_t.symm hw92_t.symm, hqC_targ]
  · intro i hi0 hit hi91 hi92
    rw [hqD_other i hi91 hi92, hqC_other i hit, hqB_other i hi91 hi92, hqA_other i hi0]

lemma evalRev_subLoopRev (D : FieldData) (h4 : 4 ≤ D.labW) (m : ℕ) (hm : m ≤ D.labW)
    (q : Qubits (W_in D)) (γ a : ℕ)
    (hf1 : ∀ k (hk : k < D.labW), q (wireIn D 1 k (by omega) hk) = γ.testBit k)
    (hf4 : ∀ k (hk : k < D.labW), q (wireIn D 4 k (by omega) hk) = a.testBit k)
    (hf0 : ∀ k (hk : k < D.labW), q (wireIn D 0 k (by omega) hk) = false)
    (hf2 : ∀ k (hk : k < D.labW), q (wireIn D 2 k (by omega) hk) = false)
    (hf90 : q (wireIn D 9 0 (by omega) (by omega)) = false)
    (hf91 : q (wireIn D 9 1 (by omega) (by omega)) = false)
    (hf92 : q (wireIn D 9 2 (by omega) (by omega)) = false) :
    let q' := evalRev (subLoopRev D h4 m hm) q
    (∀ k (hk : k < D.labW), q' (wireIn D 0 k (by omega) hk) =
      if k < m then (γ.testBit k ^^ a.testBit k ^^ borrowBit γ a k) else false) ∧
    (∀ k (hk : k < D.labW), q' (wireIn D 2 k (by omega) hk) =
      if k ≤ m then borrowBit γ a k else false) ∧
    q' (wireIn D 9 0 (by omega) (by omega)) = (if m = D.labW then borrowBit γ a D.labW else false) ∧
    q' (wireIn D 9 1 (by omega) (by omega)) = false ∧
    q' (wireIn D 9 2 (by omega) (by omega)) = false ∧
    (∀ i : Fin (W_in D), (∀ k (hk : k < D.labW), i ≠ wireIn D 0 k (by omega) hk) →
      (∀ k (hk : k < D.labW), i ≠ wireIn D 2 k (by omega) hk) →
      i ≠ wireIn D 9 0 (by omega) (by omega) →
      i ≠ wireIn D 9 1 (by omega) (by omega) →
      i ≠ wireIn D 9 2 (by omega) (by omega) → q' i = q i) := by
  induction m with
  | zero =>
    simp [subLoopRev, evalRev_nil, hf0, hf2, hf90, hf91, hf92]
    exact ⟨fun k _ hk0 => by subst hk0; rfl, fun h0 => absurd h0 (by omega)⟩
  | succ m ih =>
    have ih' := ih (by omega) hf1 hf4 hf0 hf2 hf90 hf91 hf92
    dsimp only at ih'
    rcases ih' with ⟨ih0, ih2, ih90, ih91, ih92, ih_other⟩
    set q1 := evalRev (subLoopRev D h4 m (by omega)) q
    have hm_lt : m < D.labW := by omega
    have h1m : q1 (wireIn D 1 m (by omega) hm_lt) = γ.testBit m := by
      rw [ih_other _ (fun _ _ => wireIn_ne D (Or.inl (by decide)))
        (fun _ _ => wireIn_ne D (Or.inl (by decide)))
        (wireIn_ne D (Or.inl (by decide)))
        (wireIn_ne D (Or.inl (by decide)))
        (wireIn_ne D (Or.inl (by decide)))]
      exact hf1 m hm_lt
    have h4m : q1 (wireIn D 4 m (by omega) hm_lt) = a.testBit m := by
      rw [ih_other _ (fun _ _ => wireIn_ne D (Or.inl (by decide)))
        (fun _ _ => wireIn_ne D (Or.inl (by decide)))
        (wireIn_ne D (Or.inl (by decide)))
        (wireIn_ne D (Or.inl (by decide)))
        (wireIn_ne D (Or.inl (by decide)))]
      exact hf4 m hm_lt
    have h0m : q1 (wireIn D 0 m (by omega) hm_lt) = false := by
      rw [ih0 m hm_lt, if_neg (by omega)]
    have h2m : q1 (wireIn D 2 m (by omega) hm_lt) = borrowBit γ a m := by
      rw [ih2 m hm_lt, if_pos le_rfl]
    have htarg0 : q1 (if h : m + 1 < D.labW then wireIn D 2 (m + 1) (by omega) h
        else wireIn D 9 0 (by omega) (by omega)) = false := by
      split_ifs with h
      · rw [ih2 (m + 1) h, if_neg (by omega)]
      · rw [ih90, if_neg (by omega)]
    have hstep := evalRev_subStepRev D h4 m hm_lt q1 γ a h1m h4m h0m h2m htarg0 ih91 ih92
    rcases hstep with ⟨hs0, hstarg, hs91, hs92, hs_other⟩
    have hstep_eq : evalRev (subLoopRev D h4 (m + 1) hm) q = evalRev (subStepRev D h4 m hm_lt) q1 := by
      simp [subLoopRev, evalRev_append, q1]
    rw [hstep_eq]
    refine ⟨?_, ?_, ?_, hs91, hs92, ?_⟩
    · intro k hk
      by_cases hkm : k = m
      · subst hkm; rw [if_pos (by omega)]; exact hs0
      · have hne0 : wireIn D 0 k (by omega) hk ≠ wireIn D 0 m (by omega) hm_lt :=
          wireIn_ne D (Or.inr hkm)
        have hnet : wireIn D 0 k (by omega) hk ≠
            (if h : m + 1 < D.labW then wireIn D 2 (m + 1) (by omega) h else wireIn D 9 0 (by omega) (by omega)) := by
          split_ifs <;> exact wireIn_ne D (Or.inl (by decide))
        rw [hs_other _ hne0 hnet (wireIn_ne D (Or.inl (by decide)))
          (wireIn_ne D (Or.inl (by decide))), ih0 k hk]
        by_cases hlt : k < m
        · rw [if_pos hlt, if_pos (show k < m + 1 by omega)]
        · rw [if_neg hlt, if_neg (show ¬ (k < m + 1) by omega)]
    · intro k hk
      by_cases hk_succ : k = m + 1
      · subst hk_succ
        rw [if_pos le_rfl]
        simpa [hm_lt, hk] using hstarg
      · have hne0 : wireIn D 2 k (by omega) hk ≠ wireIn D 0 m (by omega) hm_lt :=
          wireIn_ne D (Or.inl (by decide))
        have hnet : wireIn D 2 k (by omega) hk ≠
            (if h : m + 1 < D.labW then wireIn D 2 (m + 1) (by omega) h else wireIn D 9 0 (by omega) (by omega)) := by
          split_ifs
          · exact wireIn_ne D (Or.inr hk_succ)
          · exact wireIn_ne D (Or.inl (by decide))
        rw [hs_other _ hne0 hnet (wireIn_ne D (Or.inl (by decide)))
          (wireIn_ne D (Or.inl (by decide))), ih2 k hk]
        by_cases hle : k ≤ m
        · rw [if_pos hle, if_pos (by omega)]
        · rw [if_neg hle, if_neg (by omega)]
    · by_cases hm1 : m + 1 = D.labW
      · rw [if_pos hm1]
        have hnot : ¬ (m + 1 < D.labW) := by omega
        simpa [hnot, hm1] using hstarg
      · rw [if_neg hm1]
        have hlt : m + 1 < D.labW := by omega
        rw [hs_other _ (wireIn_ne D (Or.inl (by decide)))
          (by rw [dif_pos hlt]; exact wireIn_ne D (Or.inl (by decide)))
          (wireIn_ne D (Or.inr (by decide)))
          (wireIn_ne D (Or.inr (by decide))), ih90, if_neg (by omega)]
    · intro i hi0 hi2 hi90 hi91 hi92
      have hnet : i ≠ (if h : m + 1 < D.labW then wireIn D 2 (m + 1) (by omega) h
          else wireIn D 9 0 (by omega) (by omega)) := by
        split_ifs with h
        · exact hi2 (m + 1) h
        · exact hi90
      rw [hs_other i (hi0 m hm_lt) hnet hi91 hi92]
      exact ih_other i hi0 hi2 hi90 hi91 hi92

lemma evalRev_loadNRev (D : FieldData) (h4 : 4 ≤ D.labW) (q : Qubits (W_in D))
    (hf3 : ∀ k (hk : k < D.labW), q (wireIn D 3 k (by omega) hk) = false) :
    let q' := evalRev (loadNRev D h4) q
    (∀ k (hk : k < D.labW), q' (wireIn D 3 k (by omega) hk) =
      if q (wireIn D 9 0 (by omega) (by omega)) then (D.q - 1).testBit k else false) ∧
    (∀ i : Fin (W_in D), (∀ k (hk : k < D.labW), i ≠ wireIn D 3 k (by omega) hk) → q' i = q i) := by
  have hgen : ∀ (l : List ℕ) (hl : ∀ k ∈ l, k < D.labW) (hl_nd : l.Nodup) (q0 : Qubits (W_in D)),
      (∀ k ∈ l, ∀ (hk : k < D.labW), q0 (wireIn D 3 k (by omega) hk) = false) →
      let q' := evalRev (l.attach.flatMap fun ⟨k, hk⟩ =>
        if (D.q - 1).testBit k then
          [RevGate.cnot (wireIn D 9 0 (by omega) (by omega)) (wireIn D 3 k (by omega) (hl k hk))
            (wireIn_ne D (Or.inl (by decide)))]
        else []) q0
      (∀ k ∈ l, ∀ (hk : k < D.labW), q' (wireIn D 3 k (by omega) hk) =
        if q0 (wireIn D 9 0 (by omega) (by omega)) then (D.q - 1).testBit k else false) ∧
      (∀ i : Fin (W_in D), (∀ k ∈ l, ∀ (hk : k < D.labW), i ≠ wireIn D 3 k (by omega) hk) → q' i = q0 i) := by
    intro l
    induction l with
    | nil =>
      intro _ _ q0 _
      simp [evalRev]
    | cons k tl ih =>
      intro hl hl_nd q0 hq0
      have hkL : k < D.labW := hl k List.mem_cons_self
      have htl : ∀ k' ∈ tl, k' < D.labW := fun k' hk' => hl k' (List.mem_cons_of_mem k hk')
      have hk_notin : k ∉ tl := (List.nodup_cons.mp hl_nd).1
      have htl_nd : tl.Nodup := (List.nodup_cons.mp hl_nd).2
      have hflat : ((k :: tl).attach.flatMap fun ⟨k', hk'⟩ =>
          if (D.q - 1).testBit k' then
            [RevGate.cnot (wireIn D 9 0 (by omega) (by omega)) (wireIn D 3 k' (by omega) (hl k' hk'))
              (wireIn_ne D (Or.inl (by decide)))]
          else []) =
          (if (D.q - 1).testBit k then
            [RevGate.cnot (wireIn D 9 0 (by omega) (by omega)) (wireIn D 3 k (by omega) hkL)
              (wireIn_ne D (Or.inl (by decide)))]
          else []) ++
            (tl.attach.flatMap fun ⟨k', hk'⟩ =>
              if (D.q - 1).testBit k' then
                [RevGate.cnot (wireIn D 9 0 (by omega) (by omega)) (wireIn D 3 k' (by omega) (htl k' hk'))
                  (wireIn_ne D (Or.inl (by decide)))]
              else []) := by
        simp [List.attach_cons, List.flatMap_cons, List.flatMap_map]
      dsimp only
      rw [hflat, evalRev_append]
      set q1 := evalRev (if (D.q - 1).testBit k then
          [RevGate.cnot (wireIn D 9 0 (by omega) (by omega)) (wireIn D 3 k (by omega) hkL)
            (wireIn_ne D (Or.inl (by decide)))]
        else []) q0
      have hq1_other : ∀ i : Fin (W_in D), i ≠ wireIn D 3 k (by omega) hkL → q1 i = q0 i := by
        intro i hi
        dsimp [q1]
        split_ifs
        · simp [evalRev, RevGate.eval, hi]
        · rfl
      have hq1_tl : ∀ k' ∈ tl, ∀ (hk' : k' < D.labW), q1 (wireIn D 3 k' (by omega) hk') = false := by
        intro k' hk'mem hk'
        have hne : wireIn D 3 k' (by omega) hk' ≠ wireIn D 3 k (by omega) hkL :=
          wireIn_ne D (Or.inr (fun h => hk_notin (h ▸ hk'mem)))
        rw [hq1_other _ hne]
        exact hq0 k' (List.mem_cons_of_mem k hk'mem) hk'
      have hq1_90 : q1 (wireIn D 9 0 (by omega) (by omega)) = q0 (wireIn D 9 0 (by omega) (by omega)) :=
        hq1_other _ (wireIn_ne D (Or.inl (by decide)))
      have hq1_k : q1 (wireIn D 3 k (by omega) hkL) =
          if q0 (wireIn D 9 0 (by omega) (by omega)) then (D.q - 1).testBit k else false := by
        dsimp [q1]
        have hk0 := hq0 k List.mem_cons_self hkL
        split_ifs with hb h90
        · simp [evalRev_cons, evalRev_nil, RevGate.eval, hk0, h90, hb]
        · simp [evalRev_cons, evalRev_nil, RevGate.eval, hk0, h90, hb]
        · simp [evalRev_nil, hk0, hb]
        · simp [evalRev_nil, hk0, hb]
      have ih' := ih htl htl_nd q1 hq1_tl
      rcases ih' with ⟨ih_tl, ih_other⟩
      refine ⟨?_, ?_⟩
      · intro k' hk'mem hk'
        rcases List.mem_cons.mp hk'mem with rfl | hk'tl
        · rw [ih_other (wireIn D 3 k' (by omega) hk') (fun k'' hk''mem hk'' =>
            wireIn_ne D (Or.inr (fun h => hk_notin (h.symm ▸ hk''mem))))]
          exact hq1_k
        · rw [← hq1_90]
          exact ih_tl k' hk'tl hk'
      · intro i hi
        rw [ih_other i (fun k' hk'mem hk' => hi k' (List.mem_cons_of_mem k hk'mem) hk')]
        exact hq1_other i (hi k List.mem_cons_self hkL)
  have hres := hgen (List.range D.labW) (fun k hk => List.mem_range.mp hk) List.nodup_range q
    (fun k _ hk => hf3 k hk)
  refine ⟨fun k hk => hres.1 k (List.mem_range.mpr hk) hk,
    fun i hi => hres.2 i (fun k _ hk => hi k hk)⟩

lemma evalRev_addStepRev (D : FieldData) (h4 : 4 ≤ D.labW) (k : ℕ) (hk : k < D.labW)
    (q : Qubits (W_in D)) (d N : ℕ) (ω : Bool)
    (hf60 : q (wireIn D 6 0 (by omega) (by omega)) = ω)
    (hf0 : q (wireIn D 0 k (by omega) hk) = d.testBit k)
    (hf3 : q (wireIn D 3 k (by omega) hk) = N.testBit k)
    (hf7 : q (wireIn D 7 k (by omega) hk) = false)
    (hf8k : q (wireIn D 8 k (by omega) hk) = carryBit d N k)
    (hf8next : ∀ (h : k + 1 < D.labW), q (wireIn D 8 (k + 1) (by omega) h) = false)
    (hf91 : q (wireIn D 9 1 (by omega) (by omega)) = false) :
    let q' := evalRev (addStepRev D h4 k hk) q
    q' (wireIn D 7 k (by omega) hk) = (if ω then (d.testBit k ^^ N.testBit k ^^ carryBit d N k) else false) ∧
    (∀ (h : k + 1 < D.labW), q' (wireIn D 8 (k + 1) (by omega) h) = carryBit d N (k + 1)) ∧
    q' (wireIn D 9 1 (by omega) (by omega)) = false ∧
    (∀ i : Fin (W_in D), i ≠ wireIn D 7 k (by omega) hk →
      (∀ (h : k + 1 < D.labW), i ≠ wireIn D 8 (k + 1) (by omega) h) →
      i ≠ wireIn D 9 1 (by omega) (by omega) → q' i = q i) := by
  dsimp only
  set w0 := wireIn D 0 k (by omega) hk
  set w3 := wireIn D 3 k (by omega) hk
  set w60 := wireIn D 6 0 (by omega) (by omega)
  set w7 := wireIn D 7 k (by omega) hk
  set w8 := wireIn D 8 k (by omega) hk
  set w91 := wireIn D 9 1 (by omega) (by omega)
  have hw0_7 : w0 ≠ w7 := wireIn_ne D (Or.inl (by decide))
  have hw3_7 : w3 ≠ w7 := wireIn_ne D (Or.inl (by decide))
  have hw60_7 : w60 ≠ w7 := wireIn_ne D (Or.inl (by decide))
  have hw8_7 : w8 ≠ w7 := wireIn_ne D (Or.inl (by decide))
  have hw0_91 : w0 ≠ w91 := wireIn_ne D (Or.inl (by decide))
  have hw3_91 : w3 ≠ w91 := wireIn_ne D (Or.inl (by decide))
  have hw60_91 : w60 ≠ w91 := wireIn_ne D (Or.inl (by decide))
  have hw7_91 : w7 ≠ w91 := wireIn_ne D (Or.inl (by decide))
  have hw8_91 : w8 ≠ w91 := wireIn_ne D (Or.inl (by decide))
  have hw60_0 : w60 ≠ w0 := wireIn_ne D (Or.inl (by decide))
  have hw60_3 : w60 ≠ w3 := wireIn_ne D (Or.inl (by decide))
  have hw60_8 : w60 ≠ w8 := wireIn_ne D (Or.inl (by decide))
  have hw0_3 : w0 ≠ w3 := wireIn_ne D (Or.inl (by decide))
  have hw0_8 : w0 ≠ w8 := wireIn_ne D (Or.inl (by decide))
  have hw3_8 : w3 ≠ w8 := wireIn_ne D (Or.inl (by decide))
  let baseG : List (RevGate (W_in D)) :=
    [ RevGate.ccx w60 w0 w7 hw60_0 hw60_7 hw0_7,
      RevGate.ccx w60 w3 w7 hw60_3 hw60_7 hw3_7,
      RevGate.ccx w60 w8 w7 hw60_8 hw60_7 hw8_7 ]
  set q1 := evalRev baseG q
  have hq1_other : ∀ i, i ≠ w7 → q1 i = q i := by
    intro i hi; exact evalRev_eq_of_notin_writes baseG q i (by
      intro g hg; simp only [baseG, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> exact hi.symm)
  have hq1_w7 : q1 w7 = (if ω then (d.testBit k ^^ N.testBit k ^^ carryBit d N k) else false) := by
    dsimp [q1, baseG]; simp only [evalRev_cons, evalRev_nil, RevGate.eval, Function.update_apply, if_pos rfl,
      ite_true, ite_false, if_neg hw60_7, if_neg hw0_7, if_neg hw3_7, if_neg hw8_7, hf7, hf60, hf0, hf3, hf8k]
    cases ω <;> cases d.testBit k <;> cases N.testBit k <;> cases carryBit d N k <;> rfl
  by_cases h : k + 1 < D.labW
  · set w8n := wireIn D 8 (k + 1) (by omega) h
    have hw8n0 : q w8n = false := hf8next h
    have hw0_8n : w0 ≠ w8n := wireIn_ne D (Or.inl (by decide))
    have hw3_8n : w3 ≠ w8n := wireIn_ne D (Or.inl (by decide))
    have hw60_8n : w60 ≠ w8n := wireIn_ne D (Or.inl (by decide))
    have hw7_8n : w7 ≠ w8n := wireIn_ne D (Or.inl (by decide))
    have hw8_8n : w8 ≠ w8n := wireIn_ne D (Or.inr (by omega))
    have hw91_8n : w91 ≠ w8n := wireIn_ne D (Or.inl (by decide))
    let g2 : List (RevGate (W_in D)) := [ RevGate.cnot w0 w91 hw0_91, RevGate.cnot w3 w91 hw3_91 ]
    let g3 : List (RevGate (W_in D)) := [ RevGate.ccx w0 w3 w8n hw0_3 hw0_8n hw3_8n,
      RevGate.ccx w8 w91 w8n hw8_91 hw8_8n hw91_8n ]
    let g4 : List (RevGate (W_in D)) := [ RevGate.cnot w3 w91 hw3_91, RevGate.cnot w0 w91 hw0_91 ]
    have hadd_eq : addStepRev D h4 k hk = baseG ++ g2 ++ g3 ++ g4 := by
      simp only [addStepRev, dif_pos h, baseG, g2, g3, g4, List.append_assoc]
      rfl
    rw [hadd_eq, evalRev_append, evalRev_append, evalRev_append]
    change evalRev g4 (evalRev g3 (evalRev g2 q1)) w7 = _ ∧ _
    set q2 := evalRev g2 q1
    set q3 := evalRev g3 q2
    set q4 := evalRev g4 q3
    have hq2_other : ∀ i, i ≠ w91 → q2 i = q1 i := by
      intro i hi; exact evalRev_eq_of_notin_writes g2 q1 i (by
        intro g hg; simp only [g2, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> exact hi.symm)
    have hq2_w91 : q2 w91 = (d.testBit k ^^ N.testBit k) := by
      dsimp [q2, g2]; simp only [evalRev_cons, evalRev_nil, RevGate.eval, Function.update_apply, if_pos rfl,
        ite_true, ite_false, if_neg hw0_91, if_neg hw3_91, hq1_other w91 hw7_91.symm, hf91,
        hq1_other w0 hw0_7, hf0, hq1_other w3 hw3_7, hf3]
      cases d.testBit k <;> cases N.testBit k <;> rfl
    have hq3_other : ∀ i, i ≠ w8n → q3 i = q2 i := by
      intro i hi; exact evalRev_eq_of_notin_writes g3 q2 i (by
        intro g hg; simp only [g3, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> exact hi.symm)
    have hq3_w8n : q3 w8n = carryBit d N (k + 1) := by
      dsimp [q3, g3]; simp only [evalRev_cons, evalRev_nil, RevGate.eval, Function.update_apply, if_pos rfl,
        ite_true, ite_false, if_neg hw0_8n, if_neg hw3_8n, if_neg hw8_8n, if_neg hw91_8n,
        hq2_other w8n hw91_8n.symm, hq1_other w8n hw7_8n.symm, hw8n0,
        hq2_other w0 hw0_91, hq1_other w0 hw0_7, hf0,
        hq2_other w3 hw3_91, hq1_other w3 hw3_7, hf3,
        hq2_other w8 hw8_91, hq1_other w8 hw8_7, hf8k, hq2_w91, carryBit]
      cases d.testBit k <;> cases N.testBit k <;> cases carryBit d N k <;> rfl
    have hq4_other : ∀ i, i ≠ w91 → q4 i = q3 i := by
      intro i hi; exact evalRev_eq_of_notin_writes g4 q3 i (by
        intro g hg; simp only [g4, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> exact hi.symm)
    have hq4_w91 : q4 w91 = false := by
      dsimp [q4, g4]; simp only [evalRev_cons, evalRev_nil, RevGate.eval, Function.update_apply, if_pos rfl,
        ite_true, ite_false, if_neg hw3_91, if_neg hw0_91, hq3_other w91 hw91_8n, hq2_w91,
        hq3_other w3 hw3_8n, hq2_other w3 hw3_91, hq1_other w3 hw3_7, hf3,
        hq3_other w0 hw0_8n, hq2_other w0 hw0_91, hq1_other w0 hw0_7, hf0]
      cases d.testBit k <;> cases N.testBit k <;> rfl
    refine ⟨?_, ?_, hq4_w91, ?_⟩
    · rw [hq4_other w7 hw7_91, hq3_other w7 hw7_8n, hq2_other w7 hw7_91, hq1_w7]
    · intro h'
      have hw_eq : wireIn D 8 (k + 1) (by omega) h' = w8n := rfl
      rw [hw_eq, hq4_other w8n hw91_8n.symm, hq3_w8n]
    · intro i hi7 hi8 hi91
      have hi8n : i ≠ w8n := hi8 h
      rw [hq4_other i hi91, hq3_other i hi8n, hq2_other i hi91, hq1_other i hi7]
  · have hadd_eq : addStepRev D h4 k hk = baseG := by
      simp only [addStepRev, dif_neg h, baseG]
      rfl
    rw [hadd_eq]
    change q1 w7 = _ ∧ (∀ h', q1 _ = _) ∧ q1 w91 = false ∧ (∀ i, _ → _ → _ → q1 i = q i)
    refine ⟨hq1_w7, fun h' => absurd h' h, ?_, ?_⟩
    · rw [hq1_other w91 hw7_91.symm, hf91]
    · intro i hi7 _ hi91; exact hq1_other i hi7

lemma evalRev_addLoopRev (D : FieldData) (h4 : 4 ≤ D.labW) (m : ℕ) (hm : m ≤ D.labW)
    (q : Qubits (W_in D)) (d N : ℕ) (ω : Bool)
    (hf60 : q (wireIn D 6 0 (by omega) (by omega)) = ω)
    (hf0 : ∀ k (hk : k < D.labW), q (wireIn D 0 k (by omega) hk) = d.testBit k)
    (hf3 : ∀ k (hk : k < D.labW), q (wireIn D 3 k (by omega) hk) = N.testBit k)
    (hf7 : ∀ k (hk : k < D.labW), q (wireIn D 7 k (by omega) hk) = false)
    (hf8 : ∀ k (hk : k < D.labW), q (wireIn D 8 k (by omega) hk) = false)
    (hf91 : q (wireIn D 9 1 (by omega) (by omega)) = false) :
    let q' := evalRev (addLoopRev D h4 m hm) q
    (∀ k (hk : k < D.labW), q' (wireIn D 7 k (by omega) hk) =
      if k < m then (if ω then (d.testBit k ^^ N.testBit k ^^ carryBit d N k) else false) else false) ∧
    (∀ k (hk : k < D.labW), q' (wireIn D 8 k (by omega) hk) =
      if k ≤ m then carryBit d N k else false) ∧
    q' (wireIn D 9 1 (by omega) (by omega)) = false ∧
    (∀ i : Fin (W_in D), (∀ k (hk : k < D.labW), i ≠ wireIn D 7 k (by omega) hk) →
      (∀ k (hk : k < D.labW), i ≠ wireIn D 8 k (by omega) hk) →
      i ≠ wireIn D 9 1 (by omega) (by omega) → q' i = q i) := by
  induction m with
  | zero =>
    simp [addLoopRev, evalRev_nil, hf7, hf8, hf91]
    intro k hk; cases k <;> simp [carryBit]
  | succ m ih =>
    have ih' := ih (by omega) hf60 hf0 hf3 hf7 hf8 hf91
    dsimp only at ih'
    rcases ih' with ⟨ih7, ih8, ih91, ih_other⟩
    set q1 := evalRev (addLoopRev D h4 m (by omega)) q
    have hm_lt : m < D.labW := by omega
    have h60m : q1 (wireIn D 6 0 (by omega) (by omega)) = ω := by
      rw [ih_other _ (fun _ _ => wireIn_ne D (Or.inl (by decide)))
        (fun _ _ => wireIn_ne D (Or.inl (by decide)))
        (wireIn_ne D (Or.inl (by decide)))]
      exact hf60
    have h0m : q1 (wireIn D 0 m (by omega) hm_lt) = d.testBit m := by
      rw [ih_other _ (fun _ _ => wireIn_ne D (Or.inl (by decide)))
        (fun _ _ => wireIn_ne D (Or.inl (by decide)))
        (wireIn_ne D (Or.inl (by decide)))]
      exact hf0 m hm_lt
    have h3m : q1 (wireIn D 3 m (by omega) hm_lt) = N.testBit m := by
      rw [ih_other _ (fun _ _ => wireIn_ne D (Or.inl (by decide)))
        (fun _ _ => wireIn_ne D (Or.inl (by decide)))
        (wireIn_ne D (Or.inl (by decide)))]
      exact hf3 m hm_lt
    have h7m : q1 (wireIn D 7 m (by omega) hm_lt) = false := by
      rw [ih7 m hm_lt, if_neg (by omega)]
    have h8m : q1 (wireIn D 8 m (by omega) hm_lt) = carryBit d N m := by
      rw [ih8 m hm_lt, if_pos le_rfl]
    have h8next : ∀ (h : m + 1 < D.labW), q1 (wireIn D 8 (m + 1) (by omega) h) = false := by
      intro h; rw [ih8 (m + 1) h, if_neg (by omega)]
    have hstep := evalRev_addStepRev D h4 m hm_lt q1 d N ω h60m h0m h3m h7m h8m h8next ih91
    rcases hstep with ⟨hs7, hs8, hs91, hs_other⟩
    have hstep_eq : evalRev (addLoopRev D h4 (m + 1) hm) q = evalRev (addStepRev D h4 m hm_lt) q1 := by
      simp [addLoopRev, evalRev_append, q1]
    rw [hstep_eq]
    refine ⟨?_, ?_, hs91, ?_⟩
    · intro k hk
      by_cases hkm : k = m
      · subst hkm; rw [if_pos (by omega)]; exact hs7
      · rw [hs_other _ (wireIn_ne D (Or.inr hkm))
          (fun _ => wireIn_ne D (Or.inl (by decide)))
          (wireIn_ne D (Or.inl (by decide))), ih7 k hk]
        by_cases hlt : k < m
        · rw [if_pos hlt, if_pos (show k < m + 1 by omega)]
        · rw [if_neg hlt, if_neg (show ¬ (k < m + 1) by omega)]
    · intro k hk
      by_cases hk_succ : k = m + 1
      · subst hk_succ; rw [if_pos le_rfl]; exact hs8 hk
      · rw [hs_other _ (wireIn_ne D (Or.inl (by decide)))
          (fun _ => wireIn_ne D (Or.inr hk_succ))
          (wireIn_ne D (Or.inl (by decide))), ih8 k hk]
        by_cases hle : k ≤ m
        · rw [if_pos hle, if_pos (by omega)]
        · rw [if_neg hle, if_neg (by omega)]
    · intro i hi7 hi8 hi91
      rw [hs_other i (hi7 m hm_lt) (fun h => hi8 (m + 1) h) hi91]
      exact ih_other i hi7 hi8 hi91

lemma subModComputeRev_support (D : FieldData) (h4 : 4 ≤ D.labW) :
    ∀ g ∈ subModComputeRev D h4, ∀ x ∈ g.support,
      ¬ (5 * D.labW ≤ x.val ∧ x.val < 6 * D.labW) := by
  have hwire : ∀ (f k : ℕ) (hf : f < 10) (hk : k < D.labW), f ≠ 5 →
      ¬ (5 * D.labW ≤ (wireIn D f k hf hk).val ∧ (wireIn D f k hf hk).val < 6 * D.labW) := by
    intro f k hf hk hne ⟨hlo, hhi⟩
    dsimp [wireIn] at hlo hhi
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : f * D.labW + k < 5 * D.labW := by
        calc f * D.labW + k < f * D.labW + D.labW := by omega
          _ = (f + 1) * D.labW := by ring
          _ ≤ 5 * D.labW := Nat.mul_le_mul_right D.labW hlt
      omega
    · have : 6 * D.labW ≤ f * D.labW := Nat.mul_le_mul_right D.labW hgt
      omega
  have hsubStep : ∀ k hk g, g ∈ subStepRev D h4 k hk → ∀ x ∈ g.support,
      ¬ (5 * D.labW ≤ x.val ∧ x.val < 6 * D.labW) := by
    intro k hk g hg x hx
    simp only [subStepRev, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [RevGate.support, Finset.mem_insert, Finset.mem_singleton] at hx
    all_goals
      try (rcases hx with rfl | rfl | rfl <;> first | apply hwire _ _ _ _ (by decide) | (split_ifs <;> apply hwire _ _ _ _ (by decide)))
      try (rcases hx with rfl | rfl <;> first | apply hwire _ _ _ _ (by decide) | (split_ifs <;> apply hwire _ _ _ _ (by decide)))
      try (subst hx; first | apply hwire _ _ _ _ (by decide) | (split_ifs <;> apply hwire _ _ _ _ (by decide)))
  have hsubLoop : ∀ m hm g, g ∈ subLoopRev D h4 m hm → ∀ x ∈ g.support,
      ¬ (5 * D.labW ≤ x.val ∧ x.val < 6 * D.labW) := by
    intro m
    induction m with
    | zero => intro _ g hg; simp [subLoopRev] at hg
    | succ m ih =>
      intro hm g hg x hx
      simp only [subLoopRev, List.mem_append] at hg
      rcases hg with hg | hg
      · exact ih (by omega) g hg x hx
      · exact hsubStep m (by omega) g hg x hx
  have hload : ∀ g, g ∈ loadNRev D h4 → ∀ x ∈ g.support,
      ¬ (5 * D.labW ≤ x.val ∧ x.val < 6 * D.labW) := by
    intro g hg x hx
    simp only [loadNRev, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hg
    rcases hg with ⟨k, hk, hg⟩
    split_ifs at hg with hb
    · simp only [List.mem_singleton] at hg; subst hg
      simp only [RevGate.support, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> apply hwire _ _ _ _ (by decide)
    · simp at hg
  have haddStep : ∀ k hk g, g ∈ addStepRev D h4 k hk → ∀ x ∈ g.support,
      ¬ (5 * D.labW ≤ x.val ∧ x.val < 6 * D.labW) := by
    intro k hk g hg x hx
    dsimp only [addStepRev] at hg
    split_ifs at hg
    all_goals
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        simp only [RevGate.support, Finset.mem_insert, Finset.mem_singleton] at hx
    all_goals
      try (rcases hx with rfl | rfl | rfl <;> apply hwire _ _ _ _ (by decide))
      try (rcases hx with rfl | rfl <;> apply hwire _ _ _ _ (by decide))
  have haddLoop : ∀ m hm g, g ∈ addLoopRev D h4 m hm → ∀ x ∈ g.support,
      ¬ (5 * D.labW ≤ x.val ∧ x.val < 6 * D.labW) := by
    intro m
    induction m with
    | zero => intro _ g hg; simp [addLoopRev] at hg
    | succ m ih =>
      intro hm g hg x hx
      simp only [addLoopRev, List.mem_append] at hg
      rcases hg with hg | hg
      · exact ih (by omega) g hg x hx
      · exact haddStep m (by omega) g hg x hx
  intro g hg x hx
  simp only [subModComputeRev, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact hsubLoop D.labW le_rfl g hg x hx
  · exact hload g hg x hx
  · exact haddLoop D.labW le_rfl g hg x hx

private def hardInS1 (D : FieldData) (h4 : 4 ≤ D.labW) : List (RevGate (W_in D)) :=
  have h10le : 10 * D.labW ≤ W_in D := le_max_left _ _
  [ RevGate.x (wireIn D 0 0 (by omega) (by omega)),
    RevGate.x (wireIn D 7 0 (by omega) (by omega)) ] ++
  fieldCopyRev D.labW 1 8 (by nlinarith) (by nlinarith) (by decide) ++
  [ RevGate.x (wireIn D 3 0 (by omega) (by omega)),
    RevGate.cnot (wireIn D 6 0 (by omega) (by omega)) (wireIn D 3 0 (by omega) (by omega))
      (wireIn_ne D (Or.inl (by decide))),
    RevGate.x (wireIn D 6 0 (by omega) (by omega)) ] ++
  ctrlFieldCopyRev D.labW (6 * D.labW) 1 4
    (by nlinarith) (by nlinarith) (by nlinarith)
    (fun k hk => by nlinarith)
    (fun k hk => by nlinarith)
    (by decide) ++
  [ RevGate.x (wireIn D 6 0 (by omega) (by omega)) ]

private def hardInAVal {D : FieldData} (κ : D.BIrr) : ℕ :=
  match κ with | .inl ab => ab.1.val | .inr _ => 0

private def hardInBVal {D : FieldData} (κ : D.BIrr) : ℕ :=
  match κ with | .inl ab => ab.2.val | .inr _ => 0

private lemma act_hardInCirc_s1 (D : FieldData) (hq : 2 < D.q) (x : InRegHard D)
    (γ : D.Lab) (κ : D.BIrr) (ω : Bool) (hv : ValidIn D (.inr γ) κ ω (.inr γ))
    (hx_eq : x.1 = ⟨(.inr γ, κ, ω, .inr γ), hv⟩) (hf_eq : ω = false → κ = .inr γ) :
    let h4 := four_le_labW D hq
    let q1 := evalRev (hardInS1 D h4) (padTo (W_in D) (inCodeA D x.1))
    (∀ (f : ℕ) (hf : f < 10) (k : ℕ) (hk : k < D.labW),
      q1 (wireIn D f k hf hk) = match f with
        | 1 => γ.val.testBit k
        | 4 => if ω then (hardInAVal κ).testBit k else false
        | 5 => if ω then (hardInBVal κ).testBit k else false
        | 6 => if ω then (k == 0) else false
        | _ => false) ∧
    (∀ i : Fin (W_in D), 10 * D.labW ≤ i.val → q1 i = false) := by
  haveI : NeZero (D.q - 1) := ⟨by omega⟩
  have h4 := four_le_labW D hq
  have hL : 0 < D.labW := by omega
  have h10le : 10 * D.labW ≤ W_in D := le_max_left _ _
  set q0 : Qubits (W_in D) := padTo (W_in D) (inCodeA D x.1)
  have hq0_at : ∀ (f : ℕ) (hf : f < 10) (k : ℕ) (hk : k < D.labW),
      q0 (wireIn D f k hf hk) = Nat.testBit (![
        (birrFields D (.inr γ)) 0, (birrFields D (.inr γ)) 1, (birrFields D (.inr γ)) 2,
        (birrFields D κ) 0, (birrFields D κ) 1, (birrFields D κ) 2,
        if ω then 1 else 0,
        (birrFields D (.inr γ)) 0, (birrFields D (.inr γ)) 1, (birrFields D (.inr γ)) 2] ⟨f, hf⟩) k := by
    intro f hf k hk
    have hlt10 : f * D.labW + k < 10 * D.labW := by
      calc f * D.labW + k < f * D.labW + D.labW := Nat.add_lt_add_left hk _
        _ = (f + 1) * D.labW := by ring
        _ ≤ 10 * D.labW := Nat.mul_le_mul_right D.labW hf
    simp only [q0, wireIn, padTo, dif_pos hlt10, inCodeA, hx_eq]
    exact packNat_field hL _ ⟨f, hf⟩ k hk
  have hq0_ge : ∀ i : Fin (W_in D), 10 * D.labW ≤ i.val → q0 i = false := by
    intro i hi; simp [q0, padTo, show ¬ (i.val < 10 * D.labW) by omega]
  have hbit1 : ∀ j : ℕ, (1 : ℕ).testBit j = decide (j = 0) := by
    intro j; cases j with | zero => decide | succ j =>
      rw [Nat.testBit_lt_two_pow]; simp; calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · intro f hf k hk
    dsimp only [hardInS1]
    simp only [evalRev_append, evalRev_cons, evalRev_nil, RevGate.eval]
    have hf_cases : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 ∨ f = 5 ∨ f = 6 ∨ f = 7 ∨ f = 8 ∨ f = 9 := by omega
    rcases hf_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
        evalRev_ctrlFieldCopyRev_at (L := D.labW), dif_neg (by dsimp [wireIn]; omega),
        Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
        Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
        Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide)))]
      dsimp only [wireIn]
      rw [evalRev_fieldCopyRev_at (L := D.labW) (f1 := 1) (f2 := 8) _ _ _ _ (f := 0) (k := k) (hf := by nlinarith) (hk := hk),
        if_neg (by decide),
        Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      by_cases hk0 : k = 0
      · rw [Function.update_apply, if_pos (Fin.ext (by simp [hk0]))]
        simpa [wireIn, birrFields, hk0] using hq0_at 0 (by decide) 0 hL
      · rw [Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        simpa [wireIn, birrFields, hbit1 k, hk0] using hq0_at 0 (by decide) k hk
    · rw [Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
        evalRev_ctrlFieldCopyRev_at (L := D.labW), dif_neg (by dsimp [wireIn]; omega),
        Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
        Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
        Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide)))]
      dsimp only [wireIn]
      rw [evalRev_fieldCopyRev_at (L := D.labW) (f1 := 1) (f2 := 8) _ _ _ _ (f := 1) (k := k) (hf := by nlinarith) (hk := hk),
        if_neg (by decide),
        Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
        Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      simpa [wireIn, birrFields] using hq0_at 1 (by decide) k hk
    · rw [Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
        evalRev_ctrlFieldCopyRev_at (L := D.labW), dif_neg (by dsimp [wireIn]; omega),
        Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
        Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
        Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide)))]
      dsimp only [wireIn]
      rw [evalRev_fieldCopyRev_at (L := D.labW) (f1 := 1) (f2 := 8) _ _ _ _ (f := 2) (k := k) (hf := by nlinarith) (hk := hk),
        if_neg (by decide),
        Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
        Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      simpa [wireIn, birrFields] using hq0_at 2 (by decide) k hk
    · rw [Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
        evalRev_ctrlFieldCopyRev_at (L := D.labW), dif_neg (by dsimp [wireIn]; omega),
        Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide)))]
      by_cases hk0 : k = 0
      · rw [Function.update_apply, if_pos (Fin.ext (by simp [wireIn, hk0]))]
        dsimp only [wireIn]
        simp only [Function.update_apply, Fin.ext_iff,
          show (3 * D.labW + 0 = 3 * D.labW + 0) ↔ True from iff_true_intro rfl,
          show (6 * D.labW + 0 = 3 * D.labW + 0) ↔ False from iff_false_intro (fun h => by omega),
          show (7 * D.labW + 0 = 0 * D.labW + 0) ↔ False from iff_false_intro (fun h => by omega), ↓reduceIte]
        rw [evalRev_fieldCopyRev_at (L := D.labW) (f1 := 1) (f2 := 8) _ _ _ _ (f := 3) (k := 0) (hf := by nlinarith) (hk := hL),
          if_neg (by decide),
          evalRev_fieldCopyRev_at (L := D.labW) (f1 := 1) (f2 := 8) _ _ _ _ (f := 6) (k := 0) (hf := by nlinarith) (hk := hL),
          if_neg (by decide)]
        simp only [Function.update_apply, Fin.ext_iff,
          show (3 * D.labW + 0 = 0 * D.labW + 0) ↔ False from iff_false_intro (fun h => by omega),
          show (6 * D.labW + 0 = 0 * D.labW + 0) ↔ False from iff_false_intro (fun h => by omega), ↓reduceIte]
        have h30 := hq0_at 3 (by decide) 0 hL; have h60 := hq0_at 6 (by decide) 0 hL
        dsimp only [wireIn] at h30 h60
        rw [h30, h60]
        cases ω
        · have hκ := hf_eq rfl; simp [hL.ne', hκ, birrFields]
        · simp only [ValidIn, ↓reduceIte] at hv; rcases hv with ⟨ab, rfl, _⟩; simp [hL.ne', birrFields]
      · rw [Function.update_apply, if_neg (wireIn_ne D (Or.inr hk0)),
          Function.update_apply, if_neg (wireIn_ne D (Or.inr hk0))]
        dsimp only [wireIn]
        rw [evalRev_fieldCopyRev_at (L := D.labW) (f1 := 1) (f2 := 8) _ _ _ _ (f := 3) (k := k) (hf := by nlinarith) (hk := hk),
          if_neg (by decide),
          Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
          Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        have h3k := hq0_at 3 (by decide) k hk; dsimp only [wireIn] at h3k; rw [h3k]
        cases ω
        · have hκ := hf_eq rfl; simp [hκ, birrFields, hbit1 k, hk0]
        · simp only [ValidIn, ↓reduceIte] at hv; rcases hv with ⟨ab, rfl, _⟩; simp [birrFields]
    · have hwn (f₁ f₂ k₁ k₂ : ℕ) (hne : f₁ ≠ f₂) (h1 : k₁ < D.labW) (h2 : k₂ < D.labW) :
          (f₁ * D.labW + k₁ = f₂ * D.labW + k₂ ↔ False) :=
        iff_false_intro (fun heq => by
          rcases lt_or_gt_of_ne hne with h | h
          · have : f₁ * D.labW + k₁ < f₂ * D.labW := by nlinarith
            omega
          · have : f₂ * D.labW + k₂ < f₁ * D.labW := by nlinarith
            omega)
      rw [Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
        evalRev_ctrlFieldCopyRev_at (L := D.labW), dif_pos (by dsimp [wireIn]; omega)]
      dsimp only [wireIn]
      rw [show (⟨1 * D.labW + (4 * D.labW + k - 4 * D.labW), by omega⟩ : Fin (W_in D)) =
          ⟨1 * D.labW + k, by omega⟩ from Fin.ext (by dsimp; omega)]
      simp only [Function.update_apply, Fin.ext_iff,
        hwn 4 6 k 0 (by decide) hk hL, hwn 4 3 k 0 (by decide) hk hL,
        hwn 6 3 0 0 (by decide) hL hL,
        hwn 1 6 k 0 (by decide) hk hL, hwn 1 3 k 0 (by decide) hk hL,
        show (6 * D.labW = 6 * D.labW + 0) ↔ True from iff_true_intro (by omega),
        show (6 * D.labW = 3 * D.labW + 0) ↔ False from iff_false_intro (fun h => by omega),
        show (7 * D.labW + 0 = 0 * D.labW + 0) ↔ False from iff_false_intro (fun h => by omega), ↓reduceIte]
      rw [evalRev_fieldCopyRev_at (L := D.labW) (f1 := 1) (f2 := 8) _ _ _ _ (f := 4) (k := k) (hf := by nlinarith) (hk := hk),
        evalRev_fieldCopyRev_at (L := D.labW) (f1 := 1) (f2 := 8) _ _ _ _ (f := 6) (k := 0) (hf := by nlinarith) (hk := hL),
        evalRev_fieldCopyRev_at (L := D.labW) (f1 := 1) (f2 := 8) _ _ _ _ (f := 1) (k := k) (hf := by nlinarith) (hk := hk),
        if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      simp only [Function.update_apply, Fin.ext_iff,
        hwn 4 7 k 0 (by decide) hk hL, hwn 4 0 k 0 (by decide) hk hL,
        hwn 6 7 0 0 (by decide) hL hL, hwn 6 0 0 0 (by decide) hL hL,
        hwn 1 7 k 0 (by decide) hk hL, hwn 1 0 k 0 (by decide) hk hL, ↓reduceIte]
      have h60 := hq0_at 6 (by decide) 0 hL; have h4k := hq0_at 4 (by decide) k hk; have h1k := hq0_at 1 (by decide) k hk
      dsimp only [wireIn] at h60 h4k h1k
      rw [h60, h4k, h1k]
      cases ω
      · have hκ := hf_eq rfl; simp [hL.ne', hκ, birrFields]
      · simp only [ValidIn, ↓reduceIte] at hv; rcases hv with ⟨ab, rfl, _⟩; simp [hL.ne', hardInAVal, birrFields]
    · rw [Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
        evalRev_ctrlFieldCopyRev_at (L := D.labW), dif_neg (by dsimp [wireIn]; omega),
        Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
        Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
        Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide)))]
      dsimp only [wireIn]
      rw [evalRev_fieldCopyRev_at (L := D.labW) (f1 := 1) (f2 := 8) _ _ _ _ (f := 5) (k := k) (hf := by nlinarith) (hk := hk),
        if_neg (by decide),
        Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
        Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      have h5k := hq0_at 5 (by decide) k hk; dsimp only [wireIn] at h5k; rw [h5k]
      cases ω
      · have hκ := hf_eq rfl; simp [hκ, birrFields]
      · simp only [ValidIn, ↓reduceIte] at hv; rcases hv with ⟨ab, rfl, _⟩; simp [hardInBVal, birrFields]
    · by_cases hk0 : k = 0
      · rw [Function.update_apply, if_pos (Fin.ext (by simp [wireIn, hk0])),
          evalRev_ctrlFieldCopyRev_at (L := D.labW), dif_neg (by dsimp [wireIn]; omega),
          Function.update_apply, if_pos rfl,
          Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
          Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide)))]
        dsimp only [wireIn]
        rw [evalRev_fieldCopyRev_at (L := D.labW) (f1 := 1) (f2 := 8) _ _ _ _ (f := 6) (k := 0) (hf := by nlinarith) (hk := hL),
          if_neg (by decide),
          Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
          Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        have h60 := hq0_at 6 (by decide) 0 hL; dsimp only [wireIn] at h60; rw [h60]
        cases ω <;> simp [hk0]
      · rw [Function.update_apply, if_neg (wireIn_ne D (Or.inr hk0)),
          evalRev_ctrlFieldCopyRev_at (L := D.labW), dif_neg (by dsimp [wireIn]; omega),
          Function.update_apply, if_neg (wireIn_ne D (Or.inr hk0)),
          Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
          Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide)))]
        dsimp only [wireIn]
        rw [evalRev_fieldCopyRev_at (L := D.labW) (f1 := 1) (f2 := 8) _ _ _ _ (f := 6) (k := k) (hf := by nlinarith) (hk := hk),
          if_neg (by decide),
          Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
          Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        have h6k := hq0_at 6 (by decide) k hk; dsimp only [wireIn] at h6k; rw [h6k]
        cases ω <;> simp [hbit1 k, hk0]
    · rw [Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
        evalRev_ctrlFieldCopyRev_at (L := D.labW), dif_neg (by dsimp [wireIn]; omega),
        Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
        Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
        Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide)))]
      dsimp only [wireIn]
      rw [evalRev_fieldCopyRev_at (L := D.labW) (f1 := 1) (f2 := 8) _ _ _ _ (f := 7) (k := k) (hf := by nlinarith) (hk := hk),
        if_neg (by decide)]
      by_cases hk0 : k = 0
      · rw [Function.update_apply, if_pos (Fin.ext (by simp [hk0])),
          Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        simpa [wireIn, birrFields, hk0] using hq0_at 7 (by decide) 0 hL
      · rw [Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
          Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        simpa [wireIn, birrFields, hbit1 k, hk0] using hq0_at 7 (by decide) k hk
    · rw [Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
        evalRev_ctrlFieldCopyRev_at (L := D.labW), dif_neg (by dsimp [wireIn]; omega),
        Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
        Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
        Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide)))]
      dsimp only [wireIn]
      rw [evalRev_fieldCopyRev_at (L := D.labW) (f1 := 1) (f2 := 8) _ _ _ _ (f := 8) (k := k) (hf := by nlinarith) (hk := hk),
        if_pos rfl,
        Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
        Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
        Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
        Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      have h8k := hq0_at 8 (by decide) k hk; have h1k := hq0_at 1 (by decide) k hk
      dsimp only [wireIn] at h8k h1k
      rw [h8k, h1k]
      simp [birrFields]
    · rw [Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
        evalRev_ctrlFieldCopyRev_at (L := D.labW), dif_neg (by dsimp [wireIn]; omega),
        Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
        Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide))),
        Function.update_apply, if_neg (wireIn_ne D (Or.inl (by decide)))]
      dsimp only [wireIn]
      rw [evalRev_fieldCopyRev_at (L := D.labW) (f1 := 1) (f2 := 8) _ _ _ _ (f := 9) (k := k) (hf := by nlinarith) (hk := hk),
        if_neg (by decide),
        Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
        Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      have h9k := hq0_at 9 (by decide) k hk; dsimp only [wireIn] at h9k; rw [h9k]
      simp [birrFields]
  · intro i hi
    dsimp only [hardInS1]
    have hne : ∀ (f k : ℕ) (hf : f < 10) (hk : k < D.labW), i ≠ wireIn D f k hf hk := by
      intro f k hf hk heq
      have := congrArg Fin.val heq
      dsimp [wireIn] at this
      have : f * D.labW + k < 10 * D.labW := by nlinarith
      omega
    rw [evalRev_append, evalRev_append, evalRev_append, evalRev_append, evalRev_cons, evalRev_nil]
    dsimp only [RevGate.eval]
    rw [Function.update_apply, if_neg (hne 6 0 _ _),
      evalRev_ctrlFieldCopyRev_at (L := D.labW), dif_neg (by omega),
      evalRev_cons, evalRev_cons, evalRev_cons, evalRev_nil, RevGate.eval, RevGate.eval, RevGate.eval,
      Function.update_apply, if_neg (hne 6 0 _ _),
      Function.update_apply, if_neg (hne 3 0 _ _),
      Function.update_apply, if_neg (hne 3 0 _ _),
      evalRev_fieldCopyRev,
      evalRev_cons, evalRev_cons, evalRev_nil, RevGate.eval, RevGate.eval]
    dsimp only
    rw [dif_neg (by omega), Function.update_apply, if_neg (hne 7 0 _ _),
      Function.update_apply, if_neg (hne 0 0 _ _)]
    exact hq0_ge i hi

private lemma act_hardInCirc_mid (D : FieldData) (hq : 2 < D.q) (h4 : 4 ≤ D.labW)
    (q1 : Qubits (W_in D)) (γ : D.Lab) (ω : Bool) (a_val b_val : ℕ)
    (h10le : 10 * D.labW ≤ W_in D)
    (hlab_lt : ∀ α : D.Lab, α.val < 2 ^ D.labW)
    (hN_lt : D.q - 1 < 2 ^ D.labW)
    (ha_lt : (if ω then a_val else 0) < 2 ^ D.labW)
    (hsub_val : (if ω then b_val else 0) = if ω then ((γ.val + 2 ^ D.labW - a_val) % 2 ^ D.labW +
      (if γ.val < a_val then D.q - 1 else 0)) % 2 ^ D.labW else 0)
    (hq1_at : ∀ (f : ℕ) (hf : f < 10) (k : ℕ) (hk : k < D.labW),
      q1 (wireIn D f k hf hk) = match f with
        | 1 => γ.val.testBit k
        | 4 => if ω then a_val.testBit k else false
        | 5 => if ω then b_val.testBit k else false
        | 6 => if ω then (k == 0) else false
        | _ => false) :
    let mid := subModComputeRev D h4 ++
      fieldCopyRev D.labW 7 5 (by nlinarith) (by nlinarith) (by decide) ++
      (subModComputeRev D h4).reverse
    let q4 := evalRev mid q1
    (∀ i : Fin (W_in D), ¬ (5 * D.labW ≤ i.val ∧ i.val < 6 * D.labW) → q4 i = q1 i) ∧
    (∀ k (hk : k < D.labW), q4 (wireIn D 5 k (by omega) hk) = false) := by
  have hL : 0 < D.labW := by omega
  dsimp only
  simp only [evalRev_append]
  set q2 := evalRev (subModComputeRev D h4) q1
  have hsub := evalRev_subLoopRev D h4 D.labW le_rfl q1 γ.val (if ω then a_val else 0)
    (fun k hk => hq1_at 1 (by omega) k hk)
    (fun k hk => by rw [hq1_at 4 (by omega) k hk]; cases ω <;> simp)
    (fun k hk => hq1_at 0 (by omega) k hk)
    (fun k hk => hq1_at 2 (by omega) k hk)
    (hq1_at 9 (by omega) 0 (by omega)) (hq1_at 9 (by omega) 1 (by omega)) (hq1_at 9 (by omega) 2 (by omega))
  rcases hsub with ⟨hs0, hs2, hs90, hs91, hs92, hs_other⟩
  set q1a := evalRev (subLoopRev D h4 D.labW le_rfl) q1
  have hq1a_3 : ∀ k (hk : k < D.labW), q1a (wireIn D 3 k (by omega) hk) = false := by
    intro k hk
    rw [hs_other _ (fun _ _ => wireIn_ne D (Or.inl (by decide)))
      (fun _ _ => wireIn_ne D (Or.inl (by decide)))
      (wireIn_ne D (Or.inl (by decide)))
      (wireIn_ne D (Or.inl (by decide)))
      (wireIn_ne D (Or.inl (by decide)))]
    exact hq1_at 3 (by omega) k hk
  have hload := evalRev_loadNRev D h4 q1a hq1a_3
  rcases hload with ⟨hl3, hl_other⟩
  set q1b := evalRev (loadNRev D h4) q1a
  let d_val : ℕ := (2 ^ D.labW + γ.val - (if ω then a_val else 0)) % 2 ^ D.labW
  let N_val : ℕ := if γ.val < (if ω then a_val else 0) then D.q - 1 else 0
  have hd_lt : d_val < 2 ^ D.labW := Nat.mod_lt _ (by positivity)
  have hN_lt' : N_val < 2 ^ D.labW := by
    dsimp [N_val]
    by_cases hlt : γ.val < (if ω then a_val else 0)
    · rw [if_pos hlt]; exact hN_lt
    · rw [if_neg hlt]; positivity
  have hq1b_0 : ∀ k (hk : k < D.labW), q1b (wireIn D 0 k (by omega) hk) = d_val.testBit k := by
    intro k hk
    rw [hl_other _ (fun _ _ => wireIn_ne D (Or.inl (by decide))), hs0 k hk, if_pos hk]
    exact (testBit_subDiffBit (hlab_lt γ) ha_lt hk).symm
  have hq1b_3 : ∀ k (hk : k < D.labW), q1b (wireIn D 3 k (by omega) hk) = N_val.testBit k := by
    intro k hk
    rw [hl3 k hk, hs90, if_pos rfl, borrowBit_eq, Nat.mod_eq_of_lt (hlab_lt γ), Nat.mod_eq_of_lt ha_lt]
    by_cases hlt : γ.val < (if ω then a_val else 0)
    · simp [N_val, hlt]
    · simp [N_val, hlt]
  have hq1b_60 : q1b (wireIn D 6 0 (by omega) (by omega)) = ω := by
    rw [hl_other _ (fun _ _ => wireIn_ne D (Or.inl (by decide))),
      hs_other _ (fun _ _ => wireIn_ne D (Or.inl (by decide)))
        (fun _ _ => wireIn_ne D (Or.inl (by decide)))
        (wireIn_ne D (Or.inl (by decide)))
        (wireIn_ne D (Or.inl (by decide)))
        (wireIn_ne D (Or.inl (by decide)))]
    have h := hq1_at 6 (by omega) 0 (by omega)
    cases ω <;> simpa using h
  have hq1b_7 : ∀ k (hk : k < D.labW), q1b (wireIn D 7 k (by omega) hk) = false := by
    intro k hk
    rw [hl_other _ (fun _ _ => wireIn_ne D (Or.inl (by decide))),
      hs_other _ (fun _ _ => wireIn_ne D (Or.inl (by decide)))
        (fun _ _ => wireIn_ne D (Or.inl (by decide)))
        (wireIn_ne D (Or.inl (by decide)))
        (wireIn_ne D (Or.inl (by decide)))
        (wireIn_ne D (Or.inl (by decide)))]
    exact hq1_at 7 (by omega) k hk
  have hq1b_8 : ∀ k (hk : k < D.labW), q1b (wireIn D 8 k (by omega) hk) = false := by
    intro k hk
    rw [hl_other _ (fun _ _ => wireIn_ne D (Or.inl (by decide))),
      hs_other _ (fun _ _ => wireIn_ne D (Or.inl (by decide)))
        (fun _ _ => wireIn_ne D (Or.inl (by decide)))
        (wireIn_ne D (Or.inl (by decide)))
        (wireIn_ne D (Or.inl (by decide)))
        (wireIn_ne D (Or.inl (by decide)))]
    exact hq1_at 8 (by omega) k hk
  have hq1b_91 : q1b (wireIn D 9 1 (by omega) (by omega)) = false := by
    rw [hl_other _ (fun _ _ => wireIn_ne D (Or.inl (by decide)))]
    exact hs91
  have hadd := evalRev_addLoopRev D h4 D.labW le_rfl q1b d_val N_val ω hq1b_60 hq1b_0 hq1b_3 hq1b_7 hq1b_8 hq1b_91
  rcases hadd with ⟨ha7, _, _, ha_other⟩
  have hq2_7 : ∀ k (hk : k < D.labW), q2 (wireIn D 7 k (by omega) hk) =
      if ω then b_val.testBit k else false := by
    intro k hk
    have hq2_eq : q2 = evalRev (addLoopRev D h4 D.labW le_rfl) q1b := by
      simp [q2, subModComputeRev, evalRev_append, q1b, q1a]
    rw [hq2_eq, ha7 k hk, if_pos hk]
    cases ω
    · rfl
    · simp only [↓reduceIte]
      rw [← testBit_addSumBit hd_lt hN_lt' hk]
      congr 1
      dsimp only [d_val, N_val]
      rw [if_pos rfl, add_comm (2 ^ D.labW) γ.val]
      simpa using hsub_val.symm
  set q3 := evalRev (fieldCopyRev D.labW 7 5 (by nlinarith) (by nlinarith) (by decide)) q2
  have hq3_5 : ∀ k (hk : k < D.labW), q3 (wireIn D 5 k (by omega) hk) = false := by
    intro k hk
    dsimp only [q3, wireIn]
    rw [evalRev_fieldCopyRev_at (L := D.labW) (f1 := 7) (f2 := 5) _ _ _ _ (f := 5) (k := k) (hf := by nlinarith) (hk := hk),
      if_pos rfl]
    change xor (q2 (wireIn D 5 k (by omega) hk)) (q2 (wireIn D 7 k (by omega) hk)) = false
    rw [hq2_7 k hk]
    have hq2_5 : q2 (wireIn D 5 k (by omega) hk) = q1 (wireIn D 5 k (by omega) hk) := by
      apply evalRev_eq_of_notin_writes
      intro g hg heq
      apply subModComputeRev_support D h4 g hg g.writes
      · cases g <;> simp [RevGate.writes, RevGate.support]
      · rw [heq]; dsimp [wireIn]; omega
    rw [hq2_5, hq1_at 5 (by omega) k hk]
    simp [Bool.xor_self]
  have hq3_off5 : ∀ i : Fin (W_in D), ¬ (5 * D.labW ≤ i.val ∧ i.val < 6 * D.labW) → q3 i = q2 i := by
    intro i hi
    dsimp only [q3]
    rw [evalRev_fieldCopyRev]
    dsimp only
    rw [dif_neg (by omega)]
  let S : Finset (Fin (W_in D)) := Finset.univ.filter fun i => ¬ (5 * D.labW ≤ i.val ∧ i.val < 6 * D.labW)
  have hsupp_rev : ∀ g ∈ (subModComputeRev D h4).reverse, ∀ y ∈ g.support, y ∈ S := by
    intro g hg y hy
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, subModComputeRev_support D h4 g (List.mem_reverse.mp hg) y hy⟩
  constructor
  · intro i hi
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    calc evalRev (subModComputeRev D h4).reverse q3 i
        = evalRev (subModComputeRev D h4).reverse q2 i :=
          evalRev_congr_support (subModComputeRev D h4).reverse S hsupp_rev q3 q2
            (fun y hy => hq3_off5 y (Finset.mem_filter.mp hy).2) i hiS
      _ = q1 i := congrFun (evalRev_reverse (subModComputeRev D h4) q1) i
  · intro k hk
    have hnw : ∀ g ∈ (subModComputeRev D h4).reverse, g.writes ≠ wireIn D 5 k (by omega) hk := by
      intro g hg heq
      apply subModComputeRev_support D h4 g (List.mem_reverse.mp hg) g.writes
      · cases g <;> simp [RevGate.writes, RevGate.support]
      · rw [heq]; dsimp [wireIn]; omega
    rw [evalRev_eq_of_notin_writes _ q3 _ hnw, hq3_5 k hk]

private lemma act_hardInCirc_tail (D : FieldData) (hq : 2 < D.q) (x : InRegHard D)
    (γ : D.Lab) (κ : D.BIrr) (ω : Bool) (hv : ValidIn D (.inr γ) κ ω (.inr γ))
    (hx_eq : x.1 = ⟨(.inr γ, κ, ω, .inr γ), hv⟩)
    (q1 q4 : Qubits (W_in D))
    (hq1_at : ∀ (f : ℕ) (hf : f < 10) (k : ℕ) (hk : k < D.labW),
      q1 (wireIn D f k hf hk) = match f with
        | 1 => γ.val.testBit k
        | 4 => if ω then (hardInAVal κ).testBit k else false
        | 5 => if ω then (hardInBVal κ).testBit k else false
        | 6 => if ω then (k == 0) else false
        | _ => false)
    (hq1_ge : ∀ i : Fin (W_in D), 10 * D.labW ≤ i.val → q1 i = false)
    (hq4_S : ∀ i : Fin (W_in D), ¬ (5 * D.labW ≤ i.val ∧ i.val < 6 * D.labW) → q4 i = q1 i)
    (hq4_5 : ∀ (k : ℕ) (hk : k < D.labW), q4 (wireIn D 5 k (by omega) hk) = false) :
    evalRev (fieldSwapRev (W := W_in D) D.labW 2 4
        (le_trans (Nat.mul_le_mul_right D.labW (by decide)) (le_max_left _ _))
        (le_trans (Nat.mul_le_mul_right D.labW (by decide)) (le_max_left _ _)) (by decide))
      (evalRev (swapRev
          (wireIn D 1 0 (by omega) (by have := four_le_labW D hq; omega))
          (wireIn D 6 0 (by omega) (by have := four_le_labW D hq; omega))
          (wireIn_ne D (Or.inl (by decide))))
        (evalRev (fieldSwapRev (W := W_in D) D.labW 0 1
          (le_trans (Nat.mul_le_mul_right D.labW (by decide)) (le_max_left _ _))
          (le_trans (Nat.mul_le_mul_right D.labW (by decide)) (le_max_left _ _)) (by decide)) q4)) =
      padTo (W_in D) (D.gammaInCode (hardInMap D x)) := by
  haveI : NeZero (D.q - 1) := ⟨by omega⟩
  have h4 := four_le_labW D hq
  have hL : 0 < D.labW := by omega
  have h10le : 10 * D.labW ≤ W_in D := le_max_left _ _
  have hxin : hardInMap D x = (γ, if ω then (match κ with | .inl ab => some ab.1 | .inr _ => none) else none) := by
    simp [hardInMap, hx_eq]
  have hbit1 : ∀ j : ℕ, (1 : ℕ).testBit j = decide (j = 0) := by
    intro j; cases j with | zero => decide | succ j =>
      rw [Nat.testBit_lt_two_pow]; simp; calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  funext i
  by_cases hi10 : i.val < 10 * D.labW
  · set f := i.val / D.labW
    set k := i.val % D.labW
    have hf_lt : f < 10 := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hi10)
    have hk_lt : k < D.labW := Nat.mod_lt _ hL
    have hfle : (f + 1) * D.labW ≤ W_in D := le_trans (Nat.mul_le_mul_right D.labW hf_lt) h10le
    have hi_eq : i = wireIn D f k hf_lt hk_lt := Fin.ext (by
      dsimp [wireIn, f, k]; rw [Nat.mul_comm (i.val / D.labW) D.labW, Nat.div_add_mod])
    rw [hi_eq]
    conv_lhs => dsimp only [wireIn]
    rw [evalRev_fieldSwapRev_at (L := D.labW) 2 4 (by omega) (by omega) (by decide) _ f k hfle hk_lt]
    have hsw : ∀ (f' : ℕ) (hf' : f' < 10) (k' : ℕ) (hk' : k' < D.labW),
        evalRev (swapRev (wireIn D 1 0 (by omega) (by omega)) (wireIn D 6 0 (by omega) (by omega))
            (wireIn_ne D (Or.inl (by decide))))
          (evalRev (fieldSwapRev D.labW 0 1 (by omega) (by omega) (by decide)) q4)
          (wireIn D f' k' hf' hk') =
        if f' = 1 ∧ k' = 0 then q4 (wireIn D 6 0 (by omega) (by omega))
        else if f' = 6 ∧ k' = 0 then q4 (wireIn D 0 0 (by omega) (by omega))
        else if f' = 0 then q4 (wireIn D 1 k' (by omega) hk')
        else if f' = 1 then q4 (wireIn D 0 k' (by omega) hk')
        else q4 (wireIn D f' k' hf' hk') := by
      intro f' hf' k' hk'
      have hf'le : (f' + 1) * D.labW ≤ W_in D := le_trans (Nat.mul_le_mul_right D.labW hf') h10le
      rw [evalRev_swapRev]
      dsimp only
      by_cases h10 : wireIn D f' k' hf' hk' = wireIn D 1 0 (by omega) (by omega)
      · have heq : f' = 1 ∧ k' = 0 := by
          have hv' := congrArg Fin.val h10; dsimp [wireIn] at hv'
          have hdiv := congrArg (· / D.labW) hv'
          have hmod := congrArg (· % D.labW) hv'
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hk', zero_add,
            Nat.mul_div_left 1 hL] at hdiv
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk',
            Nat.mul_mod_left] at hmod
          exact ⟨hdiv, hmod⟩
        rw [if_pos h10, if_pos heq]
        dsimp only [wireIn]
        rw [evalRev_fieldSwapRev_at (L := D.labW) 0 1 (by omega) (by omega) (by decide) q4 6 0 (by omega) (by omega)]
        simp
      · rw [if_neg h10]
        have hnot10 : ¬ (f' = 1 ∧ k' = 0) := fun ⟨h1, h2⟩ => h10 (by subst h1 h2; rfl)
        rw [if_neg hnot10]
        by_cases h60 : wireIn D f' k' hf' hk' = wireIn D 6 0 (by omega) (by omega)
        · have heq : f' = 6 ∧ k' = 0 := by
            have hv' := congrArg Fin.val h60; dsimp [wireIn] at hv'
            have hdiv := congrArg (· / D.labW) hv'
            have hmod := congrArg (· % D.labW) hv'
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hk', zero_add,
              Nat.mul_div_left 6 hL] at hdiv
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk',
              Nat.mul_mod_left] at hmod
            exact ⟨hdiv, hmod⟩
          rw [if_pos h60, if_pos heq]
          dsimp only [wireIn]
          rw [evalRev_fieldSwapRev_at (L := D.labW) 0 1 (by omega) (by omega) (by decide) q4 1 0 (by omega) (by omega)]
          simp
        · rw [if_neg h60]
          have hnot60 : ¬ (f' = 6 ∧ k' = 0) := fun ⟨h1, h2⟩ => h60 (by subst h1 h2; rfl)
          rw [if_neg hnot60]
          dsimp only [wireIn]
          rw [evalRev_fieldSwapRev_at (L := D.labW) 0 1 (by omega) (by omega) (by decide) q4 f' k' hf'le hk']
    have hq4_non5 : ∀ (f' : ℕ) (hf' : f' < 10) (hf5 : f' ≠ 5) (k' : ℕ) (hk' : k' < D.labW),
        q4 (wireIn D f' k' hf' hk') = q1 (wireIn D f' k' hf' hk') := by
      intro f' hf' hf5 k' hk'
      apply hq4_S
      intro ⟨hlo, hhi⟩
      dsimp [wireIn] at hlo hhi
      rcases lt_or_gt_of_ne hf5 with hlt | hgt
      · have : f' * D.labW + k' < 5 * D.labW := by
          calc f' * D.labW + k' < f' * D.labW + D.labW := by omega
            _ = (f' + 1) * D.labW := by ring
            _ ≤ 5 * D.labW := Nat.mul_le_mul_right D.labW hlt
        omega
      · have : 6 * D.labW ≤ f' * D.labW := Nat.mul_le_mul_right D.labW hgt
        omega
    have hrhs_at : padTo (W_in D) (D.gammaInCode (hardInMap D x)) (wireIn D f k hf_lt hk_lt) =
        match f with
        | 0 => γ.val.testBit k
        | 1 => if ω then (k == 0) else false
        | 2 => if ω then (hardInAVal κ).testBit k else false
        | _ => false := by
      rw [hxin]
      by_cases hlt_g : f * D.labW + k < 1 * D.labW + (D.r + 1) * D.labW
      · simp only [wireIn]
        simp only [padTo, dif_pos hlt_g, FieldData.gammaInCode]
        by_cases hf0 : f = 0
        · have hcast : (⟨f * D.labW + k, hlt_g⟩ : Fin (1 * D.labW + (D.r + 1) * D.labW)) =
              Fin.castAdd ((D.r + 1) * D.labW) ⟨k, by omega⟩ := Fin.ext (by simp [hf0])
          rw [hcast, append_castAdd]
          have hf0_match : (match f with
              | 0 => γ.val.testBit k
              | 1 => if ω then (k == 0) else false
              | 2 => if ω then (hardInAVal κ).testBit k else false
              | _ => false) = γ.val.testBit k := by rw [hf0]; rfl
          rw [hf0_match, show (⟨k, by omega⟩ : Fin (1 * D.labW)) = ⟨0 * D.labW + k, by omega⟩ from
            Fin.ext (by simp)]
          exact packNat_field hL _ 0 k hk_lt
        · have hf_ge1 : 1 ≤ f := Nat.pos_of_ne_zero hf0
          have hsub_lt : (f - 1) * D.labW + k < (D.r + 1) * D.labW := by
            have h_eq : (f - 1) * D.labW + D.labW = f * D.labW := by
              calc (f - 1) * D.labW + D.labW = ((f - 1) + 1) * D.labW := by ring
                _ = f * D.labW := by rw [Nat.sub_add_cancel hf_ge1]
            have hlt1 : (f - 1) * D.labW + k + 1 * D.labW = f * D.labW + k := by
              rw [one_mul, ← h_eq]; ring
            omega
          have hnat : (⟨f * D.labW + k, hlt_g⟩ : Fin (1 * D.labW + (D.r + 1) * D.labW)) =
              Fin.natAdd (1 * D.labW) ⟨(f - 1) * D.labW + k, hsub_lt⟩ := by
            ext; simp only [Fin.val_natAdd]
            calc f * D.labW + k = ((f - 1) + 1) * D.labW + k := by rw [Nat.sub_add_cancel hf_ge1]
              _ = 1 * D.labW + ((f - 1) * D.labW + k) := by ring
          rw [hnat, append_natAdd]
          have hf1_lt : f - 1 < D.r + 1 := by
            by_contra hge
            have : (D.r + 1) * D.labW ≤ (f - 1) * D.labW := Nat.mul_le_mul_right D.labW (by omega)
            omega
          unfold FieldData.tagCode FieldData.xEmb
          cases ω
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [packNat_field hL _ ⟨f - 1, hf1_lt⟩ k hk_lt]
            simp only [FieldData.digit, map_zero, Polynomial.coeff_zero, ZMod.val_zero, ite_self,
              Nat.zero_testBit]
            have hmatch : ∀ n : ℕ, 1 ≤ n →
                false = match n with
                  | 0 => γ.val.testBit k
                  | 1 => false
                  | 2 => false
                  | _ => false := fun n hn => by
              rcases n with _ | _ | _ | _ <;> first | omega | rfl
            exact hmatch f hf_ge1
          · simp only [↓reduceIte]
            cases κ with
            | inl ab =>
              simp only
              rw [packNat_field hL _ ⟨f - 1, hf1_lt⟩ k hk_lt]
              dsimp only
              have hmatch : ∀ n : ℕ, 1 ≤ n →
                  (if n - 1 = 0 then 1 else if n - 1 = 1 then ab.1.val else 0).testBit k =
                    match n with
                    | 0 => γ.val.testBit k
                    | 1 => (k == 0)
                    | 2 => (hardInAVal (.inl ab)).testBit k
                    | _ => false := fun n hn => by
                rcases n with _ | _ | _ | _
                · omega
                · simp [hbit1 k]; cases k <;> rfl
                · simp [hardInAVal]
                · simp
              exact hmatch f hf_ge1
            | inr _ =>
              simp only [ValidIn, ↓reduceIte] at hv; rcases hv with ⟨ab, hκ, _⟩; cases hκ
      · simp only [wireIn]
        simp only [padTo, dif_neg hlt_g]
        have hf_ge3 : 3 ≤ f := by
          have hr1 : 1 ≤ D.r := D.hr
          by_contra hlt3
          have : f * D.labW + k < 3 * D.labW := by nlinarith
          have : 3 * D.labW ≤ 1 * D.labW + (D.r + 1) * D.labW := by
            calc 3 * D.labW = 1 * D.labW + 2 * D.labW := by ring
              _ ≤ 1 * D.labW + (D.r + 1) * D.labW :=
                Nat.add_le_add_left (Nat.mul_le_mul_right D.labW (by omega)) _
          omega
        have hmatch : ∀ n : ℕ, 3 ≤ n →
            false = match n with
              | 0 => γ.val.testBit k
              | 1 => if ω then (k == 0) else false
              | 2 => if ω then (hardInAVal κ).testBit k else false
              | _ => false := fun n hn => by
          rcases n with _ | _ | _ | _ <;> first | omega | rfl
        exact hmatch f hf_ge3
    rw [hrhs_at]
    dsimp only [wireIn] at hsw hq1_at hq4_non5 hq4_5
    have hf_cases : ∀ m < 10, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 :=
      fun m hm => by omega
    rcases hf_cases f hf_lt with hf' | hf' | hf' | hf' | hf' | hf' | hf' | hf' | hf' | hf'
    · simp only [hf', show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 4 by decide, ↓reduceIte]
      rw [hsw 0 (by decide) k hk_lt]
      simp only [show ¬(0 = 1 ∧ k = 0) by omega, show ¬(0 = 6 ∧ k = 0) by omega, ↓reduceIte,
        hq4_non5 1 (by decide) (by decide) k hk_lt, hq1_at 1 (by decide) k hk_lt]
    · simp only [hf', show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 4 by decide, ↓reduceIte]
      rw [hsw 1 (by decide) k hk_lt]
      by_cases hk0 : k = 0
      · simp only [hk0, and_self, ↓reduceIte, hq4_non5 6 (by decide) (by decide) 0 hL,
          hq1_at 6 (by decide) 0 hL]
      · simp only [hk0, and_false, false_and, show (1 : ℕ) ≠ 0 by decide,
          ↓reduceIte, hq4_non5 0 (by decide) (by decide) k hk_lt, hq1_at 0 (by decide) k hk_lt]
        simp [hk0]
    · simp only [hf', ↓reduceIte]
      rw [hsw 4 (by decide) k hk_lt]
      simp only [show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 6 by decide, show (4 : ℕ) ≠ 0 by decide,
        false_and, ↓reduceIte, hq4_non5 4 (by decide) (by decide) k hk_lt, hq1_at 4 (by decide) k hk_lt]
    · simp only [hf', show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 4 by decide, ↓reduceIte]
      rw [hsw 3 (by decide) k hk_lt]
      simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 6 by decide, show (3 : ℕ) ≠ 0 by decide,
        false_and, ↓reduceIte, hq4_non5 3 (by decide) (by decide) k hk_lt, hq1_at 3 (by decide) k hk_lt]
    · simp only [hf', show (4 : ℕ) ≠ 2 by decide, ↓reduceIte]
      rw [hsw 2 (by decide) k hk_lt]
      simp only [show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 6 by decide, show (2 : ℕ) ≠ 0 by decide,
        false_and, ↓reduceIte, hq4_non5 2 (by decide) (by decide) k hk_lt, hq1_at 2 (by decide) k hk_lt]
    · simp only [hf', show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceIte]
      rw [hsw 5 (by decide) k hk_lt]
      simp only [show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 6 by decide, show (5 : ℕ) ≠ 0 by decide,
        false_and, ↓reduceIte, hq4_5 k hk_lt]
    · simp only [hf', show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 4 by decide, ↓reduceIte]
      rw [hsw 6 (by decide) k hk_lt]
      by_cases hk0 : k = 0
      · simp only [hk0, and_self, show (6 : ℕ) ≠ 1 by decide, false_and, ↓reduceIte,
          hq4_non5 0 (by decide) (by decide) 0 hL, hq1_at 0 (by decide) 0 hL]
      · simp only [hk0, and_false, show (6 : ℕ) ≠ 1 by decide, show (6 : ℕ) ≠ 0 by decide,
          false_and, ↓reduceIte, hq4_non5 6 (by decide) (by decide) k hk_lt, hq1_at 6 (by decide) k hk_lt]
        simp [hk0]
    · simp only [hf', show (7 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 4 by decide, ↓reduceIte]
      rw [hsw 7 (by decide) k hk_lt]
      simp only [show (7 : ℕ) ≠ 1 by decide, show (7 : ℕ) ≠ 6 by decide, show (7 : ℕ) ≠ 0 by decide,
        false_and, ↓reduceIte, hq4_non5 7 (by decide) (by decide) k hk_lt, hq1_at 7 (by decide) k hk_lt]
    · simp only [hf', show (8 : ℕ) ≠ 2 by decide, show (8 : ℕ) ≠ 4 by decide, ↓reduceIte]
      rw [hsw 8 (by decide) k hk_lt]
      simp only [show (8 : ℕ) ≠ 1 by decide, show (8 : ℕ) ≠ 6 by decide, show (8 : ℕ) ≠ 0 by decide,
        false_and, ↓reduceIte, hq4_non5 8 (by decide) (by decide) k hk_lt, hq1_at 8 (by decide) k hk_lt]
    · simp only [hf', show (9 : ℕ) ≠ 2 by decide, show (9 : ℕ) ≠ 4 by decide, ↓reduceIte]
      rw [hsw 9 (by decide) k hk_lt]
      simp only [show (9 : ℕ) ≠ 1 by decide, show (9 : ℕ) ≠ 6 by decide, show (9 : ℕ) ≠ 0 by decide,
        false_and, ↓reduceIte, hq4_non5 9 (by decide) (by decide) k hk_lt, hq1_at 9 (by decide) k hk_lt]
  · have hi_ge : 10 * D.labW ≤ i.val := by omega
    have hnw_swap : ∀ g ∈ (fieldSwapRev D.labW 0 1 (by omega) (by omega) (by decide) ++
        swapRev (wireIn D 1 0 (by omega) (by omega)) (wireIn D 6 0 (by omega) (by omega))
          (wireIn_ne D (Or.inl (by decide))) ++
        fieldSwapRev D.labW 2 4 (by omega) (by omega) (by decide)), g.writes ≠ i := by
      intro g hg heq
      have hne_lt : ∀ (f' k' : ℕ), f' < 10 → k' < D.labW → f' * D.labW + k' ≠ i.val := by
        intro f' k' hf' hk'
        have : f' * D.labW + k' < 10 * D.labW := by nlinarith
        omega
      have hnw_fsw : ∀ (f1 f2 : ℕ) (hf1 : f1 < 10) (hf2 : f2 < 10) h1 h2 hne
          (g' : RevGate (W_in D)), g' ∈ fieldSwapRev D.labW f1 f2 h1 h2 hne → g'.writes ≠ i := by
        intro f1 f2 hf1 hf2 h1 h2 hne g' hg' heq'
        simp only [fieldSwapRev, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hg'
        rcases hg' with ⟨k', hk', hg'⟩
        rw [List.mem_range] at hk'
        simp only [swapRev, List.mem_cons, List.not_mem_nil, or_false] at hg'
        rcases hg' with rfl | rfl | rfl <;>
          simp only [RevGate.writes] at heq' <;>
          exact hne_lt _ k' (by first | exact hf1 | exact hf2) hk' (congrArg Fin.val heq')
      simp only [List.mem_append] at hg
      rcases hg with (hg | hg) | hg
      · exact hnw_fsw 0 1 (by omega) (by omega) _ _ _ g hg heq
      · simp only [swapRev, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;>
          simp only [RevGate.writes, wireIn] at heq <;>
          exact hne_lt _ 0 (by omega) (by omega) (congrArg Fin.val heq)
      · exact hnw_fsw 2 4 (by omega) (by omega) _ _ _ g hg heq
    have hlhs : evalRev (fieldSwapRev D.labW 2 4 (by omega) (by omega) (by decide))
        (evalRev (swapRev (wireIn D 1 0 (by omega) (by omega)) (wireIn D 6 0 (by omega) (by omega))
          (wireIn_ne D (Or.inl (by decide))))
          (evalRev (fieldSwapRev D.labW 0 1 (by omega) (by omega) (by decide)) q4)) i = false := by
      have h1 := evalRev_eq_of_notin_writes (fieldSwapRev D.labW 2 4 (by omega) (by omega) (by decide))
        (evalRev (swapRev (wireIn D 1 0 (by omega) (by omega))
          (wireIn D 6 0 (by omega) (by omega)) (wireIn_ne D (Or.inl (by decide))))
          (evalRev (fieldSwapRev D.labW 0 1 (by omega) (by omega) (by decide)) q4)) i
        (fun g hg => hnw_swap g (by simp only [List.mem_append]; right; exact hg))
      have h2 := evalRev_eq_of_notin_writes (swapRev (wireIn D 1 0 (by omega) (by omega))
        (wireIn D 6 0 (by omega) (by omega)) (wireIn_ne D (Or.inl (by decide))))
        (evalRev (fieldSwapRev D.labW 0 1 (by omega) (by omega) (by decide)) q4) i
        (fun g hg => hnw_swap g (by simp only [List.mem_append]; left; right; exact hg))
      have h3 := evalRev_eq_of_notin_writes (fieldSwapRev D.labW 0 1 (by omega) (by omega) (by decide))
        q4 i (fun g hg => hnw_swap g (by simp only [List.mem_append]; left; left; exact hg))
      rw [h1, h2, h3, hq4_S i (by omega), hq1_ge i hi_ge]
    rw [hlhs]
    symm
    by_cases hlt_g : i.val < 1 * D.labW + (D.r + 1) * D.labW
    · simp only [padTo, dif_pos hlt_g, FieldData.gammaInCode, hxin]
      have h1le : 1 * D.labW ≤ i.val := by omega
      have hsub_lt : i.val - 1 * D.labW < (D.r + 1) * D.labW := by omega
      have hnat : (⟨i.val, hlt_g⟩ : Fin (1 * D.labW + (D.r + 1) * D.labW)) =
          Fin.natAdd (1 * D.labW) ⟨i.val - 1 * D.labW, hsub_lt⟩ := by
        ext; simp; omega
      rw [hnat, append_natAdd]
      set j := i.val - 1 * D.labW
      set fj := j / D.labW
      set kj := j % D.labW
      have hfj_ge : 9 ≤ fj := by
        have : 9 * D.labW ≤ j := by omega
        exact (Nat.le_div_iff_mul_le hL).mpr (by simpa [Nat.mul_comm] using this)
      have hfj_lt : fj < D.r + 1 := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hsub_lt)
      have hkj_lt : kj < D.labW := Nat.mod_lt _ hL
      have hj_eq : (⟨j, hsub_lt⟩ : Fin ((D.r + 1) * D.labW)) =
          ⟨fj * D.labW + kj, by nlinarith⟩ := Fin.ext (by
        dsimp [fj, kj]; rw [Nat.mul_comm (j / D.labW) D.labW, Nat.div_add_mod])
      rw [hj_eq]
      unfold FieldData.tagCode FieldData.xEmb
      cases ω
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [packNat_field hL _ ⟨fj, hfj_lt⟩ kj hkj_lt]
        simp [FieldData.digit]
      · simp only [↓reduceIte]
        cases κ with
        | inl ab =>
          simp only
          rw [packNat_field hL _ ⟨fj, hfj_lt⟩ kj hkj_lt]
          simp [show fj ≠ 0 by omega, show fj ≠ 1 by omega]
        | inr _ =>
          simp only [ValidIn, ↓reduceIte] at hv; rcases hv with ⟨ab, hκ, _⟩; cases hκ
    · simp only [padTo, dif_neg hlt_g]

lemma act_hardInCirc (D : FieldData) (hq : 2 < D.q) (x : InRegHard D) :
    act (circUnitary (hardInCirc D)) (ket (padTo (W_in D) (inCodeA D x.1))) =
      ket (padTo (W_in D) (D.gammaInCode (hardInMap D x))) := by
  haveI : NeZero (D.q - 1) := ⟨by omega⟩
  have h4 := four_le_labW D hq
  have hL : 0 < D.labW := by omega
  have hpow := q_sq_le_two_pow_labW D
  have hq3 : 3 ≤ D.q := hq
  have hq_sq : D.q - 1 < D.q ^ 2 := by
    have : 3 * D.q ≤ D.q * D.q := Nat.mul_le_mul_right D.q hq3
    rw [sq]; omega
  have hlab_lt : ∀ α : D.Lab, α.val < 2 ^ D.labW := fun α =>
    lt_of_lt_of_le (lt_trans (ZMod.val_lt α) hq_sq) hpow
  have hN_lt : D.q - 1 < 2 ^ D.labW := lt_of_lt_of_le hq_sq hpow
  obtain ⟨γ, κ, ω, hv, hx_eq, hf_eq, _⟩ := validIn_hard_eq D x
  have h10le : 10 * D.labW ≤ W_in D := le_max_left _ _
  rw [hardInCirc, dif_pos h4, circUnitary_compileRev, act_permMat]
  apply congrArg ket
  have ha_lt : (if ω then hardInAVal κ else 0) < 2 ^ D.labW := by
    cases ω
    · simp
    · cases κ with
      | inl ab => simpa [hardInAVal] using hlab_lt ab.1
      | inr _ => simp [hardInAVal]
  have hsub_val : (if ω then hardInBVal κ else 0) = if ω then ((γ.val + 2 ^ D.labW - hardInAVal κ) % 2 ^ D.labW +
      (if γ.val < hardInAVal κ then D.q - 1 else 0)) % 2 ^ D.labW else 0 := by
    cases ω with
    | false => rfl
    | true =>
      simp only [ValidIn, ↓reduceIte] at hv
      rcases hv with ⟨ab, rfl, hsum, _⟩
      dsimp only [hardInBVal, hardInAVal]
      have hab_eq : ab.2 = γ - ab.1 := eq_sub_iff_add_eq'.mpr hsum
      have h1 : ab.1.val < D.q - 1 := ZMod.val_lt ab.1
      have h2 : γ.val < D.q - 1 := ZMod.val_lt γ
      have hsub_mod : (γ - ab.1 : D.Lab).val =
          if γ.val < ab.1.val then D.q - 1 + γ.val - ab.1.val else γ.val - ab.1.val := by
        have hval : (γ - ab.1 : D.Lab).val = (γ.val + (D.q - 1 - ab.1.val)) % (D.q - 1) := by
          rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val]
          have hne0 : (γ.val + 0) % (D.q - 1) = (γ.val + (D.q - 1 - 0)) % (D.q - 1) := by
            simp [Nat.add_mod_right]
          by_cases hz : ab.1 = 0
          · have hzv : ab.1.val = 0 := by rw [hz]; exact ZMod.val_zero
            simp [hz, hzv]
          · simp [hz]
        rw [hval]
        split_ifs with hlt
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have heq : γ.val + (D.q - 1 - ab.1.val) = (D.q - 1) + (γ.val - ab.1.val) := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hab_eq, hsub_mod]
      simp only [↓reduceIte]
      split_ifs with hlt
      · have hmod1 : (γ.val + 2 ^ D.labW - ab.1.val) % 2 ^ D.labW = γ.val + 2 ^ D.labW - ab.1.val := by
          rw [Nat.mod_eq_of_lt (by omega)]
        rw [hmod1]
        simp only [hlt, ↓reduceIte]
        have hmod2 : (γ.val + 2 ^ D.labW - ab.1.val + (D.q - 1)) =
            2 ^ D.labW + (D.q - 1 + γ.val - ab.1.val) := by omega
        rw [hmod2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · have hmod1 : (γ.val + 2 ^ D.labW - ab.1.val) % 2 ^ D.labW = γ.val - ab.1.val := by
          have heq : γ.val + 2 ^ D.labW - ab.1.val = 2 ^ D.labW + (γ.val - ab.1.val) := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod1]
        simp only [hlt, ↓reduceIte, add_zero]
        exact (Nat.mod_eq_of_lt (by omega)).symm
  set q0 : Qubits (W_in D) := padTo (W_in D) (inCodeA D x.1)
  obtain ⟨hq1_at, hq1_ge⟩ := act_hardInCirc_s1 D hq x γ κ ω hv hx_eq hf_eq
  set q1 := evalRev (hardInS1 D h4) q0
  obtain ⟨hq4_S, hq4_5⟩ :=
    act_hardInCirc_mid D hq h4 q1 γ ω (hardInAVal κ) (hardInBVal κ) h10le hlab_lt hN_lt ha_lt hsub_val hq1_at
  set mid := subModComputeRev D h4 ++
    fieldCopyRev D.labW 7 5 (by nlinarith) (by nlinarith) (by decide) ++
    (subModComputeRev D h4).reverse
  set q4 := evalRev mid q1
  have hhard_decomp : hardInRev D h4 =
      hardInS1 D h4 ++ mid ++
        fieldSwapRev D.labW 0 1 (by omega) (by omega) (by decide) ++
        swapRev (wireIn D 1 0 (by omega) (by omega)) (wireIn D 6 0 (by omega) (by omega))
          (wireIn_ne D (Or.inl (by decide))) ++
        fieldSwapRev D.labW 2 4 (by omega) (by omega) (by decide) := by
    simp only [hardInRev, hardInS1, mid, List.append_assoc]
  rw [hhard_decomp]
  simp only [evalRev_append]
  exact act_hardInCirc_tail D hq x γ κ ω hv hx_eq q1 q4 hq1_at hq1_ge hq4_S hq4_5

/-! ### Section 5: Polynomial-time TM2 compiler and main theorem -/

lemma natBits_length_le_iff {n k : ℕ} : n.bits.length ≤ k ↔ n < 2 ^ k := by
  induction n using Nat.binaryRec generalizing k with
  | zero => simp
  | bit b n ih =>
    by_cases h0 : n = 0 ∧ b = false
    · rcases h0 with ⟨rfl, rfl⟩; simp [Nat.bit]
    · have hne : n = 0 → b = true := fun hn => by cases hb : b <;> simp_all
      rw [Nat.bits_append_bit n b hne, List.length_cons]
      cases k with
      | zero =>
        simp only [Nat.le_zero_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_iff,
          not_lt, pow_zero]
        cases b
        · simp only [Nat.bit, cond_false]
          exact Nat.pos_of_ne_zero fun hn => h0 ⟨by omega, rfl⟩
        · simp [Nat.bit]
      | succ k =>
        rw [Nat.add_le_add_iff_right, ih, Nat.pow_succ']
        cases b <;> simp [Nat.bit] <;> omega

lemma bits_length_sub_one_eq_clog2 {m : ℕ} (hm : 1 ≤ m) :
    (m - 1).bits.length = Nat.clog 2 m := by
  apply Nat.le_antisymm
  · rw [natBits_length_le_iff]
    have h := (Nat.clog_le_iff_le_pow (by decide) (x := m) (y := Nat.clog 2 m)).mp le_rfl
    omega
  · rw [Nat.clog_le_iff_le_pow (by decide)]
    have h := natBits_length_le_iff.mp (le_refl (m - 1).bits.length)
    omega

lemma testBit_eq_bits_getD (n k : ℕ) : n.testBit k = n.bits[k]?.getD false := by
  induction n using Nat.binaryRec generalizing k with
  | zero => simp
  | bit b n ih =>
    by_cases h0 : n = 0 ∧ b = false
    · rcases h0 with ⟨rfl, rfl⟩; simp [Nat.bit]
    · have hne : n = 0 → b = true := fun hn => by cases hb : b <;> simp_all
      rw [Nat.bits_append_bit n b hne]
      cases k with
      | zero => cases b <;> simp [Nat.bit]
      | succ k =>
        rw [List.getElem?_cons_succ, ← ih k]
        cases b <;> simp only [Nat.testBit_bit_succ]

@[fun_prop] lemma poly_natBits : Automatic.Poly Nat.bits :=
  ⟨BooleanLists.packProgram.recode Nat.bits (fun _ => rfl) (fun _ => rfl)⟩

@[fun_prop] lemma poly_natBits_comp {α : Type} [Automatic.Coding α] {f : α → ℕ} (hf : Automatic.Poly f) :
    Automatic.Poly (fun x => (f x).bits) := by
  rcases hf with ⟨Pf⟩; rcases poly_natBits with ⟨Pb⟩
  exact ⟨(Pf.comp Pb).congr _ (fun _ => rfl)⟩

@[fun_prop] lemma poly_natBodd : Automatic.Poly Nat.bodd := ⟨PolyProgram.natOdd⟩

@[fun_prop] lemma poly_natBodd_comp {α : Type} [Automatic.Coding α] {f : α → ℕ} (hf : Automatic.Poly f) :
    Automatic.Poly (fun x => (f x).bodd) := by
  rcases hf with ⟨Pf⟩
  exact ⟨(Pf.comp PolyProgram.natOdd).congr _ (fun _ => rfl)⟩

@[fun_prop] lemma poly_listReverse {α : Type} [Automatic.Coding α] [Inhabited α] :
    Automatic.Poly (List.reverse : List α → List α) :=
  ⟨PolyProgram.listReverse Automatic.enc default⟩

@[fun_prop] lemma poly_listReverse_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β] [Inhabited β]
    {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => (l x).reverse) := by
  rcases hl with ⟨Pl⟩
  exact ⟨(Pl.comp (PolyProgram.listReverse Automatic.enc default)).congr _ (fun _ => rfl)⟩

@[fun_prop] lemma poly_list_indices_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β] [Inhabited β]
    {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => List.range (l x).length) := by
  rcases hl with ⟨Pl⟩
  rcases (Automatic.Poly.list_indices : Automatic.Poly fun xs : List β => List.range xs.length) with ⟨Pi⟩
  exact ⟨(Pl.comp Pi).congr _ (fun _ => rfl)⟩

def decodeBits (bs : List Bool) : ℕ :=
  bs.reverse.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

@[fun_prop] lemma poly_decodeBits : Automatic.Poly decodeBits := by
  have hstep : Automatic.Poly (fun p : ℕ × Bool => 2 * p.1 + if p.2 then 1 else 0) := by fun_prop
  have hfold : Automatic.Poly
      (fun x : List Bool × ℕ => List.foldl (fun acc b => 2 * acc + if b then 1 else 0) x.2 x.1) := by
    rcases hstep with ⟨Ps⟩
    refine ⟨PolyProgram.listFoldLinear Ps false 1 fun b a => ?_⟩
    have hstep_le : (2 * b + if a then 1 else 0).bits.length ≤ b.bits.length + 1 := by
      rw [natBits_length_le_iff, Nat.pow_succ']
      have hb0 := natBits_length_le_iff.mp (le_refl b.bits.length)
      cases a <;> simp <;> omega
    exact hstep_le.trans (by
      change _ ≤ b.bits.length + 1 * (2 * (encodeBool a).length + 1)
      omega)
  have hrev : Automatic.Poly (fun bs : List Bool => bs.reverse) := by fun_prop
  have h0 : Automatic.Poly (fun _ : List Bool => (0 : ℕ)) := by fun_prop
  rcases hrev with ⟨Prev⟩; rcases h0 with ⟨P0⟩; rcases hfold with ⟨Pfold⟩
  exact ⟨((Prev.fanout P0).comp Pfold).congr _ (fun _ => rfl)⟩

@[fun_prop] lemma poly_decodeBits_comp {α : Type} [Automatic.Coding α] {bs : α → List Bool} (hbs : Automatic.Poly bs) :
    Automatic.Poly (fun x => decodeBits (bs x)) := by
  rcases hbs with ⟨Pbs⟩; rcases poly_decodeBits with ⟨Pd⟩
  exact ⟨(Pbs.comp Pd).congr _ (fun _ => rfl)⟩

lemma decodeBits_bits (n : ℕ) : decodeBits n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    by_cases h0 : n = 0 ∧ b = false
    · rcases h0 with ⟨rfl, rfl⟩; simp [Nat.bit, decodeBits]
    · have hne : n = 0 → b = true := fun hn => by cases hb : b <;> simp_all [h0]
      simp only [decodeBits, Nat.bits_append_bit n b hne, List.reverse_cons, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      change 2 * decodeBits n.bits + (if b then 1 else 0) = Nat.bit b n
      rw [ih]; cases b <;> simp [Nat.bit]

def prodList (as : List ℕ) : ℕ := as.foldl (· * ·) 1

lemma natBits_mul_length_le (x y : ℕ) :
    (x * y).bits.length ≤ x.bits.length + y.bits.length := by
  rw [natBits_length_le_iff, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (natBits_length_le_iff.mp le_rfl) (natBits_length_le_iff.mp le_rfl)

@[fun_prop] lemma poly_prodList : Automatic.Poly prodList := by
  have hop : Automatic.Poly (fun p : ℕ × ℕ => p.1 * p.2) := by fun_prop
  have hfold : Automatic.Poly (fun x : List ℕ × ℕ => List.foldl (· * ·) x.2 x.1) := by
    rcases hop with ⟨Pop⟩
    refine ⟨PolyProgram.listFoldLinear Pop 0 1 fun b a => ?_⟩
    exact (natBits_mul_length_le b a).trans (by
      change _ ≤ b.bits.length + 1 * (2 * a.bits.length + 1); omega)
  have hid : Automatic.Poly (fun as : List ℕ => as) := by fun_prop
  have h1 : Automatic.Poly (fun _ : List ℕ => (1 : ℕ)) := by fun_prop
  rcases hid with ⟨Pid⟩; rcases h1 with ⟨P1⟩; rcases hfold with ⟨Pfold⟩
  exact ⟨((Pid.fanout P1).comp Pfold).congr _ (fun _ => rfl)⟩

@[fun_prop] lemma poly_prodList_comp {α : Type} [Automatic.Coding α] {as : α → List ℕ} (has : Automatic.Poly as) :
    Automatic.Poly (fun x => prodList (as x)) := by
  rcases has with ⟨Pas⟩; rcases poly_prodList with ⟨Pp⟩
  exact ⟨(Pas.comp Pp).congr _ (fun _ => rfl)⟩

lemma prodList_replicate (n p : ℕ) : prodList (List.replicate n p) = p ^ n := by
  unfold prodList
  have h : ∀ (acc : ℕ), (List.replicate n p).foldl (· * ·) acc = acc * p ^ n := by
    intro acc
    induction n generalizing acc with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.foldl_cons, ih, pow_succ', mul_assoc]
  simpa using h 1

lemma encBin_length (m : ℕ) : (encBin m).length = 2 * m.bits.length + 2 := by
  simp only [encBin, List.length_append, List.length_cons, List.length_nil, List.length_flatMap]
  induction m.bits with
  | nil => simp
  | cons b tl ih => simp; omega

lemma flatMap_pair_length (bs : List Bool) :
    (bs.flatMap (fun β => [true, β])).length = 2 * bs.length := by
  induction bs with | nil => simp | cons _ _ ih => simp; omega

lemma flatMap_pair_getElem_even (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j]'(by rw [flatMap_pair_length]; omega) = true := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons hd tl ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) = (2 * j + 1) + 1 by omega] using ih j (by simpa using hj)

lemma flatMap_pair_getElem_odd (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j + 1]'(by rw [flatMap_pair_length]; omega) = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons hd tl ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 by omega] using ih j (by simpa using hj)

lemma encBin_getElem?_end (m : ℕ) : (encBin m)[2 * m.bits.length]? = some false := by
  simp only [encBin]
  rw [List.getElem?_append_right (by rw [flatMap_pair_length]), flatMap_pair_length, Nat.sub_self]
  rfl

lemma encBin_getElem?_even {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j]? = some true := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega)]
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact congrArg some (flatMap_pair_getElem_even m.bits j hj)

lemma encBin_getElem?_odd {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j + 1]? = some m.bits[j] := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega)]
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact congrArg some (flatMap_pair_getElem_odd m.bits j hj)

def binEndAfter (xs : List Bool) (start : ℕ) : ℕ :=
  ((List.range xs.length).filter (fun i => decide (start ≤ i) && !Nat.bodd i && !xs[i]?.getD false)).head?.getD 0

@[fun_prop] lemma poly_binEndAfter_pair : Automatic.Poly (fun p : List Bool × ℕ => binEndAfter p.1 p.2) := by
  unfold binEndAfter; fun_prop

@[fun_prop] lemma poly_binEndAfter_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => binEndAfter (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_binEndAfter_pair with ⟨Pb⟩
  exact ⟨((Pxs.fanout Ps).comp Pb).congr _ (fun _ => rfl)⟩

def parseBinFrom (xs : List Bool) (start : ℕ) : ℕ :=
  decodeBits
    (((List.range xs.length).filter
      (fun i => decide (start ≤ i) && decide (i < binEndAfter xs start) && Nat.bodd i)).map
      (fun i => xs[i]?.getD false))

@[fun_prop] lemma poly_parseBinFrom_pair : Automatic.Poly (fun p : List Bool × ℕ => parseBinFrom p.1 p.2) := by
  unfold parseBinFrom; fun_prop

@[fun_prop] lemma poly_parseBinFrom_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => parseBinFrom (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_parseBinFrom_pair with ⟨Pp⟩
  exact ⟨((Pxs.fanout Ps).comp Pp).congr _ (fun _ => rfl)⟩

lemma head?_filter_range {N E : ℕ} (p : ℕ → Bool) (hEN : E < N)
    (hpre : ∀ i < E, p i = false) (hpE : p E = true) :
    ((List.range N).filter p).head?.getD 0 = E := by
  obtain ⟨d, hN⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hEN)
  have hr : List.range N = List.range E ++ E :: (List.range d).map (fun t => E + 1 + t) := by
    rw [hN, List.range_add, List.range_succ]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hr, List.filter_append]
  have hnil : (List.range E).filter p = [] :=
    List.filter_eq_nil_iff.mpr fun i hi => by rw [List.mem_range] at hi; simp [hpre i hi]
  rw [hnil, List.nil_append, List.filter_cons, hpE]
  rfl

lemma binEndAfter_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    binEndAfter (pre ++ encBin m ++ suf) pre.length = pre.length + 2 * m.bits.length := by
  rcases heven with ⟨s, hs⟩
  unfold binEndAfter
  have hlen : pre.length + 2 * m.bits.length < (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, encBin_length]; omega
  refine head?_filter_range _ hlen ?_ ?_
  · intro i hi
    by_cases hsi : i < pre.length
    · simp [show ¬ (pre.length ≤ i) by omega]
    · have him : i - pre.length < 2 * m.bits.length := by omega
      have hsub_len : i - pre.length < (encBin m).length := by rw [encBin_length]; omega
      by_cases hb : Nat.bodd i
      · simp [hb]
      · have hbi : Nat.bodd (i - pre.length) = false := by
          have hbe : Nat.bodd (2 * s) = false := by simp [Nat.bodd_mul]
          have hieq : i = 2 * s + (i - 2 * s) := by omega
          rw [hs] at *
          have hadd := congrArg Nat.bodd hieq
          rw [Nat.bodd_add, hbe] at hadd
          simp only [Bool.false_xor] at hadd
          rw [← hadd]; simpa using hb
        have heq_two : i - pre.length = 2 * ((i - pre.length) / 2) := by
          have hmod : (i - pre.length) % 2 = 0 := by rw [Nat.mod_two_of_bodd, hbi]; rfl
          omega
        have hj : (i - pre.length) / 2 < m.bits.length := by omega
        have hget : (pre ++ encBin m ++ suf)[i]? = some true := by
          rw [List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_left hsub_len, heq_two]
          exact encBin_getElem?_even hj
        rw [hget]; simp
  · have hsub_len : 2 * m.bits.length < (encBin m).length := by rw [encBin_length]; omega
    have hb : Nat.bodd (pre.length + 2 * m.bits.length) = false := by
      rw [hs, ← Nat.mul_add, Nat.bodd_mul]; simp
    have hget : (pre ++ encBin m ++ suf)[pre.length + 2 * m.bits.length]? = some false := by
      rw [List.append_assoc, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left, List.getElem?_append_left hsub_len]
      exact encBin_getElem?_end m
    rw [hget]; simp [hb]

lemma filter_range_odd_between (N s k : ℕ) (hN : 2 * s + 2 * k ≤ N) :
    (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) =
      (List.range k).map (fun j => 2 * s + 2 * j + 1) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, List.range_zero, List.map_nil]
    apply List.filter_eq_nil_iff.mpr; intro i _; simp
  | succ k ih =>
    have hk : 2 * s + 2 * k + 1 < N := by omega
    have hr : (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
        (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) ++
          [2 * s + 2 * k + 1] := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
      have hsplit : List.range N = List.range (2 * s + 2 * k) ++
          [2 * s + 2 * k, 2 * s + 2 * k + 1] ++ (List.range d).map (fun t => 2 * s + 2 * k + 2 + t) := by
        rw [hd, List.range_add, List.range_succ, List.range_succ]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hsplit]
      have hnil_left1 : (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) := by
        apply List.filter_congr
        intro i hi; rw [List.mem_range] at hi; simp [hi, show i < 2 * s + 2 * (k + 1) by omega]
      have hnil_right0 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hnil_right1 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hmid0 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] := by
        simp [show ¬ (2 * s + 2 * k + 1 < 2 * s + 2 * k) by omega]
      have hb_even : Nat.bodd (2 * s + 2 * k) = false := by
        rw [← Nat.mul_add, Nat.bodd_mul]; simp
      have hb_odd : Nat.bodd (2 * s + 2 * k + 1) = true := by
        rw [Nat.bodd_add, hb_even]; decide
      have hmid1 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          [2 * s + 2 * k + 1] := by
        simp [hb_even, hb_odd, show 2 * s ≤ 2 * s + 2 * k + 1 by omega,
          show 2 * s + 2 * k + 1 < 2 * s + 2 * (k + 1) by omega]
      simp only [List.filter_append, hnil_left1, hmid0, hmid1, hnil_right0, hnil_right1, List.append_nil]
    rw [hr, ih (by omega), List.range_succ, List.map_append]; rfl

lemma parseBinFrom_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    parseBinFrom (pre ++ encBin m ++ suf) pre.length = m := by
  rcases heven with ⟨s, hs⟩
  rw [parseBinFrom, binEndAfter_eq pre m suf ⟨s, hs⟩, hs]
  have hN : 2 * s + 2 * m.bits.length ≤ (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, hs, encBin_length]; omega
  rw [filter_range_odd_between _ s m.bits.length hN]
  have hmap : ((List.range m.bits.length).map (fun j => 2 * s + 2 * j + 1)).map
      (fun i => (pre ++ encBin m ++ suf)[i]?.getD false) = m.bits := by
    apply List.ext_getElem
    · simp
    · intro j hj1 _
      simp only [List.length_map, List.length_range] at hj1
      simp only [List.getElem_map, List.getElem_range]
      have hlt_sub : 2 * j + 1 < (encBin m).length := by rw [encBin_length]; omega
      have hget : (pre ++ encBin m ++ suf)[2 * s + 2 * j + 1]? = some m.bits[j] := by
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show 2 * s + 2 * j + 1 - pre.length = 2 * j + 1 by omega,
          List.getElem?_append_left hlt_sub]
        exact encBin_getElem?_odd hj1
      rw [hget, Option.getD_some]
  rw [hmap, decodeBits_bits]

lemma filter_range_lt_eq {N n : ℕ} (hn : n ≤ N) :
    (List.range N).filter (fun i => decide (i < n)) = List.range n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [List.range_add, List.filter_append]
  have h1 : (List.range n).filter (fun i => decide (i < n)) = List.range n :=
    List.filter_eq_self.mpr fun i hi => by rw [List.mem_range] at hi; simp [hi]
  have h2 : ((List.range d).map (n + ·)).filter (fun i => decide (i < n)) = [] :=
    List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp
  rw [h1, h2, List.append_nil]

def pRaw (xs : List Bool) : ℕ := parseBinFrom xs 0
def pEndRaw (xs : List Bool) : ℕ := binEndAfter xs 0
def rRaw (xs : List Bool) : ℕ := parseBinFrom xs (pEndRaw xs + 2)
def qRaw (xs : List Bool) : ℕ :=
  prodList (((List.range xs.length).filter (fun i => decide (i < rRaw xs))).map (fun _ => pRaw xs))
def labWRaw (xs : List Bool) : ℕ :=
  (qRaw xs * qRaw xs - 1).bits.length

@[fun_prop] lemma poly_pRaw : Automatic.Poly pRaw := by unfold pRaw; fun_prop
@[fun_prop] lemma poly_pEndRaw : Automatic.Poly pEndRaw := by unfold pEndRaw; fun_prop
@[fun_prop] lemma poly_rRaw : Automatic.Poly rRaw := by unfold rRaw; fun_prop
@[fun_prop] lemma poly_qRaw : Automatic.Poly qRaw := by unfold qRaw; fun_prop
@[fun_prop] lemma poly_labWRaw : Automatic.Poly labWRaw := by unfold labWRaw; fun_prop

lemma flatMap_encBin_length_ge (l : List ℕ) (f : ℕ → ℕ) :
    2 * l.length ≤ (l.flatMap (fun j => encBin (f j))).length := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, encBin_length]; omega

lemma encData_eq_encBin_p_r (D : FieldData) :
    ∃ suf : List Bool, D.encData = encBin D.p ++ encBin D.r ++ suf := by
  unfold FieldData.encData; simp only [List.append_assoc]; exact ⟨_, rfl⟩

lemma encData_length_ge_r (D : FieldData) : D.r ≤ D.encData.length := by
  unfold FieldData.encData
  have h2 := flatMap_encBin_length_ge (List.range (D.r + 1)) (fun j => (D.f.coeff j).val)
  simp only [List.length_append, List.length_range] at *; omega

lemma pRaw_encData (D : FieldData) (k : ℕ) : pRaw (D.encData ++ encNat k) = D.p := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pRaw
  have h : D.encData ++ encNat k = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]; exact parseBinFrom_eq [] D.p _ ⟨0, rfl⟩

lemma pEndRaw_encData (D : FieldData) (k : ℕ) :
    pEndRaw (D.encData ++ encNat k) = 2 * D.p.bits.length := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pEndRaw
  have h : D.encData ++ encNat k = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]; simpa using binEndAfter_eq [] D.p _ ⟨0, rfl⟩

lemma rRaw_encData (D : FieldData) (k : ℕ) : rRaw (D.encData ++ encNat k) = D.r := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold rRaw; rw [pEndRaw_encData D k]
  have hpre : (encBin D.p).length = 2 * D.p.bits.length + 2 := encBin_length D.p
  have h : D.encData ++ encNat k = encBin D.p ++ encBin D.r ++ (suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h, ← hpre]
  exact parseBinFrom_eq (encBin D.p) D.r _ ⟨D.p.bits.length + 1, by rw [hpre]; omega⟩

lemma qRaw_encData (D : FieldData) (k : ℕ) : qRaw (D.encData ++ encNat k) = D.q := by
  unfold qRaw; rw [rRaw_encData, pRaw_encData]
  have hr : D.r ≤ (D.encData ++ encNat k).length := (encData_length_ge_r D).trans (by simp)
  rw [filter_range_lt_eq hr]
  have hrep : (List.range D.r).map (fun _ => D.p) = List.replicate D.r D.p := by
    apply List.ext_getElem <;> simp
  rw [hrep, prodList_replicate]; rfl

lemma labWRaw_encData (D : FieldData) (k : ℕ) : labWRaw (D.encData ++ encNat k) = D.labW := by
  unfold labWRaw FieldData.labW; rw [qRaw_encData, ← sq]
  have hq : 1 ≤ D.q ^ 2 := by have := D.one_lt_q; nlinarith
  exact bits_length_sub_one_eq_clog2 hq

lemma labW_le_two_encData_sq (D : FieldData) : D.labW ≤ 2 * D.encData.length ^ 2 := by
  have hp : D.p < 2 ^ D.p.bits.length := natBits_length_le_iff.mp le_rfl
  have hq : D.q < 2 ^ (D.p.bits.length * D.r) := by
    change D.p ^ D.r < 2 ^ (D.p.bits.length * D.r); rw [Nat.pow_mul]
    exact Nat.pow_lt_pow_left hp (by have := D.hr; omega)
  have hq2 : D.q ^ 2 < 2 ^ (2 * D.p.bits.length * D.r) := by
    calc D.q ^ 2 = D.q * D.q := sq D.q
      _ < 2 ^ (D.p.bits.length * D.r) * 2 ^ (D.p.bits.length * D.r) := Nat.mul_lt_mul_of_lt_of_lt hq hq
      _ = 2 ^ (2 * D.p.bits.length * D.r) := by rw [← Nat.pow_add]; ring_nf
  have hclog : D.labW ≤ 2 * D.p.bits.length * D.r := by
    unfold FieldData.labW; rw [Nat.clog_le_iff_le_pow (by decide)]; exact le_of_lt hq2
  have hp_len : D.p.bits.length ≤ D.encData.length := by
    obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
    rw [hsuf, List.length_append, List.length_append, encBin_length]; omega
  have hr_len : D.r ≤ D.encData.length := encData_length_ge_r D
  calc D.labW ≤ 2 * D.p.bits.length * D.r := hclog
    _ ≤ 2 * D.encData.length * D.encData.length := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp_len) hr_len
    _ = 2 * D.encData.length ^ 2 := by ring

lemma labW_le_two_log2_q_add_two (D : FieldData) : D.labW ≤ 2 * Nat.log 2 D.q + 2 := by
  unfold FieldData.labW; rw [Nat.clog_le_iff_le_pow (by decide)]
  have hq : D.q < 2 ^ (Nat.log 2 D.q + 1) := Nat.lt_pow_succ_log_self (by decide) D.q
  exact le_of_lt (by
    calc D.q ^ 2 = D.q * D.q := sq D.q
      _ < 2 ^ (Nat.log 2 D.q + 1) * 2 ^ (Nat.log 2 D.q + 1) := Nat.mul_lt_mul_of_lt_of_lt hq hq
      _ = 2 ^ (2 * Nat.log 2 D.q + 2) := by rw [← Nat.pow_add]; ring_nf)

lemma r_le_log2_q (D : FieldData) : D.r ≤ Nat.log 2 D.q := by
  have h2p : 2 ≤ D.p := D.hp.two_le
  have h2r : 2 ^ D.r ≤ D.q := by
    change 2 ^ D.r ≤ D.p ^ D.r
    exact Nat.pow_le_pow_left h2p D.r
  exact (Nat.le_log_iff_pow_le (by decide) (by have := D.one_lt_q; omega)).mpr h2r

def toRawInstr {m : ℕ} : Instr m → ℕ × ℕ × ℕ
  | .h i => (0, i.val, 0)
  | .s i => (1, i.val, 0)
  | .t i => (2, i.val, 0)
  | .x i => (3, i.val, 0)
  | .cnot i j _ => (4, i.val, j.val)

def rawCcx3 : List (ℕ × ℕ × ℕ) := ccx3.map toRawInstr

def rawCcx (a b c : ℕ) : List (ℕ × ℕ × ℕ) :=
  rawCcx3.map (fun g =>
    (g.1,
     if g.2.1 = 0 then a else if g.2.1 = 1 then b else c,
     if g.1 = 4 then (if g.2.2 = 0 then a else if g.2.2 = 1 then b else c) else 0))

@[fun_prop] lemma poly_rawCcx_pair :
    Automatic.Poly (fun p : ℕ × ℕ × ℕ => rawCcx p.1 p.2.1 p.2.2) := by
  unfold rawCcx; fun_prop

def toRawRev {n : ℕ} : RevGate n → ℕ × ℕ × ℕ × ℕ
  | .x i => (0, i.val, 0, 0)
  | .cnot i j _ => (1, i.val, j.val, 0)
  | .ccx i j k _ _ _ => (2, i.val, j.val, k.val)

def compileRawRev (gs : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  gs.flatMap fun g =>
    if g.1 = 0 then [(3, g.2.1, 0)]
    else if g.1 = 1 then [(4, g.2.1, g.2.2.1)]
    else rawCcx g.2.1 g.2.2.1 g.2.2.2

@[fun_prop] lemma poly_compileRawRev : Automatic.Poly compileRawRev := by
  unfold compileRawRev; fun_prop

lemma mapCirc_toRawInstr {n : ℕ} (e : Fin 3 ↪ Fin n) (c : List (Instr 3)) :
    (mapCirc e c).map toRawInstr =
      (c.map toRawInstr).map (fun g =>
        (g.1,
         if g.2.1 = 0 then (e 0).val else if g.2.1 = 1 then (e 1).val else (e 2).val,
         if g.1 = 4 then (if g.2.2 = 0 then (e 0).val else if g.2.2 = 1 then (e 1).val else (e 2).val) else 0)) := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    change toRawInstr (mapInstr e g) :: (mapCirc e gs).map toRawInstr = _ :: _
    rw [ih]; congr 1
    cases g with
    | h i => fin_cases i <;> rfl
    | s i => fin_cases i <;> rfl
    | t i => fin_cases i <;> rfl
    | x i => fin_cases i <;> rfl
    | cnot i j _ => fin_cases i <;> fin_cases j <;> rfl

lemma compileRev_toRaw {n : ℕ} (gs : List (RevGate n)) :
    (compileRev gs).map toRawInstr = compileRawRev (gs.map toRawRev) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [compileRev, List.flatMap_cons, List.map_append, List.map_cons, compileRawRev] at ih ⊢
    rw [ih]
    congr 1
    cases g with
    | x i => rfl
    | cnot i j _ => rfl
    | ccx i j k hij hik hjk =>
      dsimp [RevGate.compile, toRawRev]
      rw [mapCirc_toRawInstr]
      rfl

def fuelVec (xs : List Bool) : List ℕ :=
  (true :: true :: xs).flatMap (fun _ =>
    (true :: true :: xs).flatMap (fun _ =>
      (true :: true :: xs).flatMap (fun _ => List.range 4096)))

def fuelIdx (xs : List Bool) : List ℕ := List.range (fuelVec xs).length
def rangeFuel (fuel : List ℕ) (n : ℕ) : List ℕ := fuel.filter (fun i => decide (i < n))
def encNatFuel (fuel : List ℕ) (n : ℕ) : List Bool := ((rangeFuel fuel n).map (fun _ => true)) ++ [false]
def encRawInstrFuel (fuel : List ℕ) (g : ℕ × ℕ × ℕ) : List Bool :=
  if g.1 = 4 then encNatFuel fuel g.1 ++ encNatFuel fuel g.2.1 ++ encNatFuel fuel g.2.2
  else encNatFuel fuel g.1 ++ encNatFuel fuel g.2.1
def encRawLayerFuel (fuel : List ℕ) (gs : List (ℕ × ℕ × ℕ)) : List Bool :=
  encNatFuel fuel gs.length ++ gs.flatMap (encRawInstrFuel fuel)

@[fun_prop] lemma poly_fuelVec : Automatic.Poly fuelVec := by unfold fuelVec; fun_prop
@[fun_prop] lemma poly_fuelIdx : Automatic.Poly fuelIdx := by unfold fuelIdx; fun_prop
@[fun_prop] lemma poly_rangeFuel : Automatic.Poly (fun p : List ℕ × ℕ => rangeFuel p.1 p.2) := by
  unfold rangeFuel; fun_prop
@[fun_prop] lemma poly_encNatFuel : Automatic.Poly (fun p : List ℕ × ℕ => encNatFuel p.1 p.2) := by
  unfold encNatFuel; fun_prop
@[fun_prop] lemma poly_encRawInstrFuel :
    Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => encRawInstrFuel p.1 p.2) := by
  unfold encRawInstrFuel; fun_prop
@[fun_prop] lemma poly_encRawLayerFuel :
    Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => encRawLayerFuel p.1 p.2) := by
  unfold encRawLayerFuel; fun_prop

lemma polyTime_of_automatic_str {f : Str → Str} (hf : Automatic.Poly f) :
    PolyTimeComputable f := by
  rcases hf with ⟨P⟩
  exact ⟨((BooleanLists.packProgram.comp P).comp BooleanLists.unpackProgram).stock⟩

lemma encNatFuel_eq {F n : ℕ} (hn : n ≤ F) :
    encNatFuel (List.range F) n = encNat n := by
  unfold encNatFuel rangeFuel encNat
  rw [filter_range_lt_eq hn]
  have hrep : (List.range n).map (fun _ => true) = List.replicate n true := by
    apply List.ext_getElem <;> simp
  rw [hrep]

lemma encRawInstrFuel_eq {F m : ℕ} (h4 : 4 ≤ F) (hm : m ≤ F) (g : Instr m) :
    encRawInstrFuel (List.range F) (toRawInstr g) = encInstr g := by
  cases g with
  | h i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 0 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | s i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 1 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | t i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 2 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | x i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 3 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | cnot i j _ =>
    simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 4 ≤ F),
      encNatFuel_eq (by omega : i.val ≤ F), encNatFuel_eq (by omega : j.val ≤ F)]

lemma encRawLayerFuel_eq {F m : ℕ} (h4 : 4 ≤ F) (hm : m ≤ F) (c : List (Instr m)) (hc : c.length ≤ F) :
    encRawLayerFuel (List.range F) (c.map toRawInstr) = encLayer c := by
  unfold encRawLayerFuel encLayer encStr
  simp only [List.length_map]
  rw [encNatFuel_eq hc, List.flatMap_map]
  congr 1
  induction c with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, encRawInstrFuel_eq h4 hm g,
      ih (by simp at hc; omega)]

lemma fuelVec_length_eq (xs : List Bool) :
    (fuelVec xs).length = (xs.length + 2) ^ 3 * 4096 := by
  have h1 : ∀ {α β} (l : List α) (f : α → List β) (k : ℕ),
      (∀ a, (f a).length = k) → (l.flatMap f).length = l.length * k := by
    intro α β l f k hk
    induction l with
    | nil => simp
    | cons a tl ih => simp [hk a, ih]; ring
  unfold fuelVec
  rw [h1 _ _ ((xs.length + 2) ^ 2 * 4096)]
  · simp; ring
  · intro _
    rw [h1 _ _ ((xs.length + 2) * 4096)]
    · simp; ring
    · intro _; rw [h1 _ _ 4096 (fun _ => by simp)]; simp

def rawSwapG (a b : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, a, b, 0), (1, b, a, 0), (1, a, b, 0)]

def rawFieldSwapG (fuel : List ℕ) (L f1 f2 : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (rangeFuel fuel L).flatMap (fun k => rawSwapG (f1 * L + k) (f2 * L + k))

def rawFieldCopyG (fuel : List ℕ) (L f1 f2 : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (rangeFuel fuel L).map (fun k => (1, f1 * L + k, f2 * L + k, 0))

def rawCtrlFieldCopyG (fuel : List ℕ) (L ctrl f1 f2 : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (rangeFuel fuel L).map (fun k => (2, ctrl, f1 * L + k, f2 * L + k))

def rawSubStepG (L k : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  let targ := if k + 1 < L then 2 * L + (k + 1) else 9 * L
  [ (1, L + k, k, 0),
    (1, 4 * L + k, k, 0),
    (1, 2 * L + k, k, 0),
    (0, 9 * L + 1, 0, 0),
    (1, L + k, 9 * L + 1, 0),
    (1, 9 * L + 1, 9 * L + 2, 0),
    (1, 4 * L + k, 9 * L + 2, 0),
    (2, 9 * L + 1, 4 * L + k, targ),
    (2, 2 * L + k, 9 * L + 2, targ),
    (1, 4 * L + k, 9 * L + 2, 0),
    (1, 9 * L + 1, 9 * L + 2, 0),
    (1, L + k, 9 * L + 1, 0),
    (0, 9 * L + 1, 0, 0) ]

def rawSubLoopG (fuel : List ℕ) (L : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (rangeFuel fuel L).flatMap (rawSubStepG L)

def rawLoadNG (fuel : List ℕ) (L N : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  ((rangeFuel fuel L).filter (fun k => N.bits[k]?.getD false)).map (fun k => (1, 9 * L, 3 * L + k, 0))

def rawAddStepG (L k : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  let base : List (ℕ × ℕ × ℕ × ℕ) :=
    [ (2, 6 * L, k, 7 * L + k),
      (2, 6 * L, 3 * L + k, 7 * L + k),
      (2, 6 * L, 8 * L + k, 7 * L + k) ]
  if k + 1 < L then
    base ++
    [ (1, k, 9 * L + 1, 0),
      (1, 3 * L + k, 9 * L + 1, 0),
      (2, k, 3 * L + k, 8 * L + (k + 1)),
      (2, 8 * L + k, 9 * L + 1, 8 * L + (k + 1)),
      (1, 3 * L + k, 9 * L + 1, 0),
      (1, k, 9 * L + 1, 0) ]
  else base

def rawAddLoopG (fuel : List ℕ) (L : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (rangeFuel fuel L).flatMap (rawAddStepG L)

def rawSubModG (fuel : List ℕ) (L N : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  rawSubLoopG fuel L ++ rawLoadNG fuel L N ++ rawAddLoopG fuel L

def rawHardInG (fuel : List ℕ) (L N : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (0, 0, 0, 0), (0, 7 * L, 0, 0) ] ++
  rawFieldCopyG fuel L 1 8 ++
  [ (0, 3 * L, 0, 0), (1, 6 * L, 3 * L, 0), (0, 6 * L, 0, 0) ] ++
  rawCtrlFieldCopyG fuel L (6 * L) 1 4 ++
  [ (0, 6 * L, 0, 0) ] ++
  rawSubModG fuel L N ++
  rawFieldCopyG fuel L 7 5 ++
  (rawSubModG fuel L N).reverse ++
  rawFieldSwapG fuel L 0 1 ++
  rawSwapG (L) (6 * L) ++
  rawFieldSwapG fuel L 2 4

def rawHardOutG (fuel : List ℕ) (L : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  rawFieldSwapG fuel L 3 5 ++
  rawFieldSwapG fuel L 2 4 ++
  rawFieldSwapG fuel L 1 3 ++
  rawFieldSwapG fuel L 0 1 ++
  rawFieldCopyG fuel L 1 7 ++
  [(0, 0, 0, 0), (0, 6 * L, 0, 0)]

@[fun_prop] lemma poly_list_reverse_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β] [Inhabited β]
    {l : α → List β} (hl : Automatic.Poly l) : Automatic.Poly (fun x => (l x).reverse) :=
  Automatic.Poly.comp QMCNumericRuntime.parser_reverse_poly hl
@[fun_prop] lemma poly_rawSwapG : Automatic.Poly (fun p : ℕ × ℕ => rawSwapG p.1 p.2) := by
  unfold rawSwapG; fun_prop
@[fun_prop] lemma poly_rawSwapG_comp {α : Type} [Automatic.Coding α]
    {a b : α → ℕ} (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => rawSwapG (a x) (b x)) :=
  Automatic.Poly.comp (f := fun p : ℕ × ℕ => rawSwapG p.1 p.2) poly_rawSwapG (Automatic.Poly.pair ha hb)
@[fun_prop] lemma poly_rawFieldSwapG :
    Automatic.Poly (fun p : (List ℕ × ℕ) × (ℕ × ℕ) => rawFieldSwapG p.1.1 p.1.2 p.2.1 p.2.2) := by
  unfold rawFieldSwapG; fun_prop
@[fun_prop] lemma poly_rawFieldSwapG_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {L f1 f2 : α → ℕ}
    (hf : Automatic.Poly fuel) (hL : Automatic.Poly L)
    (h1 : Automatic.Poly f1) (h2 : Automatic.Poly f2) :
    Automatic.Poly (fun x => rawFieldSwapG (fuel x) (L x) (f1 x) (f2 x)) :=
  Automatic.Poly.comp (f := fun p : (List ℕ × ℕ) × (ℕ × ℕ) => rawFieldSwapG p.1.1 p.1.2 p.2.1 p.2.2)
    poly_rawFieldSwapG (Automatic.Poly.pair (Automatic.Poly.pair hf hL) (Automatic.Poly.pair h1 h2))
@[fun_prop] lemma poly_rawFieldCopyG :
    Automatic.Poly (fun p : (List ℕ × ℕ) × (ℕ × ℕ) => rawFieldCopyG p.1.1 p.1.2 p.2.1 p.2.2) := by
  unfold rawFieldCopyG; fun_prop
@[fun_prop] lemma poly_rawFieldCopyG_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {L f1 f2 : α → ℕ}
    (hf : Automatic.Poly fuel) (hL : Automatic.Poly L)
    (h1 : Automatic.Poly f1) (h2 : Automatic.Poly f2) :
    Automatic.Poly (fun x => rawFieldCopyG (fuel x) (L x) (f1 x) (f2 x)) :=
  Automatic.Poly.comp (f := fun p : (List ℕ × ℕ) × (ℕ × ℕ) => rawFieldCopyG p.1.1 p.1.2 p.2.1 p.2.2)
    poly_rawFieldCopyG (Automatic.Poly.pair (Automatic.Poly.pair hf hL) (Automatic.Poly.pair h1 h2))
@[fun_prop] lemma poly_rawCtrlFieldCopyG :
    Automatic.Poly (fun p : (List ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      rawCtrlFieldCopyG p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold rawCtrlFieldCopyG; fun_prop
@[fun_prop] lemma poly_rawCtrlFieldCopyG_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {L ctrl f1 f2 : α → ℕ}
    (hf : Automatic.Poly fuel) (hL : Automatic.Poly L)
    (hc : Automatic.Poly ctrl) (h1 : Automatic.Poly f1) (h2 : Automatic.Poly f2) :
    Automatic.Poly (fun x => rawCtrlFieldCopyG (fuel x) (L x) (ctrl x) (f1 x) (f2 x)) :=
  Automatic.Poly.comp (f := fun p : (List ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      rawCtrlFieldCopyG p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
    poly_rawCtrlFieldCopyG
    (Automatic.Poly.pair (Automatic.Poly.pair hf hL) (Automatic.Poly.pair hc (Automatic.Poly.pair h1 h2)))
@[fun_prop] lemma poly_rawSubStepG : Automatic.Poly (fun p : ℕ × ℕ => rawSubStepG p.1 p.2) := by
  unfold rawSubStepG; fun_prop
@[fun_prop] lemma poly_rawSubLoopG : Automatic.Poly (fun p : List ℕ × ℕ => rawSubLoopG p.1 p.2) := by
  unfold rawSubLoopG; fun_prop
@[fun_prop] lemma poly_rawLoadNG :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ => rawLoadNG p.1 p.2.1 p.2.2) := by
  unfold rawLoadNG; fun_prop
@[fun_prop] lemma poly_rawAddStepG : Automatic.Poly (fun p : ℕ × ℕ => rawAddStepG p.1 p.2) := by
  unfold rawAddStepG; fun_prop
@[fun_prop] lemma poly_rawAddLoopG : Automatic.Poly (fun p : List ℕ × ℕ => rawAddLoopG p.1 p.2) := by
  unfold rawAddLoopG; fun_prop
@[fun_prop] lemma poly_rawSubModG :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ => rawSubModG p.1 p.2.1 p.2.2) := by
  unfold rawSubModG; fun_prop
@[fun_prop] lemma poly_rawSubModG_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {L N : α → ℕ}
    (hf : Automatic.Poly fuel) (hL : Automatic.Poly L) (hN : Automatic.Poly N) :
    Automatic.Poly (fun x => rawSubModG (fuel x) (L x) (N x)) :=
  Automatic.Poly.comp (f := fun p : List ℕ × ℕ × ℕ => rawSubModG p.1 p.2.1 p.2.2)
    poly_rawSubModG (Automatic.Poly.pair hf (Automatic.Poly.pair hL hN))
@[fun_prop] lemma poly_rawHardInG :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ => rawHardInG p.1 p.2.1 p.2.2) := by
  unfold rawHardInG; fun_prop
@[fun_prop] lemma poly_rawHardOutG :
    Automatic.Poly (fun p : List ℕ × ℕ => rawHardOutG p.1 p.2) := by
  unfold rawHardOutG; fun_prop

def hardInWiresRaw (xs : List Bool) : ℕ :=
  let L := labWRaw xs
  let w1 := 10 * L
  let w2 := (rRaw xs + 2) * L
  if w1 < w2 then w2 else w1

def hardInBuilder (xs : List Bool) : Str :=
  encNatFuel (fuelIdx xs) (hardInWiresRaw xs) ++
    encRawLayerFuel (fuelIdx xs) (compileRawRev (rawHardInG (fuelIdx xs) (labWRaw xs) (qRaw xs - 1)))

lemma poly_hardInWiresRaw : Automatic.Poly hardInWiresRaw := by
  unfold hardInWiresRaw; fun_prop

lemma poly_hardInBuilder : Automatic.Poly hardInBuilder := by
  rcases poly_fuelIdx with ⟨Pf⟩
  rcases poly_labWRaw with ⟨Pl⟩
  rcases poly_qRaw with ⟨Pq⟩
  rcases poly_hardInWiresRaw with ⟨Phw⟩
  rcases poly_rawHardInG with ⟨Prg⟩
  rcases poly_compileRawRev with ⟨Pcr⟩
  rcases poly_encNatFuel with ⟨Pen⟩
  rcases poly_encRawLayerFuel with ⟨Pel⟩
  rcases (by fun_prop : Automatic.Poly (fun n : ℕ => n - 1)) with ⟨Psub⟩
  rcases (Automatic.Poly.list_append : Automatic.Poly fun p : List Bool × List Bool => p.1 ++ p.2) with ⟨Pap⟩
  have P1 : PolyProgram Automatic.enc Automatic.enc (fun xs => encNatFuel (fuelIdx xs) (hardInWiresRaw xs)) :=
    ((Pf.fanout Phw).comp Pen).congr _ (fun _ => by dsimp only [Function.comp_def])
  have P2 : PolyProgram Automatic.enc Automatic.enc
      (fun xs => encRawLayerFuel (fuelIdx xs)
        (compileRawRev (rawHardInG (fuelIdx xs) (labWRaw xs) (qRaw xs - 1)))) :=
    ((Pf.fanout (((Pf.fanout (Pl.fanout (Pq.comp Psub))).comp Prg).comp Pcr)).comp Pel).congr _
      (fun _ => by dsimp only [Function.comp_def])
  exact ⟨((P1.fanout P2).comp Pap).congr hardInBuilder
    (fun _ => by unfold hardInBuilder; dsimp only [Function.comp_def])⟩

lemma fieldSwapRev_toRaw {W : ℕ} (F L f1 f2 : ℕ) (hL : L ≤ F)
    (h1 : (f1 + 1) * L ≤ W) (h2 : (f2 + 1) * L ≤ W) (hne : f1 ≠ f2) :
    (fieldSwapRev L f1 f2 h1 h2 hne).map toRawRev = rawFieldSwapG (List.range F) L f1 f2 := by
  unfold fieldSwapRev rawFieldSwapG rangeFuel
  rw [filter_range_lt_eq hL]
  have hgen : ∀ (l : List ℕ) (hl : ∀ k ∈ l, k < L),
      ((l.attach.flatMap fun ⟨k, hk⟩ =>
        swapRev (n := W) ⟨f1 * L + k, by have := hl k hk; nlinarith⟩
          ⟨f2 * L + k, by have := hl k hk; nlinarith⟩ (by
            intro heq; have heq' := congrArg Fin.val heq; dsimp only at heq'
            have := hl k hk
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : f1 * L + k < f2 * L := by
                calc f1 * L + k < f1 * L + L := by omega
                  _ = (f1 + 1) * L := by ring
                  _ ≤ f2 * L := Nat.mul_le_mul_right L hlt
              omega
            · have : f2 * L + k < f1 * L := by
                calc f2 * L + k < f2 * L + L := by omega
                  _ = (f2 + 1) * L := by ring
                  _ ≤ f1 * L := Nat.mul_le_mul_right L hgt
              omega)).map toRawRev) =
      l.flatMap (fun k => rawSwapG (f1 * L + k) (f2 * L + k)) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons k tl ih =>
      intro hl
      have htl : ∀ k' ∈ tl, k' < L := fun k' hk' => hl k' (List.mem_cons_of_mem k hk')
      rw [List.attach_cons, List.flatMap_cons, List.flatMap_map]
      dsimp only
      rw [List.map_append]
      simpa [List.flatMap_def, List.map_flatten, List.map_map, swapRev, rawSwapG, toRawRev] using ih htl
  exact hgen (List.range L) (fun k hk => List.mem_range.mp hk)

lemma fieldCopyRev_toRaw {W : ℕ} (F L f1 f2 : ℕ) (hL : L ≤ F)
    (h1 : (f1 + 1) * L ≤ W) (h2 : (f2 + 1) * L ≤ W) (hne : f1 ≠ f2) :
    (fieldCopyRev L f1 f2 h1 h2 hne).map toRawRev = rawFieldCopyG (List.range F) L f1 f2 := by
  unfold fieldCopyRev rawFieldCopyG rangeFuel
  rw [filter_range_lt_eq hL, List.map_map]
  exact attach_map_eq (List.range L) _ (fun k => (1, f1 * L + k, f2 * L + k, 0)) (fun _ _ => rfl)

lemma ctrlFieldCopyRev_toRaw {W : ℕ} (F L ctrl f1 f2 : ℕ) (hL : L ≤ F)
    (hc : ctrl < W) (h1 : (f1 + 1) * L ≤ W) (h2 : (f2 + 1) * L ≤ W)
    (hc1 : ∀ k < L, ctrl ≠ f1 * L + k) (hc2 : ∀ k < L, ctrl ≠ f2 * L + k) (hne : f1 ≠ f2) :
    (ctrlFieldCopyRev L ctrl f1 f2 hc h1 h2 hc1 hc2 hne).map toRawRev =
      rawCtrlFieldCopyG (List.range F) L ctrl f1 f2 := by
  unfold ctrlFieldCopyRev rawCtrlFieldCopyG rangeFuel
  rw [filter_range_lt_eq hL, List.map_map]
  exact attach_map_eq (List.range L) _ (fun k => (2, ctrl, f1 * L + k, f2 * L + k)) (fun _ _ => rfl)

lemma subStepRev_toRaw (D : FieldData) (h4 : 4 ≤ D.labW) (k : ℕ) (hk : k < D.labW) :
    (subStepRev D h4 k hk).map toRawRev = rawSubStepG D.labW k := by
  simp only [subStepRev, rawSubStepG, List.map_cons, List.map_nil, toRawRev, wireIn]
  have h0 : 0 * D.labW + k = k := by ring
  have h1 : 1 * D.labW + k = D.labW + k := by ring
  have h90 : 9 * D.labW + 0 = 9 * D.labW := by ring
  split_ifs with h <;> simp [h0, h1, h90]

lemma subLoopRev_toRaw (D : FieldData) (h4 : 4 ≤ D.labW) (F m : ℕ) (hm : m ≤ D.labW) (hmF : m ≤ F) :
    (subLoopRev D h4 m hm).map toRawRev = (rangeFuel (List.range F) m).flatMap (rawSubStepG D.labW) := by
  unfold rangeFuel; rw [filter_range_lt_eq hmF]
  induction m with
  | zero => simp [subLoopRev]
  | succ m ih =>
    simp only [subLoopRev, List.map_append, List.range_succ, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [ih (by omega) (by omega), subStepRev_toRaw]

lemma loadNRev_toRaw (D : FieldData) (h4 : 4 ≤ D.labW) (F : ℕ) (hLF : D.labW ≤ F) :
    (loadNRev D h4).map toRawRev = rawLoadNG (List.range F) D.labW (D.q - 1) := by
  unfold loadNRev rawLoadNG rangeFuel
  rw [filter_range_lt_eq hLF]
  have hgen : ∀ (l : List ℕ) (hl : ∀ k ∈ l, k < D.labW),
      ((l.attach.flatMap fun ⟨k, hk⟩ =>
        if (D.q - 1).testBit k then
          [RevGate.cnot (wireIn D 9 0 (by omega) (by omega)) (wireIn D 3 k (by omega) (hl k hk))
            (wireIn_ne D (Or.inl (by decide)))]
        else []).map toRawRev) =
      (l.filter (fun k => (D.q - 1).bits[k]?.getD false)).map (fun k => (1, 9 * D.labW, 3 * D.labW + k, 0)) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons k tl ih =>
      intro hl
      have htl : ∀ k' ∈ tl, k' < D.labW := fun k' hk' => hl k' (List.mem_cons_of_mem k hk')
      rw [List.attach_cons, List.flatMap_cons, List.flatMap_map, List.map_append]
      dsimp only
      have htail : List.map toRawRev (List.flatMap (fun x : { x // x ∈ tl } =>
          if (D.q - 1).testBit x.1 then
            [RevGate.cnot (wireIn D 9 0 (by omega) (by omega)) (wireIn D 3 x.1 (by omega) (htl x.1 x.2))
              (wireIn_ne D (Or.inl (by decide)))]
          else []) tl.attach) =
          (tl.filter (fun k => (D.q - 1).bits[k]?.getD false)).map (fun k => (1, 9 * D.labW, 3 * D.labW + k, 0)) :=
        ih htl
      have hhead : ((if (D.q - 1).testBit k then
          [RevGate.cnot (wireIn D 9 0 (by omega) (by omega)) (wireIn D 3 k (by omega) (hl k List.mem_cons_self))
            (wireIn_ne D (Or.inl (by decide)))] else []).map toRawRev) ++
          List.map toRawRev (List.flatMap (fun x : { x // x ∈ tl } =>
            if (D.q - 1).testBit x.1 then
              [RevGate.cnot (wireIn D 9 0 (by omega) (by omega)) (wireIn D 3 x.1 (by omega) (htl x.1 x.2))
                (wireIn_ne D (Or.inl (by decide)))]
            else []) tl.attach) =
          ((k :: tl).filter (fun k => (D.q - 1).bits[k]?.getD false)).map (fun k => (1, 9 * D.labW, 3 * D.labW + k, 0)) := by
        rw [htail, List.filter_cons, ← testBit_eq_bits_getD]
        split_ifs <;> rfl
      simpa [List.flatMap_def, List.map_flatten, List.map_map] using hhead
  exact hgen (List.range D.labW) (fun k hk => List.mem_range.mp hk)

lemma addStepRev_toRaw (D : FieldData) (h4 : 4 ≤ D.labW) (k : ℕ) (hk : k < D.labW) :
    (addStepRev D h4 k hk).map toRawRev = rawAddStepG D.labW k := by
  dsimp only [addStepRev, rawAddStepG]
  split_ifs with h <;>
    simp [List.map_append, List.map_cons, List.map_nil, toRawRev, wireIn]

lemma addLoopRev_toRaw (D : FieldData) (h4 : 4 ≤ D.labW) (F m : ℕ) (hm : m ≤ D.labW) (hmF : m ≤ F) :
    (addLoopRev D h4 m hm).map toRawRev = (rangeFuel (List.range F) m).flatMap (rawAddStepG D.labW) := by
  unfold rangeFuel; rw [filter_range_lt_eq hmF]
  induction m with
  | zero => simp [addLoopRev]
  | succ m ih =>
    simp only [addLoopRev, List.map_append, List.range_succ, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [ih (by omega) (by omega), addStepRev_toRaw]

lemma hardInRev_toRaw (D : FieldData) (h4 : 4 ≤ D.labW) (F : ℕ) (hLF : D.labW ≤ F) :
    (hardInRev D h4).map toRawRev = rawHardInG (List.range F) D.labW (D.q - 1) := by
  unfold hardInRev rawHardInG
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_reverse, toRawRev, wireIn]
  have hsub : (subModComputeRev D h4).map toRawRev = rawSubModG (List.range F) D.labW (D.q - 1) := by
    simp only [subModComputeRev, rawSubModG, List.map_append]
    rw [subLoopRev_toRaw D h4 F D.labW le_rfl hLF, loadNRev_toRaw D h4 F hLF,
      addLoopRev_toRaw D h4 F D.labW le_rfl hLF]
    rfl
  rw [fieldCopyRev_toRaw F D.labW 1 8 hLF,
    ctrlFieldCopyRev_toRaw F D.labW (6 * D.labW) 1 4 hLF,
    hsub,
    fieldCopyRev_toRaw F D.labW 7 5 hLF,
    fieldSwapRev_toRaw F D.labW 0 1 hLF,
    fieldSwapRev_toRaw F D.labW 2 4 hLF]
  simp [swapRev, rawSwapG, toRawRev]

lemma hardInRev_length_le (D : FieldData) (h4 : 4 ≤ D.labW) :
    (hardInRev D h4).length ≤ 64 * D.labW + 12 := by
  have hfs : ∀ (f1 f2 : ℕ) (h1 : (f1 + 1) * D.labW ≤ W_in D) (h2 : (f2 + 1) * D.labW ≤ W_in D) hne,
      (fieldSwapRev D.labW f1 f2 h1 h2 hne).length = 3 * D.labW := by
    intro f1 f2 h1 h2 hne; unfold fieldSwapRev
    have hgen : ∀ (l : List ℕ) (hl : ∀ k ∈ l, k < D.labW),
        (l.attach.flatMap fun ⟨k, hk⟩ => swapRev (n := W_in D) ⟨f1 * D.labW + k, by have := hl k hk; nlinarith⟩
          ⟨f2 * D.labW + k, by have := hl k hk; nlinarith⟩ (by
            intro heq; have heq' := congrArg Fin.val heq; dsimp only at heq'
            have := hl k hk
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : f1 * D.labW + k < f2 * D.labW := by
                calc f1 * D.labW + k < f1 * D.labW + D.labW := by omega
                  _ = (f1 + 1) * D.labW := by ring
                  _ ≤ f2 * D.labW := Nat.mul_le_mul_right D.labW hlt
              omega
            · have : f2 * D.labW + k < f1 * D.labW := by
                calc f2 * D.labW + k < f2 * D.labW + D.labW := by omega
                  _ = (f2 + 1) * D.labW := by ring
                  _ ≤ f1 * D.labW := Nat.mul_le_mul_right D.labW hgt
              omega)).length = 3 * l.length := by
      intro l; induction l with
      | nil => intro _; simp
      | cons k tl ih =>
        intro hl
        rw [List.attach_cons, List.flatMap_cons, List.flatMap_map, List.length_append]
        have htl := ih (fun k' hk' => hl k' (List.mem_cons_of_mem k hk'))
        simp only [List.flatMap_def] at htl ⊢
        rw [htl]
        simp [swapRev]; omega
    simpa [List.length_range] using hgen (List.range D.labW) (fun k hk => List.mem_range.mp hk)
  have hfc : ∀ (f1 f2 : ℕ) (h1 : (f1 + 1) * D.labW ≤ W_in D) (h2 : (f2 + 1) * D.labW ≤ W_in D) hne,
      (fieldCopyRev D.labW f1 f2 h1 h2 hne).length = D.labW := by
    intro f1 f2 h1 h2 hne; unfold fieldCopyRev; simp
  have hcfc : ∀ ctrl f1 f2 (hc : ctrl < W_in D) (h1 : (f1 + 1) * D.labW ≤ W_in D) (h2 : (f2 + 1) * D.labW ≤ W_in D)
      (hc1 : ∀ k < D.labW, ctrl ≠ f1 * D.labW + k) (hc2 : ∀ k < D.labW, ctrl ≠ f2 * D.labW + k) hne,
      (ctrlFieldCopyRev D.labW ctrl f1 f2 hc h1 h2 hc1 hc2 hne).length = D.labW := by
    intro ctrl f1 f2 hc h1 h2 hc1 hc2 hne; unfold ctrlFieldCopyRev; simp
  have hsl : ∀ m hm, (subLoopRev D h4 m hm).length = 13 * m := by
    intro m; induction m with
    | zero => intro _; simp [subLoopRev]
    | succ m ih =>
      intro hm; simp only [subLoopRev, List.length_append, ih (by omega), subStepRev, List.length_cons,
        List.length_nil]; omega
  have hln : (loadNRev D h4).length ≤ D.labW := by
    unfold loadNRev
    have hgen : ∀ (l : List ℕ) (hl : ∀ k ∈ l, k < D.labW),
        (l.attach.flatMap fun ⟨k, hk⟩ =>
          if (D.q - 1).testBit k then
            [RevGate.cnot (wireIn D 9 0 (by omega) (by omega))
              (wireIn D 3 k (by omega) (hl k hk)) (wireIn_ne D (Or.inl (by decide)))]
          else ([] : List (RevGate (W_in D)))).length ≤ l.length := by
      intro l; induction l with
      | nil => intro _; simp
      | cons k tl ih =>
        intro hl
        rw [List.attach_cons, List.flatMap_cons, List.length_append]
        have := ih (fun k' hk' => hl k' (List.mem_cons_of_mem k hk'))
        rw [List.length_flatMap] at this
        rw [List.flatMap_map, List.length_flatMap]
        dsimp only [Function.comp_def] at this ⊢
        simp only [apply_ite List.length, List.length_singleton, List.length_nil] at this ⊢
        simp only [List.length_cons]
        split_ifs <;> omega
    simpa [List.length_range] using hgen (List.range D.labW) (fun k hk => List.mem_range.mp hk)
  have hal : ∀ m hm, (addLoopRev D h4 m hm).length ≤ 9 * m := by
    intro m; induction m with
    | zero => intro _; simp [addLoopRev]
    | succ m ih =>
      intro hm; simp only [addLoopRev, List.length_append]
      have h1 := ih (by omega)
      have h2 : (addStepRev D h4 m (by omega)).length ≤ 9 := by
        unfold addStepRev
        by_cases hlt : m + 1 < D.labW
        · rw [dif_pos hlt]; simp only [List.length_append, List.length_cons, List.length_nil]; norm_num
        · rw [dif_neg hlt]; simp only [List.length_cons, List.length_nil]; norm_num
      omega
  have hsm : (subModComputeRev D h4).length ≤ 23 * D.labW := by
    simp only [subModComputeRev, List.length_append, hsl D.labW le_rfl]
    have := hal D.labW le_rfl
    omega
  simp only [hardInRev, List.length_append, List.length_cons, List.length_nil, List.length_reverse,
    hfc, hcfc, hfs, swapRev]
  omega

lemma hardInBuilder_spec (D : FieldData) (hq : 2 < D.q) (k : ℕ) :
    hardInBuilder (D.encData ++ encNat k) = encNat (W_in D) ++ encLayer (hardInCirc D) := by
  have h4 := four_le_labW D hq
  have hlab : labWRaw (D.encData ++ encNat k) = D.labW := labWRaw_encData D k
  have hq_raw : qRaw (D.encData ++ encNat k) = D.q := qRaw_encData D k
  have hr_raw : rRaw (D.encData ++ encNat k) = D.r := rRaw_encData D k
  set len := (D.encData ++ encNat k).length
  have hr_le : D.r ≤ len := (encData_length_ge_r D).trans (by simp [len])
  have hlab_le : D.labW ≤ 2 * len ^ 2 :=
    (labW_le_two_encData_sq D).trans (by
      have hlen : D.encData.length ≤ len := by simp [len]
      nlinarith)
  set F := (fuelVec (D.encData ++ encNat k)).length
  have hF : F = (len + 2) ^ 3 * 4096 := fuelVec_length_eq (D.encData ++ encNat k)
  have hF_ge : (len + 2) ^ 3 * 4096 ≥ 32768 + 4096 * len ^ 2 + 4096 * len ^ 3 := by
    have : (len + 2) ^ 3 = len ^ 3 + 6 * len ^ 2 + 12 * len + 8 := by ring
    nlinarith
  have hLF : D.labW ≤ F := by omega
  have h4F : 4 ≤ F := by omega
  have hW_eq : hardInWiresRaw (D.encData ++ encNat k) = W_in D := by
    unfold hardInWiresRaw W_in
    rw [hlab, hr_raw]
    simp only [Nat.max_def]
    split_ifs <;> omega
  have hW_le_F : W_in D ≤ F := by
    dsimp [W_in]
    have h1 : 10 * D.labW ≤ 20 * len ^ 2 := by omega
    have h2 : (D.r + 2) * D.labW ≤ (len + 2) * (2 * len ^ 2) := Nat.mul_le_mul (by omega) hlab_le
    have h3 : (len + 2) * (2 * len ^ 2) = 2 * len ^ 3 + 4 * len ^ 2 := by ring
    omega
  have hlen_le : (hardInCirc D).length ≤ F := by
    rw [hardInCirc, dif_pos h4]
    have h1 : (compileRev (hardInRev D h4)).length ≤ 25 * (hardInRev D h4).length := compileRev_length_le _
    have h2 : (hardInRev D h4).length ≤ 64 * D.labW + 12 := hardInRev_length_le D h4
    omega
  have hraw : compileRawRev (rawHardInG (fuelIdx (D.encData ++ encNat k))
      (labWRaw (D.encData ++ encNat k)) (qRaw (D.encData ++ encNat k) - 1)) =
      (hardInCirc D).map toRawInstr := by
    rw [hlab, hq_raw, hardInCirc, dif_pos h4, compileRev_toRaw]
    change compileRawRev (rawHardInG (List.range F) D.labW (D.q - 1)) = _
    rw [← hardInRev_toRaw D h4 F hLF]
  unfold hardInBuilder
  rw [hW_eq, hraw]
  change encNatFuel (List.range F) (W_in D) ++
      encRawLayerFuel (List.range F) ((hardInCirc D).map toRawInstr) = _
  rw [encNatFuel_eq hW_le_F, encRawLayerFuel_eq h4F hW_le_F _ hlen_le]

lemma hardIn_uniform :
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D (x : InRegHard D) => inCodeA D x.1)
      (fun D => D.gammaInCode)
      (fun D => permMat (hardInMap D)) := by
  refine ⟨fun D _ => W_in D, fun D _ => hardInCirc D, hardInBuilder, 15,
    polyTime_of_automatic_str poly_hardInBuilder, ?_, ?_, ?_⟩
  · intro D hq k
    exact hardInBuilder_spec D hq k
  · intro D hq k
    have h4 := four_le_labW D hq
    dsimp only
    rw [hardInCirc, dif_pos h4]
    have hl : (compileRev (hardInRev D h4)).length ≤ 25 * (hardInRev D h4).length := compileRev_length_le _
    have hr := hardInRev_length_le D h4
    have hlab := labW_le_two_log2_q_add_two D
    have hpow : 2 ^ 14 ≤ (Nat.log 2 D.q + k + 2) ^ 14 := Nat.pow_le_pow_left (by omega) 14
    have hlen : (compileRev (hardInRev D h4)).length ≤ 15 * 2 ^ 14 * (Nat.log 2 D.q + k + 2) := by
      norm_num; omega
    calc (compileRev (hardInRev D h4)).length
        ≤ 15 * 2 ^ 14 * (Nat.log 2 D.q + k + 2) := hlen
      _ ≤ 15 * (Nat.log 2 D.q + k + 2) ^ 14 * (Nat.log 2 D.q + k + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15 hpow)
      _ = 15 * (Nat.log 2 D.q + k + 2) ^ 15 := by ring
  · intro D hq k
    have hin : 10 * D.labW ≤ W_in D := le_max_left _ _
    have hout : 1 * D.labW + (D.r + 1) * D.labW ≤ W_in D := by
      rw [show 1 * D.labW + (D.r + 1) * D.labW = (D.r + 2) * D.labW by ring]
      exact le_max_right _ _
    refine ⟨hin, hout, ?_⟩
    apply implements_of_act_ket_perm (f := hardInMap D) (ε := (1 / 2 : ℝ) ^ k)
    · exact fun x => act_hardInCirc D hq x
    · positivity


end GL2QFT_TotalAHardIn_Aux

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA GL2QFT.Supplement.AGammaGates
  QAlgorithms QAlgorithms.Complexity GL2QFT_TotalAHardIn_Aux in
theorem solution :
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D (x : InRegHard D) => inCodeA D x.1)
      (fun D => D.gammaInCode)
      (fun D => permMat fun x : InRegHard D =>
        match x.1.1.1 with
        | .inr γ => (γ, if x.1.1.2.2.1 then (match x.1.1.2.1 with | .inl ab => some ab.1 | .inr _ => none) else none)
        | .inl _ => (0, none)) :=
  hardIn_uniform
