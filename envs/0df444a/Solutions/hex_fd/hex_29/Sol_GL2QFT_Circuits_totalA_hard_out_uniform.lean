-- Prove2me | solution 1 for GL2QFT.Circuits.totalA_hard_out_uniform
-- status  : ACCEPTED   (prove)
-- author  : @dmitry
-- created : 2026-11-29T20:16:10.964369+00:00
-- url     : https://prove2.me/submissions/75ae1910-ea71-44bb-b866-3814a28c7cf2

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

set_option autoImplicit false

noncomputable section

open Classical

namespace GL2QFT_TotalAHardOut_Aux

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


inductive RevGate (n : ℕ) where
  | x (i : Fin n)
  | cnot (i j : Fin n) (hij : i ≠ j)

def RevGate.eval {n : ℕ} : RevGate n → Qubits n → Qubits n
  | .x i, q => Function.update q i (!q i)
  | .cnot i j _, q => Function.update q j (xor (q j) (q i))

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


/-! ### Section 2: Hard-block output routing map and code injectivity -/

def hardOutMap (D : FieldData) (p : D.Lab × D.Irr) : OutRegHard D :=
  ⟨(.inr p.1, p.2, .inr p.1), rfl⟩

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

lemma irrFields_inj (D : FieldData) (hq : 2 < D.q) : Function.Injective D.irrFields := by
  haveI : NeZero (D.q - 1) := ⟨by omega⟩
  have h1_lt_sq : 1 < D.q ^ 2 := by nlinarith
  haveI : NeZero (D.q ^ 2 - 1) := ⟨by omega⟩
  intro μ₁ μ₂ heq
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  cases μ₁ with
  | inl α₁ =>
    cases μ₂ with
    | inl α₂ => exact congrArg Sum.inl (ZMod.val_injective _ (by simpa [FieldData.irrFields] using h1))
    | inr μ₂' =>
      cases μ₂' with
      | inl _ => simp [FieldData.irrFields] at h0
      | inr μ₂'' => cases μ₂'' <;> simp [FieldData.irrFields] at h0
  | inr μ₁' =>
    cases μ₁' with
    | inl α₁ =>
      cases μ₂ with
      | inl _ => simp [FieldData.irrFields] at h0
      | inr μ₂' =>
        cases μ₂' with
        | inl α₂ => exact congrArg (fun a => Sum.inr (Sum.inl a)) (ZMod.val_injective _ (by simpa [FieldData.irrFields] using h1))
        | inr μ₂'' => cases μ₂'' <;> simp [FieldData.irrFields] at h0
    | inr μ₁'' =>
      cases μ₁'' with
      | inl ab₁ =>
        cases μ₂ with
        | inl _ => simp [FieldData.irrFields] at h0
        | inr μ₂' =>
          cases μ₂' with
          | inl _ => simp [FieldData.irrFields] at h0
          | inr μ₂'' =>
            cases μ₂'' with
            | inl ab₂ =>
              have ha := ZMod.val_injective _ (by simpa [FieldData.irrFields] using h1)
              have hb := ZMod.val_injective _ (by simpa [FieldData.irrFields] using h2)
              have hp : ab₁.1 = ab₂.1 := Prod.ext ha hb
              exact congrArg (fun p => Sum.inr (Sum.inr (Sum.inl p))) (Subtype.ext hp)
            | inr _ => simp [FieldData.irrFields] at h0
      | inr k₁ =>
        cases μ₂ with
        | inl _ => simp [FieldData.irrFields] at h0
        | inr μ₂' =>
          cases μ₂' with
          | inl _ => simp [FieldData.irrFields] at h0
          | inr μ₂'' =>
            cases μ₂'' with
            | inl _ => simp [FieldData.irrFields] at h0
            | inr k₂ =>
              have hk := ZMod.val_injective _ (by simpa [FieldData.irrFields] using h1)
              exact congrArg (fun k => Sum.inr (Sum.inr (Sum.inr k))) (Subtype.ext hk)

lemma irrFields_lt (D : FieldData) (hq : 2 < D.q) (μ : D.Irr) (i : Fin 3) :
    D.irrFields μ i < 2 ^ D.labW := by
  haveI : NeZero (D.q - 1) := ⟨by omega⟩
  have h1_lt_sq : 1 < D.q ^ 2 := by nlinarith
  haveI : NeZero (D.q ^ 2 - 1) := ⟨by omega⟩
  have hq_le_sq : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
  have hq_sq_lt : D.q - 1 < D.q ^ 2 := by omega
  have hq2_lt : D.q ^ 2 - 1 < D.q ^ 2 := by omega
  have hpow : D.q ^ 2 ≤ 2 ^ D.labW := q_sq_le_two_pow_labW D
  have hlab_lt : ∀ α : D.Lab, α.val < 2 ^ D.labW := fun α =>
    lt_of_lt_of_le (lt_trans (ZMod.val_lt α) hq_sq_lt) hpow
  have hlab2_lt : ∀ k : D.Lab2, k.val < 2 ^ D.labW := fun k =>
    lt_of_lt_of_le (lt_trans (ZMod.val_lt k) hq2_lt) hpow
  have h4 : 4 ≤ D.labW := four_le_labW D hq
  have h3_lt : 3 < 2 ^ D.labW := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) h4)
  cases μ with
  | inl α => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab_lt _
  | inr μ' =>
    cases μ' with
    | inl α => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab_lt _
    | inr μ'' =>
      cases μ'' with
      | inl ab => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab_lt _
      | inr k => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab2_lt _

lemma gammaIrrCode_inj (D : FieldData) (hq : 2 < D.q) : Function.Injective D.gammaIrrCode := by
  haveI : NeZero (D.q - 1) := ⟨by omega⟩
  have hq_le_sq : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
  have hq_sq_lt : D.q - 1 < D.q ^ 2 := by omega
  have hpow : D.q ^ 2 ≤ 2 ^ D.labW := q_sq_le_two_pow_labW D
  have hlab_lt : ∀ α : D.Lab, α.val < 2 ^ D.labW := fun α =>
    lt_of_lt_of_le (lt_trans (ZMod.val_lt α) hq_sq_lt) hpow
  intro ⟨γ₁, μ₁⟩ ⟨γ₂, μ₂⟩ heq
  have hv := packNat_inj (m := 4) (W := D.labW)
    (fun j => by fin_cases j <;> first | exact hlab_lt γ₁ | exact irrFields_lt D hq μ₁ 0 | exact irrFields_lt D hq μ₁ 1 | exact irrFields_lt D hq μ₁ 2)
    (fun j => by fin_cases j <;> first | exact hlab_lt γ₂ | exact irrFields_lt D hq μ₂ 0 | exact irrFields_lt D hq μ₂ 1 | exact irrFields_lt D hq μ₂ 2)
    heq
  have hγ : γ₁ = γ₂ := ZMod.val_injective _ (congrFun hv 0)
  have hμ : μ₁ = μ₂ := irrFields_inj D hq (funext fun i => by fin_cases i <;> first | exact congrFun hv 1 | exact congrFun hv 2 | exact congrFun hv 3)
  exact Prod.ext hγ hμ

lemma padTo_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (padTo n (m := m)) := by
  intro a b hab
  funext i
  have hi := congrFun hab ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  simpa [padTo, i.isLt] using hi


/-! ### Section 3: Exact reversible output routing (`gammaIrrCode → outCodeA`) -/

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

def hardOutRev (D : FieldData) : List (RevGate (9 * D.labW)) :=
  fieldSwapRev D.labW 3 5 (by omega) (by omega) (by decide) ++
  fieldSwapRev D.labW 2 4 (by omega) (by omega) (by decide) ++
  fieldSwapRev D.labW 1 3 (by omega) (by omega) (by decide) ++
  fieldSwapRev D.labW 0 1 (by omega) (by omega) (by decide) ++
  fieldCopyRev D.labW 1 7 (by omega) (by omega) (by decide) ++
  [RevGate.x ⟨0, by have := two_le_labW D; omega⟩,
   RevGate.x ⟨6 * D.labW, by have := two_le_labW D; omega⟩]

def hardOutCirc (D : FieldData) : List (Instr (9 * D.labW)) :=
  compileRev (hardOutRev D)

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

private lemma evalRev_hardOutSwaps1_at (D : FieldData) (q0 : Qubits (9 * D.labW))
    (f k : ℕ) (hf : f < 9) (hk : k < D.labW) :
    evalRev (fieldSwapRev D.labW 1 3 (by omega) (by omega) (by decide))
      (evalRev (fieldSwapRev D.labW 2 4 (by omega) (by omega) (by decide))
        (evalRev (fieldSwapRev D.labW 3 5 (by omega) (by omega) (by decide)) q0))
      ⟨f * D.labW + k, by nlinarith⟩ =
      if f = 0 then q0 ⟨0 * D.labW + k, by nlinarith⟩
      else if f = 1 then q0 ⟨5 * D.labW + k, by nlinarith⟩
      else if f = 2 then q0 ⟨4 * D.labW + k, by nlinarith⟩
      else if f = 3 then q0 ⟨1 * D.labW + k, by nlinarith⟩
      else if f = 4 then q0 ⟨2 * D.labW + k, by nlinarith⟩
      else if f = 5 then q0 ⟨3 * D.labW + k, by nlinarith⟩
      else q0 ⟨f * D.labW + k, by nlinarith⟩ := by
  set q1 := evalRev (fieldSwapRev D.labW 3 5 (by omega) (by omega) (by decide)) q0
  set q2 := evalRev (fieldSwapRev D.labW 2 4 (by omega) (by omega) (by decide)) q1
  set q3 := evalRev (fieldSwapRev D.labW 1 3 (by omega) (by omega) (by decide)) q2
  have hq1 : ∀ (f' k' : ℕ) (hf' : f' < 9) (hk' : k' < D.labW),
      q1 ⟨f' * D.labW + k', by nlinarith⟩ =
        if f' = 3 then q0 ⟨5 * D.labW + k', by nlinarith⟩
        else if f' = 5 then q0 ⟨3 * D.labW + k', by nlinarith⟩
        else q0 ⟨f' * D.labW + k', by nlinarith⟩ := fun f' k' hf' hk' =>
    evalRev_fieldSwapRev_at D.labW 3 5 (by omega) (by omega) (by decide) q0 f' k' (by nlinarith) hk'
  have hq2 : ∀ (f' k' : ℕ) (hf' : f' < 9) (hk' : k' < D.labW),
      q2 ⟨f' * D.labW + k', by nlinarith⟩ =
        if f' = 2 then q1 ⟨4 * D.labW + k', by nlinarith⟩
        else if f' = 4 then q1 ⟨2 * D.labW + k', by nlinarith⟩
        else q1 ⟨f' * D.labW + k', by nlinarith⟩ := fun f' k' hf' hk' =>
    evalRev_fieldSwapRev_at D.labW 2 4 (by omega) (by omega) (by decide) q1 f' k' (by nlinarith) hk'
  have hq3 : ∀ (f' k' : ℕ) (hf' : f' < 9) (hk' : k' < D.labW),
      q3 ⟨f' * D.labW + k', by nlinarith⟩ =
        if f' = 1 then q2 ⟨3 * D.labW + k', by nlinarith⟩
        else if f' = 3 then q2 ⟨1 * D.labW + k', by nlinarith⟩
        else q2 ⟨f' * D.labW + k', by nlinarith⟩ := fun f' k' hf' hk' =>
    evalRev_fieldSwapRev_at D.labW 1 3 (by omega) (by omega) (by decide) q2 f' k' (by nlinarith) hk'
  change q3 ⟨f * D.labW + k, by nlinarith⟩ = _
  clear_value q1 q2 q3
  have hf_cases : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 ∨ f = 5 ∨ (6 ≤ f ∧ f < 9) := by omega
  rcases hf_cases with rfl | rfl | rfl | rfl | rfl | rfl | ⟨hf6, _⟩
  · rw [if_pos rfl, hq3 0 k (by decide) hk, if_neg (by decide), if_neg (by decide),
      hq2 0 k (by decide) hk, if_neg (by decide), if_neg (by decide),
      hq1 0 k (by decide) hk, if_neg (by decide), if_neg (by decide)]
  · rw [if_neg (by decide), if_pos rfl, hq3 1 k (by decide) hk, if_pos rfl,
      hq2 3 k (by decide) hk, if_neg (by decide), if_neg (by decide),
      hq1 3 k (by decide) hk, if_pos rfl]
  · rw [if_neg (by decide), if_neg (by decide), if_pos rfl,
      hq3 2 k (by decide) hk, if_neg (by decide), if_neg (by decide),
      hq2 2 k (by decide) hk, if_pos rfl,
      hq1 4 k (by decide) hk, if_neg (by decide), if_neg (by decide)]
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
      hq3 3 k (by decide) hk, if_neg (by decide), if_pos rfl,
      hq2 1 k (by decide) hk, if_neg (by decide), if_neg (by decide),
      hq1 1 k (by decide) hk, if_neg (by decide), if_neg (by decide)]
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
      hq3 4 k (by decide) hk, if_neg (by decide), if_neg (by decide),
      hq2 4 k (by decide) hk, if_neg (by decide), if_pos rfl,
      hq1 2 k (by decide) hk, if_neg (by decide), if_neg (by decide)]
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
      hq3 5 k (by decide) hk, if_neg (by decide), if_neg (by decide),
      hq2 5 k (by decide) hk, if_neg (by decide), if_neg (by decide),
      hq1 5 k (by decide) hk, if_neg (by decide), if_pos rfl]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      hq3 f k hf hk, if_neg (by omega), if_neg (by omega),
      hq2 f k hf hk, if_neg (by omega), if_neg (by omega),
      hq1 f k hf hk, if_neg (by omega), if_neg (by omega)]

private lemma evalRev_hardOutSwaps_at (D : FieldData) (q0 : Qubits (9 * D.labW))
    (f k : ℕ) (hf : f < 9) (hk : k < D.labW) :
    evalRev (fieldCopyRev D.labW 1 7 (by omega) (by omega) (by decide))
      (evalRev (fieldSwapRev D.labW 0 1 (by omega) (by omega) (by decide))
        (evalRev (fieldSwapRev D.labW 1 3 (by omega) (by omega) (by decide))
          (evalRev (fieldSwapRev D.labW 2 4 (by omega) (by omega) (by decide))
            (evalRev (fieldSwapRev D.labW 3 5 (by omega) (by omega) (by decide)) q0))))
      ⟨f * D.labW + k, by nlinarith⟩ =
      if f = 0 then q0 ⟨5 * D.labW + k, by nlinarith⟩
      else if f = 1 then q0 ⟨0 * D.labW + k, by nlinarith⟩
      else if f = 2 then q0 ⟨4 * D.labW + k, by nlinarith⟩
      else if f = 3 then q0 ⟨1 * D.labW + k, by nlinarith⟩
      else if f = 4 then q0 ⟨2 * D.labW + k, by nlinarith⟩
      else if f = 5 then q0 ⟨3 * D.labW + k, by nlinarith⟩
      else if f = 6 then q0 ⟨6 * D.labW + k, by nlinarith⟩
      else if f = 7 then xor (q0 ⟨7 * D.labW + k, by nlinarith⟩) (q0 ⟨0 * D.labW + k, by nlinarith⟩)
      else q0 ⟨8 * D.labW + k, by nlinarith⟩ := by
  set q3 := evalRev (fieldSwapRev D.labW 1 3 (by omega) (by omega) (by decide))
    (evalRev (fieldSwapRev D.labW 2 4 (by omega) (by omega) (by decide))
      (evalRev (fieldSwapRev D.labW 3 5 (by omega) (by omega) (by decide)) q0))
  set q4 := evalRev (fieldSwapRev D.labW 0 1 (by omega) (by omega) (by decide)) q3
  set q5 := evalRev (fieldCopyRev D.labW 1 7 (by omega) (by omega) (by decide)) q4
  have hq3 : ∀ (f' k' : ℕ) (hf' : f' < 9) (hk' : k' < D.labW),
      q3 ⟨f' * D.labW + k', by nlinarith⟩ =
        if f' = 0 then q0 ⟨0 * D.labW + k', by nlinarith⟩
        else if f' = 1 then q0 ⟨5 * D.labW + k', by nlinarith⟩
        else if f' = 2 then q0 ⟨4 * D.labW + k', by nlinarith⟩
        else if f' = 3 then q0 ⟨1 * D.labW + k', by nlinarith⟩
        else if f' = 4 then q0 ⟨2 * D.labW + k', by nlinarith⟩
        else if f' = 5 then q0 ⟨3 * D.labW + k', by nlinarith⟩
        else q0 ⟨f' * D.labW + k', by nlinarith⟩ := fun f' k' hf' hk' =>
    evalRev_hardOutSwaps1_at D q0 f' k' hf' hk'
  have hq4 : ∀ (f' k' : ℕ) (hf' : f' < 9) (hk' : k' < D.labW),
      q4 ⟨f' * D.labW + k', by nlinarith⟩ =
        if f' = 0 then q3 ⟨1 * D.labW + k', by nlinarith⟩
        else if f' = 1 then q3 ⟨0 * D.labW + k', by nlinarith⟩
        else q3 ⟨f' * D.labW + k', by nlinarith⟩ := fun f' k' hf' hk' =>
    evalRev_fieldSwapRev_at D.labW 0 1 (by omega) (by omega) (by decide) q3 f' k' (by nlinarith) hk'
  have hq5 : ∀ (f' k' : ℕ) (hf' : f' < 9) (hk' : k' < D.labW),
      q5 ⟨f' * D.labW + k', by nlinarith⟩ =
        if f' = 7 then xor (q4 ⟨f' * D.labW + k', by nlinarith⟩) (q4 ⟨1 * D.labW + k', by nlinarith⟩)
        else q4 ⟨f' * D.labW + k', by nlinarith⟩ := fun f' k' hf' hk' =>
    evalRev_fieldCopyRev_at D.labW 1 7 (by omega) (by omega) (by decide) q4 f' k' (by nlinarith) hk'
  change q5 ⟨f * D.labW + k, by nlinarith⟩ = _
  clear_value q3 q4 q5
  have hf_cases : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 ∨ f = 5 ∨ f = 6 ∨ f = 7 ∨ f = 8 := by omega
  rcases hf_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [if_pos rfl, hq5 0 k (by decide) hk, if_neg (by decide),
      hq4 0 k (by decide) hk, if_pos rfl, hq3 1 k (by decide) hk, if_neg (by decide), if_pos rfl]
  · rw [if_neg (by decide), if_pos rfl, hq5 1 k (by decide) hk, if_neg (by decide),
      hq4 1 k (by decide) hk, if_neg (by decide), if_pos rfl, hq3 0 k (by decide) hk, if_pos rfl]
  · rw [if_neg (by decide), if_neg (by decide), if_pos rfl, hq5 2 k (by decide) hk, if_neg (by decide),
      hq4 2 k (by decide) hk, if_neg (by decide), if_neg (by decide), hq3 2 k (by decide) hk,
      if_neg (by decide), if_neg (by decide), if_pos rfl]
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl, hq5 3 k (by decide) hk, if_neg (by decide),
      hq4 3 k (by decide) hk, if_neg (by decide), if_neg (by decide), hq3 3 k (by decide) hk,
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
      hq5 4 k (by decide) hk, if_neg (by decide),
      hq4 4 k (by decide) hk, if_neg (by decide), if_neg (by decide), hq3 4 k (by decide) hk,
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
      hq5 5 k (by decide) hk, if_neg (by decide),
      hq4 5 k (by decide) hk, if_neg (by decide), if_neg (by decide), hq3 5 k (by decide) hk,
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_pos rfl,
      hq5 6 k (by decide) hk, if_neg (by decide),
      hq4 6 k (by decide) hk, if_neg (by decide), if_neg (by decide), hq3 6 k (by decide) hk,
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
      hq5 7 k (by decide) hk, if_pos rfl,
      hq4 7 k (by decide) hk, if_neg (by decide), if_neg (by decide), hq3 7 k (by decide) hk,
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      hq4 1 k (by decide) hk, if_neg (by decide), if_pos rfl, hq3 0 k (by decide) hk, if_pos rfl]
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      hq5 8 k (by decide) hk, if_neg (by decide),
      hq4 8 k (by decide) hk, if_neg (by decide), if_neg (by decide), hq3 8 k (by decide) hk,
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]

private lemma evalRev_hardOutRev_at (D : FieldData) (hL : 0 < D.labW) (q0 : Qubits (9 * D.labW))
    (f k : ℕ) (hf : f < 9) (hk : k < D.labW) :
    evalRev (hardOutRev D) q0 ⟨f * D.labW + k, by nlinarith⟩ =
      if f = 0 then (if k = 0 then !(q0 ⟨5 * D.labW + k, by nlinarith⟩) else q0 ⟨5 * D.labW + k, by nlinarith⟩)
      else if f = 1 then q0 ⟨0 * D.labW + k, by nlinarith⟩
      else if f = 2 then q0 ⟨4 * D.labW + k, by nlinarith⟩
      else if f = 3 then q0 ⟨1 * D.labW + k, by nlinarith⟩
      else if f = 4 then q0 ⟨2 * D.labW + k, by nlinarith⟩
      else if f = 5 then q0 ⟨3 * D.labW + k, by nlinarith⟩
      else if f = 6 then (if k = 0 then !(q0 ⟨6 * D.labW + k, by nlinarith⟩) else q0 ⟨6 * D.labW + k, by nlinarith⟩)
      else if f = 7 then xor (q0 ⟨7 * D.labW + k, by nlinarith⟩) (q0 ⟨0 * D.labW + k, by nlinarith⟩)
      else q0 ⟨8 * D.labW + k, by nlinarith⟩ := by
  unfold hardOutRev
  simp only [evalRev_append, evalRev_cons, evalRev_nil, RevGate.eval]
  set q5 := evalRev (fieldCopyRev D.labW 1 7 (by omega) (by omega) (by decide))
    (evalRev (fieldSwapRev D.labW 0 1 (by omega) (by omega) (by decide))
      (evalRev (fieldSwapRev D.labW 1 3 (by omega) (by omega) (by decide))
        (evalRev (fieldSwapRev D.labW 2 4 (by omega) (by omega) (by decide))
          (evalRev (fieldSwapRev D.labW 3 5 (by omega) (by omega) (by decide)) q0))))
  have hq5 : ∀ (f' k' : ℕ) (hf' : f' < 9) (hk' : k' < D.labW),
      q5 ⟨f' * D.labW + k', by nlinarith⟩ =
        if f' = 0 then q0 ⟨5 * D.labW + k', by nlinarith⟩
        else if f' = 1 then q0 ⟨0 * D.labW + k', by nlinarith⟩
        else if f' = 2 then q0 ⟨4 * D.labW + k', by nlinarith⟩
        else if f' = 3 then q0 ⟨1 * D.labW + k', by nlinarith⟩
        else if f' = 4 then q0 ⟨2 * D.labW + k', by nlinarith⟩
        else if f' = 5 then q0 ⟨3 * D.labW + k', by nlinarith⟩
        else if f' = 6 then q0 ⟨6 * D.labW + k', by nlinarith⟩
        else if f' = 7 then xor (q0 ⟨7 * D.labW + k', by nlinarith⟩) (q0 ⟨0 * D.labW + k', by nlinarith⟩)
        else q0 ⟨8 * D.labW + k', by nlinarith⟩ := fun f' k' hf' hk' =>
    evalRev_hardOutSwaps_at D q0 f' k' hf' hk'
  have hne60 : (⟨6 * D.labW, by omega⟩ : Fin (9 * D.labW)) ≠ ⟨0, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have h0_eq : (⟨0, by omega⟩ : Fin (9 * D.labW)) = ⟨0 * D.labW + 0, by nlinarith⟩ := Fin.ext (by simp)
  have h6_eq : (⟨6 * D.labW, by omega⟩ : Fin (9 * D.labW)) = ⟨6 * D.labW + 0, by nlinarith⟩ := Fin.ext (by simp)
  change (Function.update (Function.update q5 ⟨0, by omega⟩ (!(q5 ⟨0, by omega⟩)))
      ⟨6 * D.labW, by omega⟩
      (!(Function.update q5 ⟨0, by omega⟩ (!(q5 ⟨0, by omega⟩)) ⟨6 * D.labW, by omega⟩)))
    ⟨f * D.labW + k, by nlinarith⟩ = _
  clear_value q5
  have hf_cases : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 ∨ f = 5 ∨ f = 6 ∨ f = 7 ∨ f = 8 := by omega
  rcases hf_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [if_pos rfl, Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
    by_cases hk0 : k = 0
    · rw [if_pos hk0, Function.update_apply, if_pos (Fin.ext (by simp [hk0])), h0_eq, hq5 0 0 (by decide) hL, if_pos rfl]
      congr 1; exact congrArg q0 (Fin.ext (by simp [hk0]))
    · rw [if_neg hk0, Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
        hq5 0 k (by decide) hk, if_pos rfl]
  · rw [if_neg (by decide), if_pos rfl,
      Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
      Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
      hq5 1 k (by decide) hk, if_neg (by decide), if_pos rfl]
  · rw [if_neg (by decide), if_neg (by decide), if_pos rfl,
      Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
      Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
      hq5 2 k (by decide) hk, if_neg (by decide), if_neg (by decide), if_pos rfl]
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
      Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
      Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
      hq5 3 k (by decide) hk, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
      Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
      Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
      hq5 4 k (by decide) hk, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
      Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
      Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
      hq5 5 k (by decide) hk, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_pos rfl]
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_pos rfl]
    by_cases hk0 : k = 0
    · rw [if_pos hk0, Function.update_apply, if_pos (Fin.ext (by simp [hk0])),
        Function.update_apply, if_neg hne60, h6_eq, hq5 6 0 (by decide) hL,
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg (by decide), if_neg (by decide), if_pos rfl]
      congr 1; exact congrArg q0 (Fin.ext (by simp [hk0]))
    · rw [if_neg hk0, Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
        Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
        hq5 6 k (by decide) hk, if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
      Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
      Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
      hq5 7 k (by decide) hk, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
      Function.update_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
      hq5 8 k (by decide) hk, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]

lemma act_hardOutCirc (D : FieldData) (p : D.Lab × D.Irr) :
    act (circUnitary (hardOutCirc D)) (ket (padTo (9 * D.labW) (D.gammaIrrCode p))) =
      ket (padTo (9 * D.labW) (outCodeA D (hardOutMap D p).1)) := by
  have h2 := two_le_labW D
  have hL : 0 < D.labW := by omega
  rw [hardOutCirc, circUnitary_compileRev, act_permMat]
  congr 1
  suffices hpt : ∀ (f : ℕ) (hf_lt : f < 9) (k : ℕ) (hk_lt : k < D.labW),
      evalRev (hardOutRev D) (padTo (9 * D.labW) (D.gammaIrrCode p)) ⟨f * D.labW + k, by nlinarith⟩ =
        padTo (9 * D.labW) (outCodeA D (hardOutMap D p).1) ⟨f * D.labW + k, by nlinarith⟩ by
    ext i
    have hf_lt : i.val / D.labW < 9 := Nat.div_lt_of_lt_mul (by
      calc i.val < 9 * D.labW := i.isLt
        _ = D.labW * 9 := Nat.mul_comm _ _)
    have hk_lt : i.val % D.labW < D.labW := Nat.mod_lt _ hL
    have hi_eq : i = ⟨(i.val / D.labW) * D.labW + i.val % D.labW, by
        rw [Nat.div_add_mod']; exact i.isLt⟩ :=
      Fin.ext (Nat.div_add_mod' i.val D.labW).symm
    conv_lhs => rw [hi_eq]
    conv_rhs => rw [hi_eq]
    exact hpt (i.val / D.labW) hf_lt (i.val % D.labW) hk_lt
  intro f hf_lt k hk_lt
  have hf_le : (f + 1) * D.labW ≤ 9 * D.labW := Nat.mul_le_mul_right D.labW hf_lt
  have hgamma : ∀ (f' : Fin 4) (k' : ℕ) (hk' : k' < D.labW),
      padTo (9 * D.labW) (D.gammaIrrCode p) ⟨f'.val * D.labW + k', by
        have := f'.isLt; nlinarith⟩ =
      Nat.testBit (![p.1.val, D.irrFields p.2 0, D.irrFields p.2 1, D.irrFields p.2 2] f') k' := by
    intro f' k' hk'
    have hlt4 : f'.val * D.labW + k' < 4 * D.labW := by
      have := f'.isLt
      calc f'.val * D.labW + k' < f'.val * D.labW + D.labW := Nat.add_lt_add_left hk' _
        _ = (f'.val + 1) * D.labW := by ring
        _ ≤ 4 * D.labW := Nat.mul_le_mul_right D.labW this
    simp only [padTo, dif_pos hlt4, FieldData.gammaIrrCode]
    exact packNat_field hL _ f' k' hk'
  have hzero : ∀ (f' : ℕ) (hf4 : 4 ≤ f') (hf9 : f' < 9) (k' : ℕ) (hk' : k' < D.labW),
      padTo (9 * D.labW) (D.gammaIrrCode p) ⟨f' * D.labW + k', by nlinarith⟩ = false := by
    intro f' hf4 hf9 k' hk'
    have hge : ¬ (f' * D.labW + k' < 4 * D.labW) := by
      have : 4 * D.labW ≤ f' * D.labW := Nat.mul_le_mul_right D.labW hf4
      omega
    simp [padTo, hge]
  have hout : outCodeA D (hardOutMap D p).1 ⟨f * D.labW + k, by nlinarith⟩ =
      Nat.testBit (![(birrFields D (.inr p.1)) 0, (birrFields D (.inr p.1)) 1, (birrFields D (.inr p.1)) 2,
        D.irrFields p.2 0, D.irrFields p.2 1, D.irrFields p.2 2,
        (birrFields D (.inr p.1)) 0, (birrFields D (.inr p.1)) 1, (birrFields D (.inr p.1)) 2]
        ⟨f, hf_lt⟩) k := by
    exact packNat_field hL _ ⟨f, hf_lt⟩ k hk_lt
  simp only [padTo, dif_pos (show f * D.labW + k < 9 * D.labW by nlinarith)]
  rw [hout, evalRev_hardOutRev_at D hL _ f k hf_lt hk_lt]
  have hbit_ne0 : ∀ k' : ℕ, 1 ≤ k' → Nat.testBit 1 k' = false := by
    intro k' hk'; rw [Nat.testBit_lt_two_pow]
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ k' := Nat.pow_le_pow_right (by decide) hk'
  have hf_cases : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 ∨ f = 5 ∨ f = 6 ∨ f = 7 ∨ f = 8 := by omega
  rcases hf_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [if_pos rfl]
    by_cases hk0 : k = 0
    · subst hk0; rw [if_pos rfl, hzero 5 (by omega) (by omega) 0 hk_lt]; simp [birrFields]
    · rw [if_neg hk0, hzero 5 (by omega) (by omega) k hk_lt]; simp [birrFields, hbit_ne0 k (by omega), hk0]
  · rw [if_neg (by decide), if_pos rfl]; simpa [birrFields] using hgamma 0 k hk_lt
  · rw [if_neg (by decide), if_neg (by decide), if_pos rfl, hzero 4 (by omega) (by omega) k hk_lt]; simp [birrFields]
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    simpa [birrFields] using hgamma 1 k hk_lt
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    simpa [birrFields] using hgamma 2 k hk_lt
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_pos rfl]
    simpa [birrFields] using hgamma 3 k hk_lt
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_pos rfl]
    by_cases hk0 : k = 0
    · subst hk0; rw [if_pos rfl, hzero 6 (by omega) (by omega) 0 hk_lt]; simp [birrFields]
    · rw [if_neg hk0, hzero 6 (by omega) (by omega) k hk_lt]; simp [birrFields, hbit_ne0 k (by omega), hk0]
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
      hzero 7 (by omega) (by omega) k hk_lt]
    simpa [birrFields] using hgamma 0 k hk_lt
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      hzero 8 (by omega) (by omega) k hk_lt]; simp [birrFields]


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


def toRawRev {n : ℕ} : RevGate n → ℕ × ℕ × ℕ × ℕ
  | .x i => (0, i.val, 0, 0)
  | .cnot i j _ => (1, i.val, j.val, 0)

def compileRawRev (gs : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  gs.flatMap fun g =>
    if g.1 = 0 then [(3, g.2.1, 0)]
    else [(4, g.2.1, g.2.2.1)]

@[fun_prop] lemma poly_compileRawRev : Automatic.Poly compileRawRev := by
  unfold compileRawRev; fun_prop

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
@[fun_prop] lemma poly_rawHardOutG :
    Automatic.Poly (fun p : List ℕ × ℕ => rawHardOutG p.1 p.2) := by
  unfold rawHardOutG; fun_prop

def hardOutBuilder (xs : List Bool) : Str :=
  encNatFuel (fuelIdx xs) (9 * labWRaw xs) ++
    encRawLayerFuel (fuelIdx xs) (compileRawRev (rawHardOutG (fuelIdx xs) (labWRaw xs)))

lemma poly_hardOutBuilder : Automatic.Poly hardOutBuilder := by
  rcases poly_fuelIdx with ⟨Pf⟩
  rcases poly_labWRaw with ⟨Pl⟩
  rcases poly_rawHardOutG with ⟨Prg⟩
  rcases poly_compileRawRev with ⟨Pcr⟩
  rcases poly_encNatFuel with ⟨Pen⟩
  rcases poly_encRawLayerFuel with ⟨Pel⟩
  rcases (by fun_prop : Automatic.Poly (fun n : ℕ => 9 * n)) with ⟨Pw⟩
  rcases (Automatic.Poly.list_append : Automatic.Poly fun p : List Bool × List Bool => p.1 ++ p.2) with ⟨Pap⟩
  have P1 : PolyProgram Automatic.enc Automatic.enc (fun xs => encNatFuel (fuelIdx xs) (9 * labWRaw xs)) :=
    ((Pf.fanout (Pl.comp Pw)).comp Pen).congr _ (fun _ => by dsimp only [Function.comp_def])
  have P2 : PolyProgram Automatic.enc Automatic.enc
      (fun xs => encRawLayerFuel (fuelIdx xs) (compileRawRev (rawHardOutG (fuelIdx xs) (labWRaw xs)))) :=
    ((Pf.fanout (((Pf.fanout Pl).comp Prg).comp Pcr)).comp Pel).congr _
      (fun _ => by dsimp only [Function.comp_def])
  exact ⟨((P1.fanout P2).comp Pap).congr hardOutBuilder
    (fun _ => by unfold hardOutBuilder; dsimp only [Function.comp_def])⟩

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

lemma hardOutRev_toRaw (D : FieldData) (F : ℕ) (hLF : D.labW ≤ F) :
    (hardOutRev D).map toRawRev = rawHardOutG (List.range F) D.labW := by
  unfold hardOutRev rawHardOutG
  simp only [List.map_append, List.map_cons, List.map_nil, toRawRev]
  rw [fieldSwapRev_toRaw F D.labW 3 5 hLF,
    fieldSwapRev_toRaw F D.labW 2 4 hLF,
    fieldSwapRev_toRaw F D.labW 1 3 hLF,
    fieldSwapRev_toRaw F D.labW 0 1 hLF,
    fieldCopyRev_toRaw F D.labW 1 7 hLF]

lemma hardOutRev_length (D : FieldData) : (hardOutRev D).length = 13 * D.labW + 2 := by
  have hfs : ∀ (f1 f2 : ℕ) (h1 : (f1 + 1) * D.labW ≤ 9 * D.labW) (h2 : (f2 + 1) * D.labW ≤ 9 * D.labW) hne,
      (fieldSwapRev D.labW f1 f2 h1 h2 hne).length = 3 * D.labW := by
    intro f1 f2 h1 h2 hne; unfold fieldSwapRev
    have hgen : ∀ (l : List ℕ) (hl : ∀ k ∈ l, k < D.labW),
        (l.attach.flatMap fun ⟨k, hk⟩ => swapRev (n := 9 * D.labW) ⟨f1 * D.labW + k, by have := hl k hk; nlinarith⟩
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
  have hfc : ∀ (f1 f2 : ℕ) (h1 : (f1 + 1) * D.labW ≤ 9 * D.labW) (h2 : (f2 + 1) * D.labW ≤ 9 * D.labW) hne,
      (fieldCopyRev D.labW f1 f2 h1 h2 hne).length = D.labW := by
    intro f1 f2 h1 h2 hne; unfold fieldCopyRev; simp
  simp only [hardOutRev, List.length_append, List.length_cons, List.length_nil, hfs, hfc]
  omega

lemma hardOutBuilder_spec (D : FieldData) (hq : 2 < D.q) (k : ℕ) :
    hardOutBuilder (D.encData ++ encNat k) = encNat (9 * D.labW) ++ encLayer (hardOutCirc D) := by
  have hlab : labWRaw (D.encData ++ encNat k) = D.labW := labWRaw_encData D k
  set len := (D.encData ++ encNat k).length
  have hlab_le : D.labW ≤ 2 * len ^ 2 :=
    (labW_le_two_encData_sq D).trans (by
      have hlen : D.encData.length ≤ len := by simp [len]
      nlinarith)
  set F := (fuelVec (D.encData ++ encNat k)).length
  have hF : F = (len + 2) ^ 3 * 4096 := fuelVec_length_eq (D.encData ++ encNat k)
  have hF_ge : (len + 2) ^ 3 * 4096 ≥ 32768 + 4096 * len ^ 2 := by
    have : (len + 2) ^ 3 = len ^ 3 + 6 * len ^ 2 + 12 * len + 8 := by ring
    nlinarith
  have hLF : D.labW ≤ F := by omega
  have h4F : 4 ≤ F := by omega
  have hW_le_F : 9 * D.labW ≤ F := by omega
  have hlen_le : (hardOutCirc D).length ≤ F := by
    rw [hardOutCirc]
    have h1 : (compileRev (hardOutRev D)).length ≤ 25 * (hardOutRev D).length := compileRev_length_le _
    have h2 := hardOutRev_length D
    omega
  have hraw : compileRawRev (rawHardOutG (fuelIdx (D.encData ++ encNat k))
      (labWRaw (D.encData ++ encNat k))) = (hardOutCirc D).map toRawInstr := by
    rw [hlab, hardOutCirc, compileRev_toRaw]
    change compileRawRev (rawHardOutG (List.range F) D.labW) = _
    rw [← hardOutRev_toRaw D F hLF]
  unfold hardOutBuilder
  rw [hraw, hlab]
  change encNatFuel (List.range F) (9 * D.labW) ++
      encRawLayerFuel (List.range F) ((hardOutCirc D).map toRawInstr) = _
  rw [encNatFuel_eq hW_le_F, encRawLayerFuel_eq h4F hW_le_F _ hlen_le]

lemma hardOut_uniform :
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => D.gammaIrrCode)
      (fun D (y : OutRegHard D) => outCodeA D y.1)
      (fun D => permMat (hardOutMap D)) := by
  refine ⟨fun D _ => 9 * D.labW, fun D _ => hardOutCirc D, hardOutBuilder, 13,
    polyTime_of_automatic_str poly_hardOutBuilder, ?_, ?_, ?_⟩
  · intro D hq k
    exact hardOutBuilder_spec D hq k
  · intro D _ k
    unfold hardOutCirc
    have hl : (compileRev (hardOutRev D)).length ≤ 25 * (hardOutRev D).length := compileRev_length_le _
    have hr := hardOutRev_length D
    have hlab := labW_le_two_log2_q_add_two D
    have hpow : 2 ^ 12 ≤ (Nat.log 2 D.q + k + 2) ^ 12 := Nat.pow_le_pow_left (by omega) 12
    have hlen : (compileRev (hardOutRev D)).length ≤ 13 * 2 ^ 12 * (Nat.log 2 D.q + k + 2) := by
      norm_num; omega
    calc (compileRev (hardOutRev D)).length
        ≤ 13 * 2 ^ 12 * (Nat.log 2 D.q + k + 2) := hlen
      _ ≤ 13 * (Nat.log 2 D.q + k + 2) ^ 12 * (Nat.log 2 D.q + k + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 13 hpow)
      _ = 13 * (Nat.log 2 D.q + k + 2) ^ 13 := by ring
  · intro D _ k
    have h4le9 : 4 * D.labW ≤ 9 * D.labW := by omega
    refine ⟨h4le9, le_rfl, ?_⟩
    apply implements_of_act_ket_perm (f := hardOutMap D) (ε := (1 / 2 : ℝ) ^ k)
    · exact fun p => act_hardOutCirc D p
    · positivity


end GL2QFT_TotalAHardOut_Aux

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA GL2QFT.Supplement.AGammaGates
  QAlgorithms QAlgorithms.Complexity GL2QFT_TotalAHardOut_Aux in
theorem solution :
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => D.gammaIrrCode)
      (fun D (y : OutRegHard D) => outCodeA D y.1)
      (fun D => permMat fun p : D.Lab × D.Irr => (⟨(.inr p.1, p.2, .inr p.1), rfl⟩ : OutRegHard D)) :=
  hardOut_uniform
