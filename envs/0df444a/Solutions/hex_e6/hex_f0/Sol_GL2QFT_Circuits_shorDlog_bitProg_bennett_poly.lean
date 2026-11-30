-- Prove2me | solution 1 for GL2QFT.Circuits.shorDlog_bitProg_bennett_poly
-- status  : ACCEPTED   (prove)
-- author  : @dmitry
-- created : 2026-11-29T23:26:11.211361+00:00
-- url     : https://prove2.me/submissions/834f1915-105f-440b-9777-8146368fdac4

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_af.hex_08.Thm_QuantumMaxCutEnergy_tm2_of_polyprogram

set_option autoImplicit false

noncomputable section

open Classical
open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.L2Operator
open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity

namespace GL2QFT_ShorDlog_Aux

/-! ### Part 1: Basic Quantum Linear Algebra, `circInv`, `ccx3`, `RevGate`, and `BitProg` -/

lemma ket_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι) :
    (ket x).ofLp y = if y = x then 1 else 0 := by
  simp [ket, PiLp.single_apply]

lemma norm_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι) : ‖ket x‖ = 1 := by
  simp [ket]

lemma act_one {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    act (1 : Matrix ι ι ℂ) ψ = ψ := by
  apply WithLp.ofLp_injective; funext y; simp [act]

lemma act_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    act (A * B) ψ = act A (act B ψ) := by
  apply WithLp.ofLp_injective; funext y; simp [act, Matrix.mulVec_mulVec]

lemma act_add {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    act A (u + v) = act A u + act A v := by
  apply WithLp.ofLp_injective; funext y; simp [act, Matrix.mulVec_add]

lemma act_smul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) (u : EuclideanSpace ℂ ι) :
    act A (c • u) = c • act A u := by
  apply WithLp.ofLp_injective; funext y; simp [act, Matrix.mulVec_smul]

lemma act_sum {ι κ : Type*} [Fintype ι] (s : Finset κ) (A : Matrix ι ι ℂ)
    (f : κ → EuclideanSpace ℂ ι) :
    act A (∑ k ∈ s, f k) = ∑ k ∈ s, act A (f k) := by
  induction s using Finset.induction_on with
  | empty => apply WithLp.ofLp_injective; funext y; simp [act]
  | @insert a s ha ih => rw [Finset.sum_insert ha, act_add, ih, Finset.sum_insert ha]

lemma act_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (x : ι) :
    act A (ket x) = ∑ y : ι, A y x • ket y := by
  apply WithLp.ofLp_injective; funext z
  simp [act, Matrix.mulVec, dotProduct, ket_apply]

lemma act_permMat {X : Type} [Fintype X] [DecidableEq X] (f : X → X) (x : X) :
    act (permMat f) (ket x) = ket (f x) := by
  rw [act_ket, Finset.sum_eq_single (f x)]
  · simp [permMat]
  · intro y _ hy; simp [permMat, hy]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permMat_id {X : Type} [DecidableEq X] : permMat (id : X → X) = 1 := by
  ext y x; simp [permMat, Matrix.one_apply]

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

lemma circUnitary_cons {n : ℕ} (g : Instr n) (c : List (Instr n)) :
    circUnitary (g :: c) = circUnitary c * circUnitary [g] := by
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

lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases h1 : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos h1]
    let extend : Qubits k → Qubits n := fun v a =>
      if h : ∃ x : Fin k, w x = a then v (Classical.choose h) else z a
    have hex_out : ∀ v a, a ∉ Set.range w → extend v a = z a := by
      intro v a ha; dsimp only [extend]; rw [dif_neg (fun ⟨x, hx⟩ => ha ⟨x, hx⟩)]
    have hex_comp : ∀ v, extend v ∘ w = v := by
      intro v; funext x; dsimp only [extend, Function.comp_apply]
      have hx : ∃ x' : Fin k, w x' = w x := ⟨x, rfl⟩
      rw [dif_pos hx, w.injective (Classical.choose_spec hx)]
    have hex_inj : Function.Injective extend := by
      intro v₁ v₂ hv
      have h := congrArg (fun f => f ∘ w) hv
      rwa [hex_comp, hex_comp] at h
    let S : Finset (Qubits n) :=
      Finset.univ.filter (fun q => ∀ a : Fin n, a ∉ Set.range w → q a = z a)
    have hsum_range : ∀ q ∈ S, q ∈ Set.range extend := by
      intro q hq
      have hqz : ∀ a : Fin n, a ∉ Set.range w → q a = z a := (Finset.mem_filter.mp hq).2
      refine ⟨q ∘ w, ?_⟩; funext a; dsimp only [extend]
      by_cases ha : ∃ x : Fin k, w x = a
      · rw [dif_pos ha, Function.comp_apply, Classical.choose_spec ha]
      · rw [dif_neg ha]; exact (hqz a fun ⟨x, hx⟩ => ha ⟨x, hx⟩).symm
    symm
    calc ∑ q : Qubits n,
            (if ∀ a : Fin n, a ∉ Set.range w → y a = q a then A (y ∘ w) (q ∘ w) else 0) *
              (if ∀ a : Fin n, a ∉ Set.range w → q a = z a then B (q ∘ w) (z ∘ w) else 0)
        = ∑ q ∈ S,
            (if ∀ a : Fin n, a ∉ Set.range w → y a = q a then A (y ∘ w) (q ∘ w) else 0) *
              (if ∀ a : Fin n, a ∉ Set.range w → q a = z a then B (q ∘ w) (z ∘ w) else 0) := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro q _ hq
          rw [if_neg (fun h => hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)), mul_zero]
      _ = ∑ v : Qubits k, A (y ∘ w) v * B v (z ∘ w) := by
          symm; apply Finset.sum_bij (fun (v : Qubits k) _ => extend v)
          · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex_out v⟩
          · intro _ _ _ _ h; exact hex_inj h
          · intro q hq; obtain ⟨v, hv⟩ := hsum_range q hq; exact ⟨v, Finset.mem_univ v, hv⟩
          · intro v _
            have hyq : ∀ a : Fin n, a ∉ Set.range w → y a = extend v a := fun a ha => by
              rw [hex_out v a ha]; exact h1 a ha
            rw [if_pos hyq, if_pos (hex_out v), hex_comp]
  · rw [if_neg h1]; symm; apply Finset.sum_eq_zero; intro q _
    by_cases hq1 : ∀ a : Fin n, a ∉ Set.range w → y a = q a
    · rw [if_pos hq1]
      have hq2 : ¬ ∀ a : Fin n, a ∉ Set.range w → q a = z a := fun hq2 =>
        h1 fun a ha => (hq1 a ha).trans (hq2 a ha)
      rw [if_neg hq2, mul_zero]
    · rw [if_neg hq1, zero_mul]

lemma embedOp_conjTranspose {k n : ℕ} (A : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp Aᴴ w = (embedOp A w)ᴴ := by
  ext y z
  simp only [embedOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hiff : (∀ a : Fin n, a ∉ Set.range w → y a = z a) ↔
      (∀ a : Fin n, a ∉ Set.range w → z a = y a) :=
    ⟨fun h a ha => (h a ha).symm, fun h a ha => (h a ha).symm⟩
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), star_zero]

lemma embedOp_trans {k m n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w₁ : Fin k ↪ Fin m) (w₂ : Fin m ↪ Fin n) :
    embedOp (embedOp M w₁) w₂ = embedOp M (w₁.trans w₂) := by
  ext y z; simp only [embedOp, Matrix.of_apply]
  have hiff : (∀ a : Fin n, a ∉ Set.range (w₁.trans w₂) → y a = z a) ↔
      (∀ a : Fin n, a ∉ Set.range w₂ → y a = z a) ∧
        (∀ b : Fin m, b ∉ Set.range w₁ → y (w₂ b) = z (w₂ b)) := by
    constructor
    · intro h; refine ⟨fun a ha => h a ?_, fun b hb => h (w₂ b) ?_⟩
      · rintro ⟨x, hx⟩; exact ha ⟨w₁ x, hx⟩
      · rintro ⟨x, hx⟩; exact hb ⟨x, w₂.injective hx⟩
    · rintro ⟨h2, h1⟩ a ha
      by_cases ha2 : ∃ b : Fin m, w₂ b = a
      · obtain ⟨b, rfl⟩ := ha2; apply h1 b; rintro ⟨x, rfl⟩; exact ha ⟨x, rfl⟩
      · exact h2 a (fun ⟨b, hb⟩ => ha2 ⟨b, hb⟩)
  by_cases h12 : ∀ a : Fin n, a ∉ Set.range (w₁.trans w₂) → y a = z a
  · obtain ⟨h2, h1⟩ := hiff.mp h12
    rw [if_pos h12, if_pos h2]
    have h1' : ∀ b : Fin m, b ∉ Set.range w₁ → (y ∘ w₂) b = (z ∘ w₂) b := h1
    rw [if_pos h1']; rfl
  · rw [if_neg h12]
    by_cases h2 : ∀ a : Fin n, a ∉ Set.range w₂ → y a = z a
    · rw [if_pos h2]
      have hn1 : ¬ ∀ b : Fin m, b ∉ Set.range w₁ → (y ∘ w₂) b = (z ∘ w₂) b := fun h1 =>
        h12 (hiff.mpr ⟨h2, h1⟩)
      rw [if_neg hn1]
    · rw [if_neg h2]

lemma embedOp_wire1 {n : ℕ} (M : Matrix Bool Bool ℂ) (i : Fin n) (y z : Qubits n) :
    embedOp (Gate.ofMatrix1 M).mat (wire1 i) y z =
      if ∀ a : Fin n, a ≠ i → y a = z a then M (y i) (z i) else 0 := by
  unfold embedOp Gate.ofMatrix1; rw [Matrix.of_apply]
  have hiff : (∀ a : Fin n, a ∉ Set.range (wire1 i) → y a = z a) ↔ (∀ a : Fin n, a ≠ i → y a = z a) :=
    ⟨fun h a ha => h a (by rintro ⟨x, rfl⟩; exact ha rfl), fun h a ha => h a (fun heq => ha ⟨0, heq.symm⟩)⟩
  by_cases h : ∀ a : Fin n, a ≠ i → y a = z a
  · rw [if_pos (hiff.mpr h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

lemma embedOp_wire2 {n : ℕ} (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) (i j : Fin n) (hij : i ≠ j)
    (y z : Qubits n) :
    embedOp (Gate.ofMatrix2 M).mat (wire2 i j hij) y z =
      if ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a then M (y i, y j) (z i, z j) else 0 := by
  unfold embedOp Gate.ofMatrix2; rw [Matrix.of_apply]
  have hiff : (∀ a : Fin n, a ∉ Set.range (wire2 i j hij) → y a = z a) ↔
      (∀ a : Fin n, a ≠ i → a ≠ j → y a = z a) := by
    constructor
    · intro h a hai haj; apply h a; rintro ⟨b, hb⟩; fin_cases b <;> [exact hai hb.symm; exact haj hb.symm]
    · intro h a ha; exact h a (fun heq => ha ⟨0, heq.symm⟩) (fun heq => ha ⟨1, heq.symm⟩)
  by_cases h : ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a
  · rw [if_pos (hiff.mpr h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

lemma instr_x_unitary {n : ℕ} (i : Fin n) :
    circUnitary [.x i] = permMat (fun q : Qubits n => Function.update q i (!q i)) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [embedOp_wire1]; simp only [pauliX, permMat, Matrix.of_apply]
  by_cases hy : y = Function.update z i (!z i)
  · subst hy; rw [if_pos rfl, if_pos (fun a ha => by simp [ha])]; cases z i <;> simp
  · rw [if_neg hy]
    by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
    · rw [if_pos h1]
      by_cases h2 : y i = z i
      · rw [if_pos h2]
      · exfalso; apply hy; funext a; by_cases hai : a = i
        · subst hai; cases hza : z a <;> cases hya : y a <;> simp_all
        · simp [hai, h1 a hai]
    · rw [if_neg h1]

lemma instr_cnot_unitary {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    circUnitary [.cnot i j hij] =
      permMat (fun q : Qubits n => Function.update q j (xor (q j) (q i))) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [embedOp_wire2]; simp only [cnot, permMat, Matrix.of_apply]
  by_cases hy : y = Function.update z j (xor (z j) (z i))
  · subst hy; rw [if_pos rfl, if_pos (fun a _ haj => by simp [haj])]; simp [hij]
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
  rw [embedOp_wire1]; simp only [phaseS, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz; rw [if_pos rfl, if_pos (fun _ _ => rfl), if_pos rfl]
  · rw [if_neg hyz]
    by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
    · rw [if_pos h1]
      have hne : y i ≠ z i := fun heq => hyz (funext fun a => if hai : a = i then hai ▸ heq else h1 a hai)
      rw [if_neg hne]
    · rw [if_neg h1]

lemma instr_t_unitary {n : ℕ} (i : Fin n) :
    circUnitary [.t i] =
      Matrix.diagonal (fun q : Qubits n => if q i then Complex.exp (Complex.I * Real.pi / 4) else 1) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [embedOp_wire1]; simp only [gateT, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz; rw [if_pos rfl, if_pos (fun _ _ => rfl), if_pos rfl]
  · rw [if_neg hyz]
    by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
    · rw [if_pos h1]
      have hne : y i ≠ z i := fun heq => hyz (funext fun a => if hai : a = i then hai ▸ heq else h1 a hai)
      rw [if_neg hne]
    · rw [if_neg h1]

lemma submatrix_equiv_mul {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix β β ℂ) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
  ext x y; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma submatrix_equiv_one {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    (1 : Matrix β β ℂ).submatrix e e = 1 := by
  ext x y; simp [Matrix.one_apply, e.apply_eq_iff_eq]

lemma submatrix_equiv_conjTranspose {α β : Type} (e : α ≃ β) (A : Matrix β β ℂ) :
    (A.submatrix e e).conjTranspose = A.conjTranspose.submatrix e e := rfl

lemma instrApp_unitary {n : ℕ} (g : Instr n) :
    circUnitary [g] * (circUnitary [g])ᴴ = 1 ∧ (circUnitary [g])ᴴ * circUnitary [g] = 1 := by
  let e1 : Qubits 1 ≃ Bool :=
    ⟨fun q => q 0, fun b _ => b, fun q => funext fun i => by fin_cases i; rfl, fun _ => rfl⟩
  let e2 : Qubits 2 ≃ Bool × Bool :=
    ⟨fun q => (q 0, q 1), fun p i => if i = 0 then p.1 else p.2,
     fun q => funext fun i => by fin_cases i <;> rfl, fun p => by ext <;> rfl⟩
  have hw1 : ∀ (M : Matrix Bool Bool ℂ) (i : Fin n),
      M * Mᴴ = 1 → Mᴴ * M = 1 →
      embedOp (M.submatrix e1 e1) (wire1 i) * (embedOp (M.submatrix e1 e1) (wire1 i))ᴴ = 1 ∧
      (embedOp (M.submatrix e1 e1) (wire1 i))ᴴ * embedOp (M.submatrix e1 e1) (wire1 i) = 1 := by
    intro M i hMM hMM'
    rw [← embedOp_conjTranspose, ← embedOp_mul, ← embedOp_mul,
      submatrix_equiv_conjTranspose, submatrix_equiv_mul, submatrix_equiv_mul,
      hMM, hMM', submatrix_equiv_one, embedOp_one]
    exact ⟨rfl, rfl⟩
  have hsq2 : ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ * 2 = 1 := by
    have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
    rw [h2]; norm_num
  cases g with
  | h i =>
    have hL : circUnitary [.h i] = embedOp (hadamard.submatrix e1 e1) (wire1 i) := by
      simp [circUnitary, Circuit.unitary, instrApp, Gate.ofMatrix1, e1]
    rw [hL]; refine hw1 hadamard i ?_ ?_
    all_goals
      ext a b; simp only [hadamard, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, Fintype.sum_bool]
      cases a <;> cases b <;> simp <;> ring_nf <;> norm_num [hsq2]
  | s i =>
    have hL : circUnitary [.s i] = embedOp (phaseS.submatrix e1 e1) (wire1 i) := by
      simp [circUnitary, Circuit.unitary, instrApp, Gate.ofMatrix1, e1]
    rw [hL]; refine hw1 phaseS i ?_ ?_
    all_goals
      ext a b; simp only [phaseS, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, Fintype.sum_bool]
      cases a <;> cases b <;> simp [Complex.I_mul_I]
  | t i =>
    have hL : circUnitary [.t i] = embedOp (gateT.submatrix e1 e1) (wire1 i) := by
      simp [circUnitary, Circuit.unitary, instrApp, Gate.ofMatrix1, e1]
    rw [hL]; refine hw1 gateT i ?_ ?_
    all_goals
      ext a b; simp only [gateT, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, Fintype.sum_bool]
      cases a <;> cases b <;> (simp [← Complex.exp_conj, Complex.conj_ofReal, map_div₀, map_mul,
        map_ofNat, ← Complex.exp_add]; try (ring_nf; simp))
  | x i =>
    have hL : circUnitary [.x i] = embedOp (pauliX.submatrix e1 e1) (wire1 i) := by
      simp [circUnitary, Circuit.unitary, instrApp, Gate.ofMatrix1, e1]
    rw [hL]; refine hw1 pauliX i ?_ ?_
    all_goals
      ext a b; simp only [pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, Fintype.sum_bool]
      cases a <;> cases b <;> simp
  | cnot i j hij =>
    have hc : cnot * cnotᴴ = 1 ∧ cnotᴴ * cnot = 1 := by
      constructor <;> ext a b <;>
        simp only [cnot, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_bool] <;>
        rcases a with ⟨a1, a2⟩ <;> rcases b with ⟨b1, b2⟩ <;>
        cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp
    have hL : circUnitary [.cnot i j hij] = embedOp (cnot.submatrix e2 e2) (wire2 i j hij) := by
      simp [circUnitary, Circuit.unitary, instrApp, Gate.ofMatrix2, e2]
    rw [hL, ← embedOp_conjTranspose, ← embedOp_mul, ← embedOp_mul,
      submatrix_equiv_conjTranspose, submatrix_equiv_mul, submatrix_equiv_mul,
      hc.1, hc.2, submatrix_equiv_one, embedOp_one]
    exact ⟨rfl, rfl⟩

lemma circUnitary_unitary {n : ℕ} (c : List (Instr n)) :
    circUnitary c * (circUnitary c)ᴴ = 1 ∧ (circUnitary c)ᴴ * circUnitary c = 1 := by
  induction c with
  | nil => simp [circUnitary_nil]
  | cons g cs ih =>
    rw [circUnitary_cons, Matrix.conjTranspose_mul]
    constructor
    · calc circUnitary cs * circUnitary [g] * ((circUnitary [g])ᴴ * (circUnitary cs)ᴴ)
          = circUnitary cs * (circUnitary [g] * (circUnitary [g])ᴴ) * (circUnitary cs)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = circUnitary cs * 1 * (circUnitary cs)ᴴ := by rw [(instrApp_unitary g).1]
        _ = 1 := by rw [Matrix.mul_one, ih.1]
    · calc (circUnitary [g])ᴴ * (circUnitary cs)ᴴ * (circUnitary cs * circUnitary [g])
          = (circUnitary [g])ᴴ * ((circUnitary cs)ᴴ * circUnitary cs) * circUnitary [g] := by
            simp only [Matrix.mul_assoc]
        _ = (circUnitary [g])ᴴ * 1 * circUnitary [g] := by rw [ih.2]
        _ = 1 := by rw [Matrix.mul_one, (instrApp_unitary g).2]

lemma circUnitary_instrInv {n : ℕ} (g : Instr n) :
    circUnitary (instrInv g) = (circUnitary [g])ᴴ := by
  cases g with
  | h i =>
    ext y z; simp only [instrInv, Matrix.conjTranspose_apply]
    simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
    rw [embedOp_wire1, embedOp_wire1]; simp only [hadamard, Matrix.of_apply]
    by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
    · have h1' : ∀ a : Fin n, a ≠ i → z a = y a := fun a ha => (h1 a ha).symm
      rw [if_pos h1, if_pos h1']; cases y i <;> cases z i <;> simp
    · have h1' : ¬ ∀ a : Fin n, a ≠ i → z a = y a := fun h => h1 fun a ha => (h a ha).symm
      rw [if_neg h1, if_neg h1', star_zero]
  | s i =>
    have h3 : ([.s i, .s i, .s i] : List (Instr n)) = [.s i] ++ [.s i] ++ [.s i] := rfl
    simp only [instrInv]; rw [h3, circUnitary_append, circUnitary_append, instr_s_unitary]
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_conjTranspose]
    ext y z; by_cases hyz : y = z
    · subst hyz; simp only [Matrix.diagonal_apply, ↓reduceIte]
      cases hyi : y i <;> simp [hyi, Complex.I_mul_I]
    · simp [hyz]
  | t i =>
    have h7 : ([.t i, .t i, .t i, .t i, .t i, .t i, .t i] : List (Instr n)) =
        [.t i] ++ [.t i] ++ [.t i] ++ [.t i] ++ [.t i] ++ [.t i] ++ [.t i] := rfl
    simp only [instrInv]
    rw [h7, circUnitary_append, circUnitary_append, circUnitary_append,
      circUnitary_append, circUnitary_append, circUnitary_append, instr_t_unitary]
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_conjTranspose]
    ext y z; by_cases hyz : y = z
    · subst hyz; simp only [Matrix.diagonal_apply, ↓reduceIte]
      rw [Pi.star_apply]
      cases h : y i
      · simp [h]
      · rw [if_pos (by simp [h])]
        simp only [← Complex.exp_add, RCLike.star_def, ← Complex.exp_conj, Complex.conj_ofReal,
          map_div₀, map_mul, map_ofNat, Complex.conj_I]
        have harg : Complex.I * ↑Real.pi / 4 + (Complex.I * ↑Real.pi / 4 +
            (Complex.I * ↑Real.pi / 4 + (Complex.I * ↑Real.pi / 4 +
            (Complex.I * ↑Real.pi / 4 + (Complex.I * ↑Real.pi / 4 +
            Complex.I * ↑Real.pi / 4))))) =
            2 * ↑Real.pi * Complex.I + -(Complex.I * ↑Real.pi) / 4 := by ring
        rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
        congr 1; ring
    · simp [hyz]
  | x i =>
    simp only [instrInv, instr_x_unitary]
    ext y z; simp only [Matrix.conjTranspose_apply, permMat, Matrix.of_apply]
    by_cases h : y = Function.update z i (!z i)
    · subst h; rw [if_pos rfl]
      have h2 : z = Function.update (Function.update z i (!z i)) i (!(Function.update z i (!z i) i)) := by
        funext a; by_cases ha : a = i
        · subst ha; cases z a <;> simp
        · simp [ha]
      rw [if_pos h2]; simp
    · rw [if_neg h]
      have h2 : ¬ z = Function.update y i (!y i) := by
        intro hz; apply h; rw [hz]; funext a; by_cases ha : a = i
        · subst ha; cases y a <;> simp
        · simp [ha]
      rw [if_neg h2, star_zero]
  | cnot i j hij =>
    simp only [instrInv, instr_cnot_unitary]
    ext y z; simp only [Matrix.conjTranspose_apply, permMat, Matrix.of_apply]
    by_cases h : y = Function.update z j (xor (z j) (z i))
    · subst h; rw [if_pos rfl]
      have h2 : z = Function.update (Function.update z j (xor (z j) (z i))) j
          (xor (Function.update z j (xor (z j) (z i)) j) (Function.update z j (xor (z j) (z i)) i)) := by
        funext a; by_cases ha : a = j
        · subst ha; simp [Function.update_of_ne hij]
        · simp [ha]
      rw [if_pos h2]; simp
    · rw [if_neg h]
      have h2 : ¬ z = Function.update y j (xor (y j) (y i)) := by
        intro hz; apply h; rw [hz]; funext a; by_cases ha : a = j
        · subst ha; simp [Function.update_of_ne hij]
        · simp [ha]
      rw [if_neg h2, star_zero]

lemma circUnitary_circInv {n : ℕ} (c : List (Instr n)) :
    circUnitary (circInv c) = (circUnitary c)ᴴ := by
  induction c with
  | nil => simp [circInv, circUnitary_nil]
  | cons g cs ih =>
    have hsplit : circInv (g :: cs) = circInv cs ++ instrInv g := by
      simp [circInv, List.reverse_cons]
    rw [hsplit, circUnitary_append, ih, circUnitary_instrInv, circUnitary_cons g cs,
      Matrix.conjTranspose_mul]

lemma norm_act_unitary {n : ℕ} (c : List (Instr n)) (ψ : EuclideanSpace ℂ (Qubits n)) :
    ‖act (circUnitary c) ψ‖ = ‖ψ‖ := by
  have hsq : ‖act (circUnitary c) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have hnorm_sq : ∀ (v : EuclideanSpace ℂ (Qubits n)),
        ((‖v‖ ^ 2 : ℝ) : ℂ) = ∑ i : Qubits n, star (v.ofLp i) * v.ofLp i := by
      intro v; rw [PiLp.norm_sq_eq_of_L2]; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
        RCLike.star_def, mul_comm]
    apply Complex.ofReal_injective
    rw [hnorm_sq, hnorm_sq]
    simp only [act, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp, star_sum, star_mul]
    have hreord : (∑ y : Qubits n, (∑ x₁ : Qubits n, star (ψ.ofLp x₁) * star (circUnitary c y x₁)) *
          (∑ x₂ : Qubits n, circUnitary c y x₂ * ψ.ofLp x₂)) =
        ∑ x₁ : Qubits n, ∑ x₂ : Qubits n,
          star (ψ.ofLp x₁) * ((∑ y : Qubits n, star (circUnitary c y x₁) * circUnitary c y x₂) * ψ.ofLp x₂) := by
      calc (∑ y : Qubits n, (∑ x₁ : Qubits n, star (ψ.ofLp x₁) * star (circUnitary c y x₁)) *
              (∑ x₂ : Qubits n, circUnitary c y x₂ * ψ.ofLp x₂))
          = ∑ y : Qubits n, ∑ x₁ : Qubits n, ∑ x₂ : Qubits n,
              star (ψ.ofLp x₁) * ((star (circUnitary c y x₁) * circUnitary c y x₂) * ψ.ofLp x₂) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₂ _ => by ring
        _ = ∑ x₁ : Qubits n, ∑ x₂ : Qubits n,
              star (ψ.ofLp x₁) * ((∑ y : Qubits n, star (circUnitary c y x₁) * circUnitary c y x₂) * ψ.ofLp x₂) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₂ _ => ?_
            rw [← Finset.mul_sum]; congr 1; rw [← Finset.sum_mul]
    rw [hreord]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    have hu : ∀ x₂, (∑ y : Qubits n, star (circUnitary c y x₁) * circUnitary c y x₂) =
        (1 : Matrix (Qubits n) (Qubits n) ℂ) x₁ x₂ := by
      intro x₂
      have hm := congrArg (fun M : Matrix (Qubits n) (Qubits n) ℂ => M x₁ x₂)
        (circUnitary_unitary c).2
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hm
    rw [Finset.sum_congr rfl fun x₂ _ => by rw [hu x₂, Matrix.one_apply]]
    rw [Finset.sum_eq_single x₁]
    · simp
    · intro x₂ _ hx; simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma specNorm_le_of_act {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ψ : EuclideanSpace ℂ ι, ‖act A ψ‖ ≤ C * ‖ψ‖) :
    specNorm A ≤ C := by
  rw [specNorm, Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hC h

lemma norm_act_le_specNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ‖act A ψ‖ ≤ specNorm A * ‖ψ‖ := by
  simpa [act, specNorm] using Matrix.l2_opNorm_mulVec A ψ

/-! ### Part 1b: `ccx3`, `RevGate`, and SSA `BitProg` Compiler -/

lemma act_h_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.h i]) (ket q) =
      ((Real.sqrt 2)⁻¹ : ℂ) •
        (ket (Function.update q i false) +
          (if q i then (-1 : ℂ) else 1) • ket (Function.update q i true)) := by
  apply WithLp.ofLp_injective; funext y
  simp only [act, Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PiLp.smul_apply, PiLp.add_apply,
    smul_eq_mul, WithLp.ofLp_toLp, circUnitary, Circuit.unitary, List.map_cons, List.map_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil,
    mul_one, instrApp]
  have hw := embedOp_wire1 hadamard i y q
  rw [hw]; simp only [hadamard, Matrix.of_apply]
  by_cases hother : ∀ a : Fin n, a ≠ i → y a = q a
  · rw [if_pos hother]
    have hy_false : y = Function.update q i false ↔ y i = false :=
      ⟨fun h => by simp [h], fun h => funext fun a => by
        by_cases ha : a = i <;> simp [ha, h, hother a]⟩
    have hy_true : y = Function.update q i true ↔ y i = true :=
      ⟨fun h => by simp [h], fun h => funext fun a => by
        by_cases ha : a = i <;> simp [ha, h, hother a]⟩
    cases hyi : y i
    · have hnf : y = Function.update q i false := hy_false.mpr hyi
      have hnt : y ≠ Function.update q i true := fun h => by
        have := hy_true.mp h; rw [hyi] at this; exact Bool.false_ne_true this
      rw [if_pos hnf, if_neg hnt]; cases q i <;> simp
    · have hnf : y ≠ Function.update q i false := fun h => by
        have := hy_false.mp h; rw [hyi] at this; exact Bool.false_ne_true.symm this
      have hnt : y = Function.update q i true := hy_true.mpr hyi
      rw [if_neg hnf, if_pos hnt]; cases q i <;> simp
  · rw [if_neg hother]
    have hne_f : y ≠ Function.update q i false := fun h => hother fun a hai => by simp [h, hai]
    have hne_t : y ≠ Function.update q i true := fun h => hother fun a hai => by simp [h, hai]
    rw [if_neg hne_f, if_neg hne_t]; simp

lemma act_x_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.x i]) (ket q) = ket (Function.update q i (!q i)) := by
  rw [instr_x_unitary, act_permMat]

lemma act_cnot_ket {n : ℕ} (i j : Fin n) (hij : i ≠ j) (q : Qubits n) :
    act (circUnitary [.cnot i j hij]) (ket q) =
      ket (Function.update q j (xor (q j) (q i))) := by
  rw [instr_cnot_unitary, act_permMat]

lemma act_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (q : ι) :
    act (Matrix.diagonal d) (ket q) = d q • ket q := by
  apply WithLp.ofLp_injective; funext y
  by_cases hy : y = q <;> simp [act_ket, ket_apply, hy]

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
  let s1 : List (Instr n) := [.s i]
  let t1 : List (Instr n) := [.t i]
  have h : tdg i = s1 ++ s1 ++ s1 ++ t1 := rfl
  rw [h]; simp only [circUnitary_append, act_mul, s1, t1, act_s_ket, act_t_ket, act_smul, smul_smul]
  cases q i
  · simp
  · simp only [↓reduceIte]; congr 1
    calc Complex.I * Complex.I * Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4)
        = (Complex.I * Complex.I) * Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4) := by ring
      _ = (-1) * Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4) := by rw [Complex.I_mul_I]
      _ = -Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4) := by ring

lemma omega_sq :
    Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4) = Complex.I := by
  rw [← Complex.exp_add, show Complex.I * Real.pi / 4 + Complex.I * Real.pi / 4 =
    (Real.pi / 2 : ℂ) * Complex.I by ring, Complex.exp_pi_div_two_mul_I]

lemma sqrt2_inv_sq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  simpa using congrArg ((↑) : ℝ → ℂ) hr

def q3 (a b c : Bool) : Qubits 3 | 0 => a | 1 => b | 2 => c

@[simp] lemma q3_0 (a b c : Bool) : q3 a b c 0 = a := rfl
@[simp] lemma q3_1 (a b c : Bool) : q3 a b c 1 = b := rfl
@[simp] lemma q3_2 (a b c : Bool) : q3 a b c 2 = c := rfl

lemma q3_eq_iff (q : Qubits 3) : q = q3 (q 0) (q 1) (q 2) := by funext i; fin_cases i <;> rfl
lemma update_q3_1 (a b c b' : Bool) : Function.update (q3 a b c) 1 b' = q3 a b' c := by
  funext i; fin_cases i <;> rfl
lemma update_q3_2 (a b c c' : Bool) : Function.update (q3 a b c) 2 c' = q3 a b c' := by
  funext i; fin_cases i <;> rfl

def ket3 (a b : Bool) (α β : ℂ) : EuclideanSpace ℂ (Qubits 3) :=
  α • ket (q3 a b false) + β • ket (q3 a b true)

lemma ket3_h2 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.h 2]) (ket3 a b α β) =
      ket3 a b (((Real.sqrt 2)⁻¹ : ℂ) * (α + β)) (((Real.sqrt 2)⁻¹ : ℂ) * (α - β)) := by
  simp only [ket3, act_add, act_smul, act_h_ket, q3_2, update_q3_2, Bool.false_eq_true, ↓reduceIte,
    one_smul]
  ext y; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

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
  ([.h 2, .cnot 1 2 (by decide)] : List (Instr 3)) ++ tdg 2 ++
  ([.cnot 0 2 (by decide), .t 2, .cnot 1 2 (by decide)] : List (Instr 3)) ++ tdg 2 ++
  ([.cnot 0 2 (by decide), .t 2, .h 2] : List (Instr 3))

def ccx3 : List (Instr 3) :=
  ccx3Mid ++ ([.t 1, .cnot 0 1 (by decide), .t 0] : List (Instr 3)) ++ tdg 1 ++
  ([.cnot 0 1 (by decide)] : List (Instr 3))

lemma act_ccx3Mid_ket (a b c : Bool) :
    act (circUnitary ccx3Mid) (ket (q3 a b c)) =
      (if a && b then -Complex.I else 1) • ket (q3 a b (xor c (a && b))) := by
  set s : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)
  have hs2 : s * s = (2 : ℂ)⁻¹ := sqrt2_inv_sq
  have hωω' : ∀ z : ℂ, Complex.exp (Complex.I * Real.pi / 4) *
      ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z) = z := fun z => by
    calc _ = (-Complex.I * (Complex.exp (Complex.I * Real.pi / 4) *
        Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = (-Complex.I * Complex.I) * z := by rw [omega_sq]
      _ = z := by simp [Complex.I_mul_I]
  have hω'ω : ∀ z : ℂ, (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) *
      (Complex.exp (Complex.I * Real.pi / 4) * z) = z := fun z => by
    calc _ = (-Complex.I * (Complex.exp (Complex.I * Real.pi / 4) *
        Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = (-Complex.I * Complex.I) * z := by rw [omega_sq]
      _ = z := by simp [Complex.I_mul_I]
  have hω2 : ∀ z : ℂ, Complex.exp (Complex.I * Real.pi / 4) *
      (Complex.exp (Complex.I * Real.pi / 4) * z) = Complex.I * z := fun z => by
    calc _ = (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) * z := by ring
      _ = Complex.I * z := by rw [omega_sq]
  have hω'2 : ∀ z : ℂ, (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) *
      ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z) = -Complex.I * z := fun z => by
    calc _ = ((Complex.I * Complex.I) * (Complex.exp (Complex.I * Real.pi / 4) *
        Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = ((-1) * Complex.I) * z := by rw [Complex.I_mul_I, omega_sq]
      _ = -Complex.I * z := by ring
  let gh2 : List (Instr 3) := [.h 2]
  let gc12 : List (Instr 3) := [.cnot 1 2 (by decide)]
  let gc02 : List (Instr 3) := [.cnot 0 2 (by decide)]
  let gt2 : List (Instr 3) := [.t 2]
  have hsplit : ccx3Mid =
      gh2 ++ gc12 ++ tdg 2 ++ gc02 ++ gt2 ++ gc12 ++ tdg 2 ++ gc02 ++ gt2 ++ gh2 := by
    simp [ccx3Mid, gh2, gc12, gc02, gt2, List.append_assoc]
  set α₀ : ℂ := if c then 0 else 1
  set β₀ : ℂ := if c then 1 else 0
  have hket : ket (q3 a b c) = ket3 a b α₀ β₀ := by cases c <;> simp [ket3, α₀, β₀]
  rw [hsplit, hket]; simp only [circUnitary_append, act_mul]
  change act (circUnitary [.h 2]) (act (circUnitary [.t 2]) (act (circUnitary [.cnot 0 2 (by decide)])
    (act (circUnitary (tdg 2)) (act (circUnitary [.cnot 1 2 (by decide)]) (act (circUnitary [.t 2])
      (act (circUnitary [.cnot 0 2 (by decide)]) (act (circUnitary (tdg 2))
        (act (circUnitary [.cnot 1 2 (by decide)]) (act (circUnitary [.h 2])
          (ket3 a b α₀ β₀)))))))))) = _
  rw [ket3_h2, ket3_cnot12]
  have h12 : ∀ u v : ℂ, s * (s * (u + v) + s * (u - v)) = u ∧ s * (s * (u + v) - s * (u - v)) = v :=
    fun u v => ⟨by calc _ = (s * s) * (2 * u) := by ring
        _ = (2 : ℂ)⁻¹ * (2 * u) := by rw [hs2]
        _ = u := by ring,
      by calc _ = (s * s) * (2 * v) := by ring
        _ = (2 : ℂ)⁻¹ * (2 * v) := by rw [hs2]
        _ = v := by ring⟩
  cases b
  · rw [if_neg Bool.false_ne_true, ket3_tdg2, ket3_cnot02]
    cases a
    · rw [if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_cnot12, if_neg Bool.false_ne_true,
        ket3_tdg2, ket3_cnot02, if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_h2]
      change ket3 false false _ _ = _
      rw [(h12 α₀ β₀).1, (h12 α₀ β₀).2, ← hket]; simp
    · rw [if_pos rfl, ket3_t2, ket3_cnot12, if_neg Bool.false_ne_true,
        ket3_tdg2, hω'ω, ket3_cnot02, if_pos rfl, ket3_t2, hωω', ket3_h2]
      change ket3 true false _ _ = _
      rw [(h12 α₀ β₀).1, (h12 α₀ β₀).2, ← hket]; simp
  · rw [if_pos rfl, ket3_tdg2, ket3_cnot02]
    cases a
    · rw [if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_cnot12, if_pos rfl,
        ket3_tdg2, ket3_cnot02, if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_h2]
      change ket3 false true _ _ = _
      rw [(h12 α₀ β₀).1, (h12 α₀ β₀).2, ← hket]; simp
    · rw [if_pos rfl, ket3_t2, ket3_cnot12, if_pos rfl,
        ket3_tdg2, hω'2, ket3_cnot02, if_pos rfl, ket3_t2, hω2, ket3_h2]
      have hfin1 : s * (-Complex.I * (s * (α₀ + β₀)) + Complex.I * (s * (α₀ - β₀))) = -Complex.I * β₀ := by
        calc _ = -Complex.I * ((s * s) * (2 * β₀)) := by ring
          _ = -Complex.I * ((2 : ℂ)⁻¹ * (2 * β₀)) := by rw [hs2]
          _ = -Complex.I * β₀ := by ring
      have hfin2 : s * (-Complex.I * (s * (α₀ + β₀)) - Complex.I * (s * (α₀ - β₀))) = -Complex.I * α₀ := by
        calc _ = -Complex.I * ((s * s) * (2 * α₀)) := by ring
          _ = -Complex.I * ((2 : ℂ)⁻¹ * (2 * α₀)) := by rw [hs2]
          _ = -Complex.I * α₀ := by ring
      change ket3 true true _ _ = _
      rw [hfin1, hfin2]; cases c <;> simp [α₀, β₀, ket3]

lemma circUnitary_ccx3 :
    circUnitary ccx3 =
      permMat (fun q : Qubits 3 => Function.update q 2 (xor (q 2) (q 0 && q 1))) := by
  ext y q
  have hact : act (circUnitary ccx3) (ket q) =
      ket (Function.update q 2 (xor (q 2) (q 0 && q 1))) := by
    rw [q3_eq_iff q]
    set a := q 0; set b := q 1; set c := q 2
    let gt1 : List (Instr 3) := [.t 1]
    let gc01 : List (Instr 3) := [.cnot 0 1 (by decide)]
    let gt0 : List (Instr 3) := [.t 0]
    have hsplit : ccx3 = ccx3Mid ++ gt1 ++ gc01 ++ gt0 ++ tdg 1 ++ gc01 := by
      simp [ccx3, gt1, gc01, gt0, List.append_assoc]
    rw [hsplit]
    simp only [circUnitary_append, act_mul, act_ccx3Mid_ket, act_smul, act_t_ket, act_cnot_ket,
      act_tdg_ket, update_q3_1, q3_0, q3_1, q3_2, gt1, gc01, gt0, update_q3_2]
    cases a <;> cases b <;> simp [q3, update_q3_1]
    · rw [smul_smul, ← neg_smul, show -(Complex.exp (Complex.I * Real.pi / 4) *
          (Complex.I * Complex.exp (Complex.I * Real.pi / 4))) = 1 by
        calc _ = -(Complex.I * (Complex.exp (Complex.I * Real.pi / 4) *
            Complex.exp (Complex.I * Real.pi / 4))) := by ring
          _ = -(Complex.I * Complex.I) := by rw [omega_sq]
          _ = 1 := by simp [Complex.I_mul_I], one_smul]
    · rw [smul_smul, ← neg_smul, show -(Complex.exp (Complex.I * Real.pi / 4) *
          (Complex.I * Complex.exp (Complex.I * Real.pi / 4))) = 1 by
        calc _ = -(Complex.I * (Complex.exp (Complex.I * Real.pi / 4) *
            Complex.exp (Complex.I * Real.pi / 4))) := by ring
          _ = -(Complex.I * Complex.I) := by rw [omega_sq]
          _ = 1 := by simp [Complex.I_mul_I], one_smul]
    · rw [smul_smul, smul_smul, ← neg_smul, show -(Complex.I * Complex.exp (Complex.I * Real.pi / 4) *
          Complex.exp (Complex.I * Real.pi / 4)) = 1 by
        rw [mul_assoc, omega_sq]; simp [Complex.I_mul_I], one_smul]
  have hy := congrArg (fun v : EuclideanSpace ℂ (Qubits 3) => v.ofLp y)
    (hact.trans (act_permMat (fun q : Qubits 3 => Function.update q 2 (xor (q 2) (q 0 && q 1))) q).symm)
  simpa [act, Matrix.mulVec, dotProduct, ket_apply] using hy

def mapInstr {k n : ℕ} (w : Fin k ↪ Fin n) : Instr k → Instr n
  | .h i => .h (w i)
  | .s i => .s (w i)
  | .t i => .t (w i)
  | .x i => .x (w i)
  | .cnot i j hij => .cnot (w i) (w j) (w.injective.ne hij)

def mapCirc {k n : ℕ} (w : Fin k ↪ Fin n) (c : List (Instr k)) : List (Instr n) :=
  c.map (mapInstr w)

lemma wire1_trans {k n : ℕ} (w : Fin k ↪ Fin n) (i : Fin k) :
    wire1 (w i) = (wire1 i).trans w := by ext x; rfl

lemma wire2_trans {k n : ℕ} (w : Fin k ↪ Fin n) (i j : Fin k) (hij : i ≠ j) :
    wire2 (w i) (w j) (w.injective.ne hij) = (wire2 i j hij).trans w := by
  ext x; fin_cases x <;> rfl

lemma circUnitary_singleton_mapInstr {k n : ℕ} (w : Fin k ↪ Fin n) (g : Instr k) :
    circUnitary [mapInstr w g] = embedOp (circUnitary [g]) w := by
  cases g with
  | h i =>
    simp only [mapInstr, circUnitary, Circuit.unitary, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil,
      mul_one, instrApp]
    rw [show (wire1 (w i) : Fin (Gate.ofMatrix1 hadamard).arity ↪ Fin n) = (wire1 i).trans w from wire1_trans w i]
    exact (embedOp_trans (Gate.ofMatrix1 hadamard).mat (wire1 i) w).symm
  | s i =>
    simp only [mapInstr, circUnitary, Circuit.unitary, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil,
      mul_one, instrApp]
    rw [show (wire1 (w i) : Fin (Gate.ofMatrix1 phaseS).arity ↪ Fin n) = (wire1 i).trans w from wire1_trans w i]
    exact (embedOp_trans (Gate.ofMatrix1 phaseS).mat (wire1 i) w).symm
  | t i =>
    simp only [mapInstr, circUnitary, Circuit.unitary, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil,
      mul_one, instrApp]
    rw [show (wire1 (w i) : Fin (Gate.ofMatrix1 gateT).arity ↪ Fin n) = (wire1 i).trans w from wire1_trans w i]
    exact (embedOp_trans (Gate.ofMatrix1 gateT).mat (wire1 i) w).symm
  | x i =>
    simp only [mapInstr, circUnitary, Circuit.unitary, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil,
      mul_one, instrApp]
    rw [show (wire1 (w i) : Fin (Gate.ofMatrix1 pauliX).arity ↪ Fin n) = (wire1 i).trans w from wire1_trans w i]
    exact (embedOp_trans (Gate.ofMatrix1 pauliX).mat (wire1 i) w).symm
  | cnot i j hij =>
    simp only [mapInstr, circUnitary, Circuit.unitary, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil,
      mul_one, instrApp]
    rw [show (wire2 (w i) (w j) (w.injective.ne hij) : Fin (Gate.ofMatrix2 cnot).arity ↪ Fin n) =
      (wire2 i j hij).trans w from wire2_trans w i j hij]
    exact (embedOp_trans (Gate.ofMatrix2 cnot).mat (wire2 i j hij) w).symm

lemma circUnitary_mapCirc {k n : ℕ} (w : Fin k ↪ Fin n) (c : List (Instr k)) :
    circUnitary (mapCirc w c) = embedOp (circUnitary c) w := by
  induction c with
  | nil => simp [mapCirc, circUnitary_nil, embedOp_one]
  | cons g cs ih =>
    rw [show mapCirc w (g :: cs) = mapInstr w g :: mapCirc w cs from rfl,
      circUnitary_cons, ih, circUnitary_singleton_mapInstr w g]
    conv_rhs => rw [circUnitary_cons, embedOp_mul]

def wire3 {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ↪ Fin n where
  toFun := ![a, b, c]
  inj' := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all

lemma embedOp_wire3_ccx {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    embedOp (permMat (fun q : Qubits 3 => Function.update q 2 (xor (q 2) (q 0 && q 1))))
        (wire3 a b c hab hac hbc) =
      permMat (fun q : Qubits n => Function.update q c (xor (q c) (q a && q b))) := by
  ext y z
  simp only [embedOp, permMat, Matrix.of_apply]
  have hiff_out : (∀ t : Fin n, t ∉ Set.range (wire3 a b c hab hac hbc) → y t = z t) ↔
      ∀ t : Fin n, t ≠ a → t ≠ b → t ≠ c → y t = z t :=
    ⟨fun h t hta htb htc => h t (by rintro ⟨i, rfl⟩; fin_cases i <;> contradiction),
     fun h t ht => h t (fun hta => ht ⟨0, hta.symm⟩) (fun htb => ht ⟨1, htb.symm⟩)
        (fun htc => ht ⟨2, htc.symm⟩)⟩
  by_cases hy : y = Function.update z c (xor (z c) (z a && z b))
  · subst hy
    rw [if_pos (hiff_out.mpr (fun t _ _ htc => by simp [htc])), if_pos rfl]
    have hw0 : wire3 a b c hab hac hbc 0 = a := rfl
    have hw1 : wire3 a b c hab hac hbc 1 = b := rfl
    have hw2 : wire3 a b c hab hac hbc 2 = c := rfl
    have hcomp : (Function.update z c (xor (z c) (z a && z b))) ∘ wire3 a b c hab hac hbc =
        Function.update (z ∘ wire3 a b c hab hac hbc) 2
          (xor ((z ∘ wire3 a b c hab hac hbc) 2)
            ((z ∘ wire3 a b c hab hac hbc) 0 && (z ∘ wire3 a b c hab hac hbc) 1)) := by
      funext i; fin_cases i
      · simp [hw0, hac]
      · simp [hw1, hbc]
      · simp [hw0, hw1, hw2]
    rw [if_pos hcomp]
  · rw [if_neg hy]
    by_cases hout : ∀ t : Fin n, t ∉ Set.range (wire3 a b c hab hac hbc) → y t = z t
    · rw [if_pos hout]
      have hout' := hiff_out.mp hout
      have hw0 : wire3 a b c hab hac hbc 0 = a := rfl
      have hw1 : wire3 a b c hab hac hbc 1 = b := rfl
      have hw2 : wire3 a b c hab hac hbc 2 = c := rfl
      have hne : y ∘ wire3 a b c hab hac hbc ≠
          Function.update (z ∘ wire3 a b c hab hac hbc) 2
            (xor ((z ∘ wire3 a b c hab hac hbc) 2)
              ((z ∘ wire3 a b c hab hac hbc) 0 && (z ∘ wire3 a b c hab hac hbc) 1)) := by
        intro hcomp; apply hy; funext t
        by_cases htc : t = c
        · subst htc; have h2 := congrFun hcomp 2; dsimp at h2; rw [hw0, hw1, hw2] at h2; simp [h2]
        · by_cases hta : t = a
          · subst hta; have h0 := congrFun hcomp 0
            simp only [Function.comp_apply, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2), hw0] at h0
            simp [htc, h0]
          · by_cases htb : t = b
            · subst htb; have h1 := congrFun hcomp 1
              simp only [Function.comp_apply, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), hw1] at h1
              simp [htc, h1]
            · simp [htc, hout' t hta htb htc]
      rw [if_neg hne]
    · rw [if_neg hout]

inductive RevGate (n : ℕ) : Type
  | x (i : Fin n)
  | cnot (c t : Fin n) (h : c ≠ t)
  | ccx (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)

def evalRev {n : ℕ} : RevGate n → Qubits n → Qubits n
  | .x i, q => Function.update q i (!q i)
  | .cnot c t _, q => Function.update q t (xor (q t) (q c))
  | .ccx a b t _ _ _, q => Function.update q t (xor (q t) (q a && q b))

lemma evalRev_involutive {n : ℕ} (g : RevGate n) (q : Qubits n) :
    evalRev g (evalRev g q) = q := by
  cases g with
  | x i =>
    funext k; by_cases hk : k = i
    · subst hk; simp [evalRev]
    · simp [evalRev, hk]
  | cnot c t h =>
    funext k; by_cases hkt : k = t
    · subst hkt; cases hqk : q k <;> cases hqc : q c <;> simp [evalRev, hqk, hqc, h]
    · simp [evalRev, hkt]
  | ccx a b t hab hat hbt =>
    funext k; by_cases hkt : k = t
    · subst hkt; cases hqk : q k <;> cases hqa : q a <;> cases hqb : q b <;>
        simp [evalRev, hqk, hqa, hqb, hat, hbt]
    · simp [evalRev, hkt]

def evalRevList {n : ℕ} (c : List (RevGate n)) (q : Qubits n) : Qubits n :=
  c.foldl (fun acc g => evalRev g acc) q

lemma evalRevList_append {n : ℕ} (c₁ c₂ : List (RevGate n)) (q : Qubits n) :
    evalRevList (c₁ ++ c₂) q = evalRevList c₂ (evalRevList c₁ q) := List.foldl_append

lemma evalRevList_reverse {n : ℕ} (c : List (RevGate n)) (q : Qubits n) :
    evalRevList c.reverse (evalRevList c q) = q := by
  induction c generalizing q with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, evalRevList_append]
    change evalRevList [g] (evalRevList gs.reverse (evalRevList gs (evalRev g q))) = q
    rw [ih, evalRevList, List.foldl_cons, List.foldl_nil, evalRev_involutive]

def compileRevGate {n : ℕ} : RevGate n → List (Instr n)
  | .x i => [.x i]
  | .cnot c t h => [.cnot c t h]
  | .ccx a b t hab hat hbt => mapCirc (wire3 a b t hab hat hbt) ccx3

def compileRev {n : ℕ} (c : List (RevGate n)) : List (Instr n) :=
  c.flatMap compileRevGate

lemma circUnitary_compileRevGate {n : ℕ} (g : RevGate n) :
    circUnitary (compileRevGate g) = permMat (evalRev g) := by
  cases g with
  | x i => exact instr_x_unitary i
  | cnot c t h => exact instr_cnot_unitary c t h
  | ccx a b t hab hat hbt =>
    simp only [compileRevGate]
    rw [circUnitary_mapCirc, circUnitary_ccx3, embedOp_wire3_ccx]; rfl

lemma circUnitary_compileRev {n : ℕ} (c : List (RevGate n)) :
    circUnitary (compileRev c) = permMat (evalRevList c) := by
  induction c with
  | nil =>
    have h : evalRevList ([] : List (RevGate n)) = id := rfl
    rw [h, permMat_id]; simp [compileRev, circUnitary_nil]
  | cons g gs ih =>
    have h1 : compileRev (g :: gs) = compileRevGate g ++ compileRev gs := rfl
    rw [h1, circUnitary_append, ih, circUnitary_compileRevGate, permMat_mul]; congr 1

lemma compileRev_length_le {n : ℕ} (c : List (RevGate n)) :
    (compileRev c).length ≤ 24 * c.length := by
  induction c with
  | nil => simp [compileRev]
  | cons g gs ih =>
    simp only [compileRev, List.flatMap_cons, List.length_append, List.length_cons]
    have hg : (compileRevGate g).length ≤ 24 := by
      cases g with
      | x _ => simp [compileRevGate]
      | cnot _ _ _ => simp [compileRevGate]
      | ccx _ _ _ _ _ _ =>
        simp [compileRevGate, mapCirc, List.length_map]; decide
    have hgs : (gs.flatMap compileRevGate).length ≤ 24 * gs.length := ih
    omega

/-! ### Part 1c: SSA Straight-Line Boolean Programs (`BitProg`) and Bennett Uncomputation -/

def evalBitOp (st : ℕ → Bool) (op : ℕ × ℕ × ℕ) : Bool :=
  if op.1 = 0 then false
  else if op.1 = 1 then true
  else if op.1 = 2 then !st op.2.1
  else if op.1 = 3 then xor (st op.2.1) (st op.2.2)
  else st op.2.1 && st op.2.2

def evalBitProg (base : ℕ) : List (ℕ × ℕ × ℕ) → (ℕ → Bool) → (ℕ → Bool)
  | [], st => st
  | op :: rest, st =>
      let b := evalBitOp st op
      evalBitProg (base + 1) rest (fun i => if i = base then b else st i)

def progValid (base : ℕ) : List (ℕ × ℕ × ℕ) → Prop
  | [] => True
  | op :: rest => op.2.1 < base ∧ op.2.2 < base ∧ progValid (base + 1) rest

def progValidFrom (lo base : ℕ) : List (ℕ × ℕ × ℕ) → Prop
  | [] => True
  | op :: rest => lo ≤ op.2.1 ∧ op.2.1 < base ∧ lo ≤ op.2.2 ∧ op.2.2 < base ∧
      progValidFrom lo (base + 1) rest

lemma progValidFrom_to_progValid {lo base : ℕ} {prog : List (ℕ × ℕ × ℕ)}
    (hv : progValidFrom lo base prog) : progValid base prog := by
  induction prog generalizing base with
  | nil => trivial
  | cons op rest ih => exact ⟨hv.2.1, hv.2.2.2.1, ih hv.2.2.2.2⟩

lemma progValidFrom_append (lo base : ℕ) (p₁ p₂ : List (ℕ × ℕ × ℕ)) :
    progValidFrom lo base (p₁ ++ p₂) ↔
      progValidFrom lo base p₁ ∧ progValidFrom lo (base + p₁.length) p₂ := by
  induction p₁ generalizing base with
  | nil => simp [progValidFrom]
  | cons op rest ih =>
    simp only [List.cons_append, progValidFrom, List.length_cons, ih (base + 1), and_assoc]
    rw [show base + (rest.length + 1) = base + 1 + rest.length by omega]

lemma progValidFrom_mono {lo b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (p : List (ℕ × ℕ × ℕ))
    (hv : progValidFrom lo b₁ p) : progValidFrom lo b₂ p := by
  induction p generalizing b₁ b₂ with
  | nil => trivial
  | cons op rest ih =>
    rcases hv with ⟨h1l, h1u, h2l, h2u, hrest⟩
    exact ⟨h1l, by omega, h2l, by omega, ih (by omega) hrest⟩

lemma evalBitProg_lt (base : ℕ) (prog : List (ℕ × ℕ × ℕ)) (st : ℕ → Bool) {i : ℕ} (hi : i < base) :
    evalBitProg base prog st i = st i := by
  induction prog generalizing base st with
  | nil => rfl
  | cons op rest ih =>
    simp only [evalBitProg]
    rw [ih (base + 1) _ (by omega)]
    simp [show i ≠ base by omega]

lemma evalBitProg_ge (base : ℕ) (prog : List (ℕ × ℕ × ℕ)) (st : ℕ → Bool) {i : ℕ}
    (hi : base + prog.length ≤ i) :
    evalBitProg base prog st i = st i := by
  induction prog generalizing base st with
  | nil => rfl
  | cons op rest ih =>
    simp only [evalBitProg, List.length_cons] at hi ⊢
    rw [ih (base + 1) _ (by omega)]
    simp [show i ≠ base by omega]

lemma evalBitProg_congr (base : ℕ) (prog : List (ℕ × ℕ × ℕ)) (hv : progValid base prog)
    {st₁ st₂ : ℕ → Bool} (h : ∀ i < base, st₁ i = st₂ i) :
    ∀ i < base + prog.length, evalBitProg base prog st₁ i = evalBitProg base prog st₂ i := by
  induction prog generalizing base st₁ st₂ with
  | nil => intro i hi; exact h i hi
  | cons op rest ih =>
    rcases hv with ⟨h1, h2, hv'⟩
    have hop : evalBitOp st₁ op = evalBitOp st₂ op := by
      simp only [evalBitOp, h op.2.1 h1, h op.2.2 h2]
    simp only [evalBitProg, List.length_cons]
    rw [show base + (rest.length + 1) = base + 1 + rest.length by omega]
    refine ih (base + 1) hv' (fun i hi => ?_)
    by_cases hib : i = base
    · subst hib; simp [hop]
    · simp [hib, h i (by omega)]

lemma evalBitProg_append (base : ℕ) (p₁ p₂ : List (ℕ × ℕ × ℕ)) (st : ℕ → Bool) :
    evalBitProg base (p₁ ++ p₂) st =
      evalBitProg (base + p₁.length) p₂ (evalBitProg base p₁ st) := by
  induction p₁ generalizing base st with
  | nil => simp [evalBitProg]
  | cons op rest ih =>
    simp only [List.cons_append, evalBitProg, List.length_cons]
    rw [ih (base + 1)]; congr 1; omega

lemma progValid_append (base : ℕ) (p₁ p₂ : List (ℕ × ℕ × ℕ)) :
    progValid base (p₁ ++ p₂) ↔ progValid base p₁ ∧ progValid (base + p₁.length) p₂ := by
  induction p₁ generalizing base with
  | nil => simp [progValid]
  | cons op rest ih =>
    simp only [List.cons_append, progValid, List.length_cons, ih (base + 1), and_assoc]
    rw [show base + (rest.length + 1) = base + 1 + rest.length by omega]

lemma progValid_mono {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (p : List (ℕ × ℕ × ℕ))
    (hv : progValid b₁ p) : progValid b₂ p := by
  induction p generalizing b₁ b₂ with
  | nil => trivial
  | cons op rest ih =>
    rcases hv with ⟨h1, h2, hrest⟩
    exact ⟨by omega, by omega, ih (by omega) hrest⟩

def compileBitOp {totW : ℕ} (base : ℕ) (op : ℕ × ℕ × ℕ) (hb : base < totW)
    (h1 : op.2.1 < base) (h2 : op.2.2 < base) : List (RevGate totW) :=
  let t : Fin totW := ⟨base, hb⟩
  let a : Fin totW := ⟨op.2.1, by omega⟩
  let b : Fin totW := ⟨op.2.2, by omega⟩
  have hat : a ≠ t := fun h => by simp [a, t, Fin.ext_iff] at h; omega
  have hbt : b ≠ t := fun h => by simp [b, t, Fin.ext_iff] at h; omega
  if op.1 = 0 then []
  else if op.1 = 1 then [.x t]
  else if op.1 = 2 then [.x t, .cnot a t hat]
  else if op.1 = 3 then [.cnot a t hat, .cnot b t hbt]
  else if hab : a = b then [.cnot a t hat]
  else [.ccx a b t hab hat hbt]

lemma compileBitOp_length_le {totW : ℕ} (base : ℕ) (op : ℕ × ℕ × ℕ) (hb : base < totW)
    (h1 : op.2.1 < base) (h2 : op.2.2 < base) :
    (compileBitOp base op hb h1 h2).length ≤ 2 := by
  unfold compileBitOp
  by_cases h0 : op.1 = 0
  · simp [h0]
  · by_cases h1c : op.1 = 1
    · simp [h0, h1c]
    · by_cases h2c : op.1 = 2
      · simp [h0, h1c, h2c]
      · by_cases h3c : op.1 = 3
        · simp [h0, h1c, h2c, h3c]
        · simp only [h0, h1c, h2c, h3c, ↓reduceIte]
          split_ifs <;> simp

lemma evalRevList_compileBitOp {totW : ℕ} (base : ℕ) (op : ℕ × ℕ × ℕ) (hb : base < totW)
    (h1 : op.2.1 < base) (h2 : op.2.2 < base) (q : Qubits totW) (hq : q ⟨base, hb⟩ = false) :
    evalRevList (compileBitOp base op hb h1 h2) q =
      Function.update q ⟨base, hb⟩ (evalBitOp (fun i => if h : i < totW then q ⟨i, h⟩ else false) op) := by
  unfold compileBitOp evalBitOp
  dsimp only
  have ha : (if h : op.2.1 < totW then q ⟨op.2.1, h⟩ else false) = q ⟨op.2.1, by omega⟩ :=
    dif_pos (by omega)
  have hbv : (if h : op.2.2 < totW then q ⟨op.2.2, h⟩ else false) = q ⟨op.2.2, by omega⟩ :=
    dif_pos (by omega)
  rw [ha, hbv]
  split_ifs with h0 h1c h2c h3c hab
  · simp [evalRevList, hq]
  · simp [evalRevList, evalRev, hq]
  · simp only [evalRevList, List.foldl_cons, List.foldl_nil, evalRev]
    funext i; by_cases hi : i = ⟨base, hb⟩
    · subst hi; simp [hq, show (⟨op.2.1, by omega⟩ : Fin totW) ≠ ⟨base, hb⟩ by simp [Fin.ext_iff]; omega]
    · simp [hi]
  · simp only [evalRevList, List.foldl_cons, List.foldl_nil, evalRev]
    funext i; by_cases hi : i = ⟨base, hb⟩
    · subst hi
      have hne1 : (⟨op.2.1, by omega⟩ : Fin totW) ≠ ⟨base, hb⟩ := by simp [Fin.ext_iff]; omega
      have hne2 : (⟨op.2.2, by omega⟩ : Fin totW) ≠ ⟨base, hb⟩ := by simp [Fin.ext_iff]; omega
      simp only [Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hne2, hq]
      cases q ⟨op.2.1, by omega⟩ <;> cases q ⟨op.2.2, by omega⟩ <;> simp
    · simp [hi]
  · simp only [evalRevList, List.foldl_cons, List.foldl_nil, evalRev]
    have hveq : op.2.1 = op.2.2 := by simpa [Fin.ext_iff] using hab
    funext i; by_cases hi : i = ⟨base, hb⟩
    · subst hi; simp [hq, hveq]
    · simp [hi]
  · simp only [evalRevList, List.foldl_cons, List.foldl_nil, evalRev]
    funext i; by_cases hi : i = ⟨base, hb⟩
    · subst hi; simp [hq]
    · simp [hi]

def compileBitProg {totW : ℕ} (base : ℕ) :
    (prog : List (ℕ × ℕ × ℕ)) → base + prog.length ≤ totW → progValid base prog → List (RevGate totW)
  | [], _, _ => []
  | op :: rest, hlen, hv =>
    compileBitOp base op (by simp at hlen; omega) hv.1 hv.2.1 ++
      compileBitProg (base + 1) rest (by simp at hlen; omega) hv.2.2

lemma compileBitProg_congr_proof {totW : ℕ} (base : ℕ) (prog : List (ℕ × ℕ × ℕ))
    (h1 h2 : base + prog.length ≤ totW) (hv1 hv2 : progValid base prog) :
    compileBitProg base prog h1 hv1 = compileBitProg base prog h2 hv2 := rfl

lemma compileBitProg_length_le {totW : ℕ} (base : ℕ) (prog : List (ℕ × ℕ × ℕ))
    (hlen : base + prog.length ≤ totW) (hv : progValid base prog) :
    (compileBitProg base prog hlen hv).length ≤ 2 * prog.length := by
  induction prog generalizing base with
  | nil => simp [compileBitProg]
  | cons op rest ih =>
    simp only [compileBitProg, List.length_append, List.length_cons]
    have hb : base < totW := by simp only [List.length_cons] at hlen; omega
    have hlen' : (base + 1) + rest.length ≤ totW := by simp only [List.length_cons] at hlen; omega
    have h1 := @compileBitOp_length_le totW base op hb hv.1 hv.2.1
    have h2 := ih (base + 1) hlen' hv.2.2
    omega

lemma evalRevList_compileBitProg {totW : ℕ} (base : ℕ) (prog : List (ℕ × ℕ × ℕ))
    (hlen : base + prog.length ≤ totW) (hv : progValid base prog) (q : Qubits totW)
    (hq : ∀ j : ℕ, base ≤ j → j < base + prog.length → ∀ hj : j < totW, q ⟨j, hj⟩ = false) :
    ∀ i : Fin totW,
      evalRevList (compileBitProg base prog hlen hv) q i =
        evalBitProg base prog (fun t => if h : t < totW then q ⟨t, h⟩ else false) i.val := by
  induction prog generalizing base q with
  | nil => intro i; simp [compileBitProg, evalRevList, evalBitProg]
  | cons op rest ih =>
    simp only [compileBitProg, evalRevList_append, evalBitProg]
    have hb : base < totW := by simp at hlen; omega
    have hqbase : q ⟨base, hb⟩ = false := hq base le_rfl (by simp) hb
    rw [evalRevList_compileBitOp base op hb hv.1 hv.2.1 q hqbase]
    have hq' : ∀ j : ℕ, base + 1 ≤ j → j < base + 1 + rest.length → ∀ hj : j < totW,
        Function.update q ⟨base, hb⟩
          (evalBitOp (fun t => if h : t < totW then q ⟨t, h⟩ else false) op) ⟨j, hj⟩ = false := by
      intro j hj1 hj2 hj
      rw [Function.update_of_ne (by simp [Fin.ext_iff]; omega)]
      exact hq j (by omega) (by simp at *; omega) hj
    intro i
    rw [ih (base + 1) (by simp at hlen; omega) hv.2.2 _ hq' i]
    have hst : ∀ t : ℕ, t < base + 1 →
        (if h : t < totW then Function.update q ⟨base, hb⟩
            (evalBitOp (fun t => if h : t < totW then q ⟨t, h⟩ else false) op) ⟨t, h⟩
          else false) =
        (if t = base then evalBitOp (fun t => if h : t < totW then q ⟨t, h⟩ else false) op
          else if h : t < totW then q ⟨t, h⟩ else false) := by
      intro t ht
      have htw : t < totW := by simp at hlen; omega
      rw [dif_pos htw, dif_pos htw]
      by_cases htb : t = base
      · subst htb; simp
      · simp [htb, Function.update_of_ne (by simp [Fin.ext_iff]; exact htb)]
    by_cases hi : i.val < base + 1 + rest.length
    · exact evalBitProg_congr (base + 1) rest hv.2.2 hst i.val hi
    · rw [evalBitProg_ge (base + 1) rest _ (by omega), evalBitProg_ge (base + 1) rest _ (by omega)]
      have hne : i.val ≠ base := by omega
      have hne' : i ≠ ⟨base, hb⟩ := fun h => hne (congrArg Fin.val h)
      simp [dif_pos i.isLt, Function.update_of_ne hne', hne]

def copyOutRev {totW : ℕ} (outOff : ℕ) (outs : List ℕ) (houts : ∀ w ∈ outs, w < outOff)
    (hlen : outOff + outs.length ≤ totW) : List (RevGate totW) :=
  (List.finRange outs.length).map fun j =>
    RevGate.cnot ⟨outs[j.val], by have := houts _ (List.getElem_mem j.isLt); omega⟩
      ⟨outOff + j.val, by omega⟩
      (by simp [Fin.ext_iff]; have := houts _ (List.getElem_mem j.isLt); omega)

lemma evalRevList_copyOutRev {totW : ℕ} (outOff : ℕ) (outs : List ℕ) (houts : ∀ w ∈ outs, w < outOff)
    (hlen : outOff + outs.length ≤ totW) (q : Qubits totW) :
    evalRevList (copyOutRev outOff outs houts hlen) q =
      fun i => if h : outOff ≤ i.val ∧ i.val < outOff + outs.length then
        xor (q i) (q ⟨outs[i.val - outOff]'(by omega),
          by have := houts _ (List.getElem_mem (by omega : i.val - outOff < outs.length)); omega⟩)
      else q i := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ outs.length) (q0 : Qubits totW),
      evalRevList ((List.finRange k).map fun j =>
        RevGate.cnot ⟨outs[j.val]'(by omega), by have := houts _ (List.getElem_mem (by omega : j.val < outs.length)); omega⟩
          ⟨outOff + j.val, by omega⟩
          (by simp [Fin.ext_iff]; have := houts _ (List.getElem_mem (by omega : j.val < outs.length)); omega)) q0 =
      fun i => if h : outOff ≤ i.val ∧ i.val < outOff + k then
        xor (q0 i) (q0 ⟨outs[i.val - outOff]'(by omega),
          by have := houts _ (List.getElem_mem (by omega : i.val - outOff < outs.length)); omega⟩)
      else q0 i := by
    intro k hk q0
    induction k generalizing q0 with
    | zero =>
      simp [evalRevList]
      funext i; rw [dif_neg (by omega)]
    | succ k ih =>
      rw [List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil, evalRevList_append,
        List.map_map]
      dsimp only [Function.comp_def, Fin.val_castSucc]
      rw [ih (by omega) q0]
      simp only [evalRevList, List.foldl_cons, List.foldl_nil, evalRev, Fin.val_last]
      funext i
      by_cases hi : i.val = outOff + k
      · have h1 : i = ⟨outOff + k, by omega⟩ := Fin.ext hi
        rw [h1, Function.update_self]
        dsimp only
        have hs : ¬ (outOff ≤ outOff + k ∧ outOff + k < outOff + k) := by omega
        have hs2 : ¬ (outOff ≤ outs[k]'(by omega) ∧ outs[k]'(by omega) < outOff + k) := by
          have := houts _ (List.getElem_mem (by omega : k < outs.length)); omega
        have hrhs : outOff ≤ outOff + k ∧ outOff + k < outOff + (k + 1) := by omega
        rw [dif_neg hs, dif_neg hs2, dif_pos hrhs]
        simp only [Nat.add_sub_cancel_left]
      · have hne : i ≠ ⟨outOff + k, by omega⟩ := fun h => hi (congrArg Fin.val h)
        rw [Function.update_of_ne hne]
        by_cases hlt : outOff ≤ i.val ∧ i.val < outOff + k
        · rw [dif_pos hlt, dif_pos ⟨hlt.1, by omega⟩]
        · rw [dif_neg hlt, dif_neg (by omega)]
  exact hstep outs.length le_rfl q

def bennettBitProg {totW : ℕ} (base : ℕ) (prog : List (ℕ × ℕ × ℕ)) (outs : List ℕ)
    (outOff : ℕ) (hbo : base + prog.length ≤ outOff) (houts : ∀ w ∈ outs, w < base + prog.length)
    (hlen : outOff + outs.length ≤ totW) (hv : progValid base prog) : List (RevGate totW) :=
  let fwd := compileBitProg base prog (by omega) hv
  fwd ++ copyOutRev outOff outs (fun w hw => lt_of_lt_of_le (houts w hw) hbo) hlen ++ fwd.reverse

lemma bennettBitProg_length_le {totW : ℕ} (base : ℕ) (prog : List (ℕ × ℕ × ℕ)) (outs : List ℕ)
    (outOff : ℕ) (hbo : base + prog.length ≤ outOff) (houts : ∀ w ∈ outs, w < base + prog.length)
    (hlen : outOff + outs.length ≤ totW) (hv : progValid base prog) :
    (bennettBitProg base prog outs outOff hbo houts hlen hv).length ≤ 4 * prog.length + outs.length := by
  unfold bennettBitProg
  simp only [List.length_append, List.length_reverse, copyOutRev, List.length_map, List.length_finRange]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (compileBitProg_length_le base prog _ hv) le_rfl)
    (compileBitProg_length_le base prog _ hv)) (by omega)

lemma evalRevList_bennettBitProg {totW : ℕ} (base : ℕ) (prog : List (ℕ × ℕ × ℕ)) (outs : List ℕ)
    (outOff : ℕ) (hbo : base + prog.length ≤ outOff) (houts : ∀ w ∈ outs, w < base + prog.length)
    (hlen : outOff + outs.length ≤ totW) (hv : progValid base prog) (q : Qubits totW)
    (hq : ∀ j : ℕ, base ≤ j → j < base + prog.length → ∀ hj : j < totW, q ⟨j, hj⟩ = false) :
    evalRevList (bennettBitProg base prog outs outOff hbo houts hlen hv) q =
      fun i => if h : outOff ≤ i.val ∧ i.val < outOff + outs.length then
        xor (q i) (evalBitProg base prog (fun t => if ht : t < totW then q ⟨t, ht⟩ else false)
          (outs[i.val - outOff]'(by omega)))
      else q i := by
  unfold bennettBitProg
  set fwd : List (RevGate totW) := compileBitProg base prog (by omega) hv
  set q1 : Qubits totW := evalRevList fwd q
  set q2 : Qubits totW := evalRevList (copyOutRev outOff outs (fun w hw => lt_of_lt_of_le (houts w hw) hbo) hlen) q1
  have hq1 : ∀ i : Fin totW, q1 i =
      evalBitProg base prog (fun t => if h : t < totW then q ⟨t, h⟩ else false) i.val :=
    evalRevList_compileBitProg base prog (by omega) hv q hq
  have hq2 : ∀ i : Fin totW, q2 i =
      if h : outOff ≤ i.val ∧ i.val < outOff + outs.length then
        xor (q i) (evalBitProg base prog (fun t => if ht : t < totW then q ⟨t, ht⟩ else false)
          (outs[i.val - outOff]'(by omega)))
      else q1 i := by
    intro i
    dsimp only [q2]
    rw [evalRevList_copyOutRev]
    dsimp only
    by_cases h : outOff ≤ i.val ∧ i.val < outOff + outs.length
    · rw [dif_pos h, dif_pos h, hq1 i, evalBitProg_ge base prog _ (by omega), dif_pos i.isLt]
      have hidx := houts _ (List.getElem_mem (by omega : i.val - outOff < outs.length))
      rw [hq1 ⟨outs[i.val - outOff]'(by omega), by omega⟩]
    · rw [dif_neg h, dif_neg h]
  have hq2_fwd : ∀ i : Fin totW,
      evalRevList fwd.reverse q2 i =
        if h : outOff ≤ i.val ∧ i.val < outOff + outs.length then q2 i
        else evalRevList fwd.reverse q1 i := by
    have hdiff : ∀ (c : List (RevGate totW)) (a b : Qubits totW),
        (∀ g ∈ c, match g with
          | .x t => ¬ (outOff ≤ t.val ∧ t.val < outOff + outs.length)
          | .cnot _ t _ => ¬ (outOff ≤ t.val ∧ t.val < outOff + outs.length)
          | .ccx _ _ t _ _ _ => ¬ (outOff ≤ t.val ∧ t.val < outOff + outs.length)) →
        (∀ g ∈ c, match g with
          | .x _ => True
          | .cnot c' _ _ => ¬ (outOff ≤ c'.val ∧ c'.val < outOff + outs.length)
          | .ccx a' b' _ _ _ _ => ¬ (outOff ≤ a'.val ∧ a'.val < outOff + outs.length) ∧
              ¬ (outOff ≤ b'.val ∧ b'.val < outOff + outs.length)) →
        (∀ i : Fin totW, ¬ (outOff ≤ i.val ∧ i.val < outOff + outs.length) → a i = b i) →
        ∀ i : Fin totW,
          evalRevList c a i =
            if outOff ≤ i.val ∧ i.val < outOff + outs.length then a i else evalRevList c b i := by
      intro c a b hnotgt hnocrl heq
      induction c generalizing a b with
      | nil =>
        intro i; simp only [evalRevList, List.foldl_nil]
        split_ifs with h
        · rfl
        · exact heq i h
      | cons g gs ih =>
        have hg1 := hnotgt g (by simp)
        have hg2 := hnocrl g (by simp)
        have hstep_eq : ∀ i : Fin totW, ¬ (outOff ≤ i.val ∧ i.val < outOff + outs.length) →
            evalRev g a i = evalRev g b i := by
          intro i hi
          cases g with
          | x t =>
            simp only [evalRev]; by_cases hit : i = t
            · subst hit; simp [heq i hi]
            · simp [hit, heq i hi]
          | cnot c' t h =>
            simp only [evalRev]; by_cases hit : i = t
            · subst hit; simp [heq i hi, heq c' hg2]
            · simp [hit, heq i hi]
          | ccx a' b' t hab hat hbt =>
            simp only [evalRev]; by_cases hit : i = t
            · subst hit; simp [heq i hi, heq a' hg2.1, heq b' hg2.2]
            · simp [hit, heq i hi]
        have hstay : ∀ i : Fin totW, (outOff ≤ i.val ∧ i.val < outOff + outs.length) →
            evalRev g a i = a i := by
          intro i hi
          cases g with
          | x t =>
            have hne : i ≠ t := fun heq' => hg1 (heq' ▸ hi)
            simp [evalRev, hne]
          | cnot c' t h =>
            have hne : i ≠ t := fun heq' => hg1 (heq' ▸ hi)
            simp [evalRev, hne]
          | ccx a' b' t _ _ _ =>
            have hne : i ≠ t := fun heq' => hg1 (heq' ▸ hi)
            simp [evalRev, hne]
        intro i
        simp only [evalRevList, List.foldl_cons]
        change evalRevList gs (evalRev g a) i =
          if outOff ≤ i.val ∧ i.val < outOff + outs.length then a i else evalRevList gs (evalRev g b) i
        rw [ih (evalRev g a) (evalRev g b)
          (fun g' hg' => hnotgt g' (by simp [hg'])) (fun g' hg' => hnocrl g' (by simp [hg']))
          hstep_eq i]
        split_ifs with h
        · exact hstay i h
        · rfl
    have hfwd_wires : ∀ g ∈ fwd.reverse,
        (match g with
          | .x t => ¬ (outOff ≤ t.val ∧ t.val < outOff + outs.length)
          | .cnot _ t _ => ¬ (outOff ≤ t.val ∧ t.val < outOff + outs.length)
          | .ccx _ _ t _ _ _ => ¬ (outOff ≤ t.val ∧ t.val < outOff + outs.length)) ∧
        (match g with
          | .x _ => True
          | .cnot c' _ _ => ¬ (outOff ≤ c'.val ∧ c'.val < outOff + outs.length)
          | .ccx a' b' _ _ _ _ => ¬ (outOff ≤ a'.val ∧ a'.val < outOff + outs.length) ∧
              ¬ (outOff ≤ b'.val ∧ b'.val < outOff + outs.length)) := by
      have haux : ∀ (b' : ℕ) (p' : List (ℕ × ℕ × ℕ)) (hl' : b' + p'.length ≤ totW)
          (hv' : progValid b' p') (hb' : b' + p'.length ≤ outOff),
          ∀ g ∈ compileBitProg b' p' hl' hv',
            (match g with
              | .x t => t.val < outOff
              | .cnot c' t _ => t.val < outOff ∧ c'.val < outOff
              | .ccx a' b'' t _ _ _ => t.val < outOff ∧ a'.val < outOff ∧ b''.val < outOff) := by
        intro b' p' hl' hv' hb' g hg
        induction p' generalizing b' with
        | nil => simp [compileBitProg] at hg
        | cons op rest ih' =>
          simp only [List.length_cons] at hb' hl'
          simp only [compileBitProg, List.mem_append] at hg
          rcases hg with hg | hg
          · unfold compileBitOp at hg
            dsimp only at hg
            have hb_out : b' < outOff := by omega
            have h1_out : op.2.1 < outOff := lt_trans hv'.1 hb_out
            have h2_out : op.2.2 < outOff := lt_trans hv'.2.1 hb_out
            by_cases h0 : op.1 = 0
            · simp [h0] at hg
            · by_cases h1 : op.1 = 1
              · simp [h0, h1] at hg; subst hg; exact hb_out
              · by_cases h2 : op.1 = 2
                · simp [h0, h1, h2] at hg
                  rcases hg with rfl | rfl
                  · exact hb_out
                  · exact ⟨hb_out, h1_out⟩
                · by_cases h3 : op.1 = 3
                  · simp [h0, h1, h2, h3] at hg
                    rcases hg with rfl | rfl
                    · exact ⟨hb_out, h1_out⟩
                    · exact ⟨hb_out, h2_out⟩
                  · simp only [h0, h1, h2, h3, ↓reduceIte] at hg
                    split_ifs at hg <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
                      subst hg
                    · exact ⟨hb_out, h1_out⟩
                    · exact ⟨hb_out, h1_out, h2_out⟩
          · exact ih' (b' + 1) (by omega) hv'.2.2 (by omega) hg
      intro g hg
      rw [List.mem_reverse] at hg
      have hlt := haux base prog (by omega) hv hbo g hg
      cases g with
      | x t => exact ⟨fun h => by simp only at hlt; omega, trivial⟩
      | cnot c' t _ => exact ⟨fun h => by simp only at hlt; omega, fun h => by simp only at hlt; omega⟩
      | ccx a' b' t _ _ _ =>
        exact ⟨fun h => by simp only at hlt; omega,
          ⟨fun h => by simp only at hlt; omega, fun h => by simp only at hlt; omega⟩⟩
    exact hdiff fwd.reverse q2 q1 (fun g hg => (hfwd_wires g hg).1)
      (fun g hg => (hfwd_wires g hg).2) (fun i hi => by rw [hq2 i, dif_neg hi])
  rw [evalRevList_append, evalRevList_append]
  funext i
  change evalRevList fwd.reverse q2 i = _
  rw [hq2_fwd i]
  by_cases h : outOff ≤ i.val ∧ i.val < outOff + outs.length
  · rw [dif_pos h, dif_pos h, hq2 i, dif_pos h]
  · rw [dif_neg h, dif_neg h]
    change evalRevList fwd.reverse (evalRevList fwd q) i = q i
    rw [evalRevList_reverse]

def copyOutRevDisj {totW : ℕ} (outOff : ℕ) (outs : List ℕ)
    (hdisj : ∀ w ∈ outs, w < totW ∧ ¬ (outOff ≤ w ∧ w < outOff + outs.length))
    (hlen : outOff + outs.length ≤ totW) : List (RevGate totW) :=
  (List.finRange outs.length).map fun j =>
    RevGate.cnot ⟨outs[j.val], (hdisj _ (List.getElem_mem j.isLt)).1⟩
      ⟨outOff + j.val, by omega⟩
      (by simp [Fin.ext_iff]; have := (hdisj _ (List.getElem_mem j.isLt)).2; omega)

lemma evalRevList_copyOutRevDisj {totW : ℕ} (outOff : ℕ) (outs : List ℕ)
    (hdisj : ∀ w ∈ outs, w < totW ∧ ¬ (outOff ≤ w ∧ w < outOff + outs.length))
    (hlen : outOff + outs.length ≤ totW) (q : Qubits totW) :
    evalRevList (copyOutRevDisj outOff outs hdisj hlen) q =
      fun i => if h : outOff ≤ i.val ∧ i.val < outOff + outs.length then
        xor (q i) (q ⟨outs[i.val - outOff]'(by omega),
          (hdisj _ (List.getElem_mem (by omega : i.val - outOff < outs.length))).1⟩)
      else q i := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ outs.length) (q0 : Qubits totW),
      evalRevList ((List.finRange k).map fun j =>
        RevGate.cnot ⟨outs[j.val]'(by omega), (hdisj _ (List.getElem_mem (by omega : j.val < outs.length))).1⟩
          ⟨outOff + j.val, by omega⟩
          (by simp [Fin.ext_iff]; have := (hdisj _ (List.getElem_mem (by omega : j.val < outs.length))).2; omega)) q0 =
      fun i => if h : outOff ≤ i.val ∧ i.val < outOff + k then
        xor (q0 i) (q0 ⟨outs[i.val - outOff]'(by omega),
          (hdisj _ (List.getElem_mem (by omega : i.val - outOff < outs.length))).1⟩)
      else q0 i := by
    intro k hk q0
    induction k generalizing q0 with
    | zero =>
      simp [evalRevList]; funext i; rw [dif_neg (by omega)]
    | succ k ih =>
      rw [List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil, evalRevList_append,
        List.map_map]
      dsimp only [Function.comp_def, Fin.val_castSucc]
      rw [ih (by omega) q0]
      simp only [evalRevList, List.foldl_cons, List.foldl_nil, evalRev, Fin.val_last]
      funext i
      by_cases hi : i.val = outOff + k
      · have h1 : i = ⟨outOff + k, by omega⟩ := Fin.ext hi
        rw [h1, Function.update_self]
        dsimp only
        have hs : ¬ (outOff ≤ outOff + k ∧ outOff + k < outOff + k) := by omega
        have hs2 : ¬ (outOff ≤ outs[k]'(by omega) ∧ outs[k]'(by omega) < outOff + k) := by
          have := (hdisj _ (List.getElem_mem (by omega : k < outs.length))).2; omega
        have hrhs : outOff ≤ outOff + k ∧ outOff + k < outOff + (k + 1) := by omega
        rw [dif_neg hs, dif_neg hs2, dif_pos hrhs]
        simp only [Nat.add_sub_cancel_left]
      · have hne : i ≠ ⟨outOff + k, by omega⟩ := fun h => hi (congrArg Fin.val h)
        rw [Function.update_of_ne hne]
        by_cases hlt : outOff ≤ i.val ∧ i.val < outOff + k
        · rw [dif_pos hlt, dif_pos ⟨hlt.1, by omega⟩]
        · rw [dif_neg hlt, dif_neg (by omega)]
  exact hstep outs.length le_rfl q


/-! ### Part 1d: Disjoint-Output `Bennett` BitProg Compiler (`bennettBitProgDisj`) -/

def progValidDisj (m outsLen base : ℕ) : List (ℕ × ℕ × ℕ) → Prop
  | [] => True
  | op :: rest =>
      op.2.1 < base ∧ ¬ (m ≤ op.2.1 ∧ op.2.1 < m + outsLen) ∧
      op.2.2 < base ∧ ¬ (m ≤ op.2.2 ∧ op.2.2 < m + outsLen) ∧
      progValidDisj m outsLen (base + 1) rest

lemma progValidDisj_of_forall (m outsLen base : ℕ) (prog : List (ℕ × ℕ × ℕ))
    (h : ∀ j (hj : j < prog.length),
      prog[j].2.1 < base + j ∧ ¬ (m ≤ prog[j].2.1 ∧ prog[j].2.1 < m + outsLen) ∧
      prog[j].2.2 < base + j ∧ ¬ (m ≤ prog[j].2.2 ∧ prog[j].2.2 < m + outsLen)) :
    progValidDisj m outsLen base prog := by
  induction prog generalizing base with
  | nil => trivial
  | cons op rest ih =>
      have h0 := h 0 (by simp)
      refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, ih (base + 1) fun j hj => ?_⟩
      have hj' := h (j + 1) (by simp only [List.length_cons] at hj ⊢; omega)
      simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using hj'

lemma progValidDisj_to_progValid {m outsLen base : ℕ} {prog : List (ℕ × ℕ × ℕ)}
    (hv : progValidDisj m outsLen base prog) : progValid base prog := by
  induction prog generalizing base with
  | nil => trivial
  | cons op rest ih => exact ⟨hv.1, hv.2.2.1, ih hv.2.2.2.2⟩

def bennettBitProgDisj {totW : ℕ} (m base : ℕ) (prog : List (ℕ × ℕ × ℕ)) (outs : List ℕ)
    (hm_base : m + outs.length ≤ base)
    (houts : ∀ w ∈ outs, w < base + prog.length ∧ ¬ (m ≤ w ∧ w < m + outs.length))
    (hbt : base + prog.length ≤ totW)
    (hv : progValidDisj m outs.length base prog) : List (RevGate totW) :=
  let fwd := compileBitProg base prog hbt (progValidDisj_to_progValid hv)
  fwd ++ copyOutRevDisj m outs (fun w hw => ⟨by have := (houts w hw).1; omega, (houts w hw).2⟩)
    (by omega) ++ fwd.reverse

lemma compileRev_compileBitProg_length_le {totW : ℕ} (base : ℕ) (prog : List (ℕ × ℕ × ℕ))
    (hbt : base + prog.length ≤ totW) (hv : progValid base prog) :
    (compileRev (compileBitProg base prog hbt hv)).length ≤ 24 * prog.length := by
  induction prog generalizing base with
  | nil => simp [compileBitProg, compileRev]
  | cons op rest ih =>
      simp only [compileBitProg, compileRev, List.flatMap_append, List.length_append, List.length_cons]
      have hb : base < totW := by simp only [List.length_cons] at hbt; omega
      have hop : ((compileBitOp base op hb hv.1 hv.2.1).flatMap compileRevGate).length ≤ 24 := by
        unfold compileBitOp; dsimp only
        split_ifs <;> simp [compileRevGate, mapCirc] <;> decide
      have hlen' : base + 1 + rest.length ≤ totW := by simp only [List.length_cons] at hbt; omega
      have ih' := ih (base + 1) hlen' hv.2.2
      change ((compileBitOp base op hb hv.1 hv.2.1).flatMap compileRevGate).length +
        (compileRev (compileBitProg (base + 1) rest hlen' hv.2.2)).length ≤ 24 * (rest.length + 1)
      omega

lemma compileRev_bennettBitProgDisj_length_le {totW : ℕ} (m base : ℕ)
    (prog : List (ℕ × ℕ × ℕ)) (outs : List ℕ)
    (hm_base : m + outs.length ≤ base)
    (houts : ∀ w ∈ outs, w < base + prog.length ∧ ¬ (m ≤ w ∧ w < m + outs.length))
    (hbt : base + prog.length ≤ totW)
    (hv : progValidDisj m outs.length base prog) :
    (compileRev (bennettBitProgDisj m base prog outs hm_base houts hbt hv)).length ≤
      24 * (2 * prog.length + outs.length) := by
  unfold bennettBitProgDisj compileRev
  simp only [List.flatMap_append, List.length_append]
  have hfwd := compileRev_compileBitProg_length_le base prog hbt (progValidDisj_to_progValid hv)
  have hrev_len : ∀ (c : List (RevGate totW)),
      (c.reverse.flatMap compileRevGate).length = (c.flatMap compileRevGate).length := fun c => by
    induction c with
    | nil => simp
    | cons g gs ih => simp [ih]; ring
  have hcopy_len : ∀ (h1 : ∀ w ∈ outs, w < totW ∧ ¬(m ≤ w ∧ w < m + outs.length))
      (h2 : m + outs.length ≤ totW),
      ((copyOutRevDisj m outs h1 h2).flatMap compileRevGate).length = outs.length := fun h1 h2 => by
    unfold copyOutRevDisj
    have hfl : ∀ (f : Fin outs.length → RevGate totW) (hf : ∀ a, (compileRevGate (f a)).length = 1)
        (ls : List (Fin outs.length)), ((ls.map f).flatMap compileRevGate).length = ls.length := fun f hf ls => by
      induction ls with
      | nil => simp
      | cons a _ ih => simp [List.flatMap_cons, hf a, ih]; omega
    rw [hfl _ (fun _ => rfl), List.length_finRange]
  rw [hrev_len]
  change (compileRev (compileBitProg base prog hbt (progValidDisj_to_progValid hv))).length +
    ((copyOutRevDisj m outs (fun w hw => ⟨by have := (houts w hw).1; omega, (houts w hw).2⟩)
      (by omega)).flatMap compileRevGate).length +
    (compileRev (compileBitProg base prog hbt (progValidDisj_to_progValid hv))).length ≤
    24 * (2 * prog.length + outs.length)
  rw [hcopy_len]
  omega

lemma evalRevList_bennettBitProgDisj {totW : ℕ} (m base : ℕ)
    (prog : List (ℕ × ℕ × ℕ)) (outs : List ℕ)
    (hm_base : m + outs.length ≤ base)
    (houts : ∀ w ∈ outs, w < base + prog.length ∧ ¬ (m ≤ w ∧ w < m + outs.length))
    (hbt : base + prog.length ≤ totW)
    (hv : progValidDisj m outs.length base prog) (q : Qubits totW)
    (hq : ∀ j : ℕ, base ≤ j → j < base + prog.length → ∀ hj : j < totW, q ⟨j, hj⟩ = false) :
    evalRevList (bennettBitProgDisj m base prog outs hm_base houts hbt hv) q =
      fun i => if h : m ≤ i.val ∧ i.val < m + outs.length then
        xor (q i) (evalBitProg base prog (fun t => if ht : t < totW then q ⟨t, ht⟩ else false)
          (outs[i.val - m]'(by omega)))
      else q i := by
  unfold bennettBitProgDisj
  set fwd : List (RevGate totW) := compileBitProg base prog hbt (progValidDisj_to_progValid hv)
  set q1 : Qubits totW := evalRevList fwd q
  set q2 : Qubits totW := evalRevList (copyOutRevDisj m outs _ (by omega)) q1
  have hq1 : ∀ i : Fin totW, q1 i =
      evalBitProg base prog (fun t => if h : t < totW then q ⟨t, h⟩ else false) i.val :=
    evalRevList_compileBitProg base prog hbt (progValidDisj_to_progValid hv) q hq
  have hq2 : ∀ i : Fin totW, q2 i =
      if h : m ≤ i.val ∧ i.val < m + outs.length then
        xor (q i) (evalBitProg base prog (fun t => if ht : t < totW then q ⟨t, ht⟩ else false)
          (outs[i.val - m]'(by omega)))
      else q1 i := by
    intro i; dsimp only [q2]; rw [evalRevList_copyOutRevDisj]; dsimp only
    by_cases h : m ≤ i.val ∧ i.val < m + outs.length
    · rw [dif_pos h, dif_pos h, hq1 i, evalBitProg_lt base prog _ (by omega), dif_pos i.isLt]
      have hidx := (houts _ (List.getElem_mem (by omega : i.val - m < outs.length))).1
      rw [hq1 ⟨outs[i.val - m]'(by omega), by omega⟩]
    · rw [dif_neg h, dif_neg h]
  have hq2_fwd : ∀ i : Fin totW,
      evalRevList fwd.reverse q2 i =
        if h : m ≤ i.val ∧ i.val < m + outs.length then q2 i
        else evalRevList fwd.reverse q1 i := by
    have hdiff : ∀ (c : List (RevGate totW)) (a b : Qubits totW),
        (∀ g ∈ c, match g with
          | .x t => ¬ (m ≤ t.val ∧ t.val < m + outs.length)
          | .cnot _ t _ => ¬ (m ≤ t.val ∧ t.val < m + outs.length)
          | .ccx _ _ t _ _ _ => ¬ (m ≤ t.val ∧ t.val < m + outs.length)) →
        (∀ g ∈ c, match g with
          | .x _ => True
          | .cnot c' _ _ => ¬ (m ≤ c'.val ∧ c'.val < m + outs.length)
          | .ccx a' b' _ _ _ _ => ¬ (m ≤ a'.val ∧ a'.val < m + outs.length) ∧
              ¬ (m ≤ b'.val ∧ b'.val < m + outs.length)) →
        (∀ i : Fin totW, ¬ (m ≤ i.val ∧ i.val < m + outs.length) → a i = b i) →
        ∀ i : Fin totW,
          evalRevList c a i =
            if m ≤ i.val ∧ i.val < m + outs.length then a i else evalRevList c b i := by
      intro c a b hnotgt hnocrl heq
      induction c generalizing a b with
      | nil =>
        intro i; simp only [evalRevList, List.foldl_nil]
        split_ifs with h <;> [rfl; exact heq i h]
      | cons g gs ih =>
        have hg1 := hnotgt g (by simp); have hg2 := hnocrl g (by simp)
        have hstep_eq : ∀ i : Fin totW, ¬ (m ≤ i.val ∧ i.val < m + outs.length) →
            evalRev g a i = evalRev g b i := by
          intro i hi; cases g with
          | x t =>
            simp only [evalRev]; by_cases hit : i = t
            · subst hit; simp [heq i hi]
            · simp [hit, heq i hi]
          | cnot c' t h =>
            simp only [evalRev]; by_cases hit : i = t
            · subst hit; simp [heq i hi, heq c' hg2]
            · simp [hit, heq i hi]
          | ccx a' b' t _ _ _ =>
            simp only [evalRev]; by_cases hit : i = t
            · subst hit; simp [heq i hi, heq a' hg2.1, heq b' hg2.2]
            · simp [hit, heq i hi]
        have hstay : ∀ i : Fin totW, (m ≤ i.val ∧ i.val < m + outs.length) →
            evalRev g a i = a i := by
          intro i hi; cases g with
          | x t => have hne : i ≠ t := fun h => hg1 (h ▸ hi); simp [evalRev, hne]
          | cnot c' t _ => have hne : i ≠ t := fun h => hg1 (h ▸ hi); simp [evalRev, hne]
          | ccx a' b' t _ _ _ => have hne : i ≠ t := fun h => hg1 (h ▸ hi); simp [evalRev, hne]
        intro i; simp only [evalRevList, List.foldl_cons]
        change evalRevList gs (evalRev g a) i =
          if m ≤ i.val ∧ i.val < m + outs.length then a i else evalRevList gs (evalRev g b) i
        rw [ih (evalRev g a) (evalRev g b)
          (fun g' hg' => hnotgt g' (by simp [hg'])) (fun g' hg' => hnocrl g' (by simp [hg']))
          hstep_eq i]
        split_ifs with h <;> [exact hstay i h; rfl]
    have hfwd_wires : ∀ g ∈ fwd.reverse,
        (match g with
          | .x t => ¬ (m ≤ t.val ∧ t.val < m + outs.length)
          | .cnot _ t _ => ¬ (m ≤ t.val ∧ t.val < m + outs.length)
          | .ccx _ _ t _ _ _ => ¬ (m ≤ t.val ∧ t.val < m + outs.length)) ∧
        (match g with
          | .x _ => True
          | .cnot c' _ _ => ¬ (m ≤ c'.val ∧ c'.val < m + outs.length)
          | .ccx a' b' _ _ _ _ => ¬ (m ≤ a'.val ∧ a'.val < m + outs.length) ∧
              ¬ (m ≤ b'.val ∧ b'.val < m + outs.length)) := by
      have haux : ∀ (b' : ℕ) (p' : List (ℕ × ℕ × ℕ)) (hl' : b' + p'.length ≤ totW)
          (hv' : progValidDisj m outs.length b' p') (hb' : m + outs.length ≤ b'),
          ∀ g ∈ compileBitProg b' p' hl' (progValidDisj_to_progValid hv'),
            (match g with
              | .x t => ¬ (m ≤ t.val ∧ t.val < m + outs.length)
              | .cnot _ t _ => ¬ (m ≤ t.val ∧ t.val < m + outs.length)
              | .ccx _ _ t _ _ _ => ¬ (m ≤ t.val ∧ t.val < m + outs.length)) ∧
            (match g with
              | .x _ => True
              | .cnot c' _ _ => ¬ (m ≤ c'.val ∧ c'.val < m + outs.length)
              | .ccx a' b'' _ _ _ _ => ¬ (m ≤ a'.val ∧ a'.val < m + outs.length) ∧
                  ¬ (m ≤ b''.val ∧ b''.val < m + outs.length)) := by
        intro b' p' hl' hv' hb' g hg
        induction p' generalizing b' with
        | nil => simp [compileBitProg] at hg
        | cons op rest ih' =>
          simp only [List.length_cons] at hl'
          simp only [compileBitProg, List.mem_append] at hg
          rcases hg with hg | hg
          · unfold compileBitOp at hg; dsimp only at hg
            have htb : ¬ (m ≤ b' ∧ b' < m + outs.length) := by omega
            have h1d : ¬ (m ≤ op.2.1 ∧ op.2.1 < m + outs.length) := hv'.2.1
            have h2d : ¬ (m ≤ op.2.2 ∧ op.2.2 < m + outs.length) := hv'.2.2.2.1
            by_cases h0 : op.1 = 0
            · simp [h0] at hg
            · by_cases h1 : op.1 = 1
              · simp [h0, h1] at hg; subst hg; exact ⟨htb, trivial⟩
              · by_cases h2 : op.1 = 2
                · simp [h0, h1, h2] at hg; rcases hg with rfl | rfl <;> [exact ⟨htb, trivial⟩; exact ⟨htb, h1d⟩]
                · by_cases h3 : op.1 = 3
                  · simp [h0, h1, h2, h3] at hg; rcases hg with rfl | rfl <;> [exact ⟨htb, h1d⟩; exact ⟨htb, h2d⟩]
                  · simp only [h0, h1, h2, h3, ↓reduceIte] at hg
                    split_ifs at hg <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
                      subst hg <;> [exact ⟨htb, h1d⟩; exact ⟨htb, ⟨h1d, h2d⟩⟩]
          · exact ih' (b' + 1) (by omega) hv'.2.2.2.2 (by omega) hg
      intro g hg; rw [List.mem_reverse] at hg
      exact haux base prog hbt hv hm_base g hg
    exact hdiff fwd.reverse q2 q1 (fun g hg => (hfwd_wires g hg).1)
      (fun g hg => (hfwd_wires g hg).2) (fun i hi => by rw [hq2 i, dif_neg hi])
  rw [evalRevList_append, evalRevList_append]; funext i
  change evalRevList fwd.reverse q2 i = _
  rw [hq2_fwd i]
  by_cases h : m ≤ i.val ∧ i.val < m + outs.length
  · rw [dif_pos h, dif_pos h, hq2 i, dif_pos h]
  · rw [dif_neg h, dif_neg h]
    change evalRevList fwd.reverse (evalRevList fwd q) i = q i
    rw [evalRevList_reverse]

lemma foldl_eq_evalBitProg (base : ℕ) (prog : List (ℕ × ℕ × ℕ)) (st : ℕ → Bool) :
    (prog.foldl
      (fun (acc : ℕ × (ℕ → Bool)) (g : ℕ × ℕ × ℕ) =>
        (acc.1 + 1, fun i => if i = acc.1 then
          (if g.1 = 0 then false else if g.1 = 1 then true
           else if g.1 = 2 then !acc.2 g.2.1
           else if g.1 = 3 then xor (acc.2 g.2.1) (acc.2 g.2.2)
           else acc.2 g.2.1 && acc.2 g.2.2) else acc.2 i))
      (base, st)).2 = evalBitProg base prog st := by
  induction prog generalizing base st with
  | nil => rfl
  | cons op rest ih => exact ih (base + 1) _

/-! ### Part 2: `PolyTimeComputable` Compiler for `shorDlog_bitProg_bennett_poly` -/

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem nat_add_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x + g x) := Poly.comp Poly.nat_add (Poly.pair hf hg)
@[fun_prop] theorem nat_sub_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x - g x) := Poly.comp Poly.nat_sub (Poly.pair hf hg)
@[fun_prop] theorem nat_mul_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x * g x) := Poly.comp Poly.nat_mul (Poly.pair hf hg)
@[fun_prop] theorem bool_not_comp {α : Type} [Coding α] {p : α → Bool} (hp : Poly p) :
    Poly (fun x => !p x) := Poly.comp Poly.bool_not hp
@[fun_prop] theorem bool_and_comp {α : Type} [Coding α] {p q : α → Bool} (hp : Poly p) (hq : Poly q) :
    Poly (fun x => p x && q x) := Poly.comp Poly.bool_and (Poly.pair hp hq)
@[fun_prop] theorem list_length_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} (hxs : Poly xs) : Poly (fun x => (xs x).length) :=
  Poly.comp Poly.list_length hxs
@[fun_prop] theorem list_indices_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} (hxs : Poly xs) : Poly (fun x => List.range (xs x).length) :=
  Poly.comp (f := fun ys : List β => List.range ys.length) Poly.list_indices hxs
@[fun_prop] theorem list_cons_comp {α β : Type} [Coding α] [Coding β] {a : α → β} {xs : α → List β}
    (ha : Poly a) (hxs : Poly xs) : Poly (fun x => a x :: xs x) :=
  Poly.comp Poly.list_cons (Poly.pair ha hxs)
@[fun_prop] theorem list_append_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs ys : α → List β} (hx : Poly xs) (hy : Poly ys) : Poly (fun x => xs x ++ ys x) :=
  Poly.comp Poly.list_append (Poly.pair hx hy)
@[fun_prop] theorem list_zip_comp {α β γ : Type} [Coding α] [Coding β] [Coding γ] [Inhabited β] [Inhabited γ]
    {xs : α → List β} {ys : α → List γ} (hx : Poly xs) (hy : Poly ys) :
    Poly (fun x => (xs x).zip (ys x)) :=
  Poly.comp Poly.list_zip (Poly.pair hx hy)
@[fun_prop] theorem list_reverse_poly {α : Type} [Coding α] [Inhabited α] :
    Poly (List.reverse : List α → List α) := ⟨PolyProgram.listReverse enc default⟩
@[fun_prop] theorem list_reverse_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} (hxs : Poly xs) : Poly (fun x => (xs x).reverse) :=
  Poly.comp list_reverse_poly hxs
@[fun_prop] theorem list_take_poly {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake enc default⟩
@[fun_prop] theorem list_take_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} {n : α → ℕ} (hxs : Poly xs) (hn : Poly n) : Poly (fun x => (xs x).take (n x)) :=
  Poly.comp list_take_poly (Poly.pair hxs hn)
@[fun_prop] theorem list_drop_poly {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.drop x.2) := ⟨PolyProgram.listDrop enc default⟩
@[fun_prop] theorem list_drop_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} {n : α → ℕ} (hxs : Poly xs) (hn : Poly n) : Poly (fun x => (xs x).drop (n x)) :=
  Poly.comp list_drop_poly (Poly.pair hxs hn)
@[fun_prop] theorem list_tail_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} (hxs : Poly xs) : Poly (fun x => (xs x).tail) :=
  Poly.comp Poly.list_tail hxs
@[fun_prop] theorem word_value_poly : Poly Word.value := ⟨BooleanLists.valueProgram⟩
@[fun_prop] theorem word_value_comp {α : Type} [Coding α] {xs : α → List Bool} (hxs : Poly xs) :
    Poly (fun x => Word.value (xs x)) := Poly.comp word_value_poly hxs

private lemma polyTime_of_poly {f : Str → Str} (hf : Poly f) : PolyTimeComputable f := by
  rcases hf with ⟨P⟩
  let Ppost : PolyProgram id id f := (BooleanLists.packProgram.comp P).comp BooleanLists.unpackProgram
  rcases QuantumMaxCutEnergy.tm2_of_polyprogram Ppost with ⟨M⟩
  exact ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun x => M.outputsFun x
  }⟩

private lemma polyTime_comp {f g : Str → Str} (hf : PolyTimeComputable f) (hg : PolyTimeComputable g) :
    PolyTimeComputable (g ∘ f) := by
  rcases hf with ⟨Mf⟩
  rcases hg with ⟨Mg⟩
  rcases Turing.TM2ComputableInPolyTime.comp_of_polytime Mf Mg with ⟨M⟩
  exact ⟨M⟩

def falseIdxs (xs : List Bool) : List ℕ :=
  ((xs.zip (List.range xs.length)).filter (fun p => !p.1)).map Prod.snd

@[fun_prop] theorem falseIdxs_poly : Poly falseIdxs := by
  unfold falseIdxs; fun_prop

def diffsIdxs (idxs : List ℕ) : List ℕ :=
  (List.range idxs.length).map fun r =>
    if r = 0 then idxs[0]?.getD 0 else idxs[r]?.getD 0 - idxs[r - 1]?.getD 0 - 1

def decodeEncNats (xs : List Bool) : List ℕ := diffsIdxs (falseIdxs xs)

@[fun_prop] theorem decodeEncNats_poly : Poly decodeEncNats := by
  unfold decodeEncNats diffsIdxs; fun_prop

lemma falseIdxs_append (xs ys : List Bool) :
    falseIdxs (xs ++ ys) = falseIdxs xs ++ (falseIdxs ys).map (xs.length + ·) := by
  unfold falseIdxs
  rw [List.length_append, List.range_add, List.zip_append (by simp), List.filter_append, List.map_append]
  congr 1
  rw [List.zip_map_right, List.filter_map, List.map_map, List.map_map]
  congr 1

lemma falseIdxs_encNat_append (n : ℕ) (ys : List Bool) :
    falseIdxs (encNat n ++ ys) = n :: (falseIdxs ys).map (n + 1 + ·) := by
  rw [falseIdxs_append]
  have hrep : falseIdxs (encNat n) = [n] := by
    unfold falseIdxs encNat
    have hr : List.range (List.replicate n true ++ [false]).length = List.range n ++ [n] := by
      simp [List.range_succ]
    rw [hr, show (List.replicate n true ++ [false]).zip (List.range n ++ [n]) =
        (List.replicate n true).zip (List.range n) ++ [(false, n)] from
      List.zip_append (by simp)]
    rw [List.filter_append]
    have hnone : ((List.replicate n true).zip (List.range n)).filter (fun p => !p.1) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      have := List.of_mem_zip hp
      simp_all
    simp [hnone]
  rw [hrep]
  simp [encNat]

lemma diffsIdxs_cons (a : ℕ) (rest : List ℕ) :
    diffsIdxs (a :: rest.map (a + 1 + ·)) = a :: diffsIdxs rest := by
  unfold diffsIdxs
  rw [List.length_cons, List.length_map, List.range_succ_eq_map, List.map_cons]
  simp only [↓reduceIte, List.getElem?_cons_zero, Option.getD_some, List.map_map]
  congr 1
  refine List.map_congr_left fun r hr => ?_
  simp only [Function.comp_def, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  cases r with
  | zero =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_map]
      cases rest[0]? with
      | none => simp
      | some v => simp; omega
  | succ r =>
      simp only [List.getElem?_cons_succ, List.getElem?_map]
      cases h1 : rest[r + 1]? <;> cases h2 : rest[r]? <;> simp_all <;> omega

lemma decodeEncNats_map_encNat (ns : List ℕ) :
    decodeEncNats ((ns.map encNat).flatten) = ns := by
  induction ns with
  | nil => simp [decodeEncNats, diffsIdxs, falseIdxs]
  | cons n ns ih =>
      simp only [List.map_cons, List.flatten_cons, decodeEncNats, falseIdxs_encNat_append, diffsIdxs_cons]
      exact congrArg (n :: ·) ih

abbrev RawInstr := ℕ × ℕ × ℕ
abbrev DecSt := ((ℕ × ℕ) × ℕ) × List RawInstr

def decRawStep (st : DecSt) (x : ℕ) : DecSt :=
  let a := st.1.1.1
  let op := st.1.1.2
  let mode := st.1.2
  if mode = 0 then (((0, x), 1), st.2)
  else if mode = 1 then
    if op ≤ 3 then (((0, 0), 0), (op, x, 0) :: st.2)
    else (((x, op), 2), st.2)
  else (((0, 0), 0), (op, a, x) :: st.2)

@[fun_prop] theorem decRawStep_poly : Poly (fun p : DecSt × ℕ => decRawStep p.1 p.2) := by
  unfold decRawStep; fun_prop

@[fun_prop] theorem decRawFold_poly : Poly (fun p : List ℕ × DecSt => p.1.foldl decRawStep p.2) := by
  refine ⟨PolyProgram.listFoldLinear decRawStep_poly.program 0 10 (fun st x => ?_)⟩
  change (enc (decRawStep st x)).length ≤ (enc st).length + 10 * (2 * (enc x).length + 1)
  have h0 : ((0 : ℕ).bits).length = 0 := rfl
  have h1 : ((1 : ℕ).bits).length = 1 := rfl
  have h2 : ((2 : ℕ).bits).length = 2 := rfl
  by_cases hm0 : st.1.2 = 0
  · simp only [decRawStep, hm0, ↓reduceIte, enc, Coding.encode, encodePair_length, h0, h1]
    omega
  · by_cases hm1 : st.1.2 = 1
    · by_cases hop : st.1.1.2 ≤ 3
      · simp only [decRawStep, hm1, hop, show (1 : ℕ) ≠ 0 from Nat.one_ne_zero,
          ↓reduceIte, enc, Coding.encode, encodePair_length, EncodedList.cons_length, h0]
        omega
      · simp only [decRawStep, hm1, hop, show (1 : ℕ) ≠ 0 from Nat.one_ne_zero,
          ↓reduceIte, enc, Coding.encode, encodePair_length, h2]
        omega
    · simp only [decRawStep, hm0, hm1, ↓reduceIte, enc, Coding.encode, encodePair_length,
        EncodedList.cons_length, h0]
      omega

@[fun_prop] theorem decRawFold_poly_comp {α : Type} [Coding α]
    {ns : α → List ℕ} {init : α → DecSt} (hns : Poly ns) (hi : Poly init) :
    Poly (fun a => (ns a).foldl decRawStep (init a)) :=
  Poly.comp (f := fun p : List ℕ × DecSt => p.1.foldl decRawStep p.2) decRawFold_poly (Poly.pair hns hi)

def decodeRawInstrs (ns : List ℕ) : List RawInstr :=
  (ns.foldl decRawStep (((0, 0), 0), [])).2.reverse

@[fun_prop] theorem decodeRawInstrs_poly : Poly decodeRawInstrs := by
  unfold decodeRawInstrs; fun_prop

def rawOfInstr {m : ℕ} : Instr m → RawInstr
  | .h i => (0, i.val, 0)
  | .s i => (1, i.val, 0)
  | .t i => (2, i.val, 0)
  | .x i => (3, i.val, 0)
  | .cnot i j _ => (4, i.val, j.val)

def instrNats {m : ℕ} : Instr m → List ℕ
  | .h i => [0, i.val]
  | .s i => [1, i.val]
  | .t i => [2, i.val]
  | .x i => [3, i.val]
  | .cnot i j _ => [4, i.val, j.val]

lemma encInstr_eq_map_encNat {m : ℕ} (ι : Instr m) :
    encInstr ι = ((instrNats ι).map encNat).flatten := by
  cases ι <;> simp [encInstr, instrNats, List.append_assoc]

lemma decRawFold_instrNats {m : ℕ} (c : List (Instr m)) (acc : List RawInstr) :
    (c.flatMap instrNats).foldl decRawStep (((0, 0), 0), acc) =
      (((0, 0), 0), (c.map rawOfInstr).reverse ++ acc) := by
  induction c generalizing acc with
  | nil => simp
  | cons ι c ih =>
      simp only [List.flatMap_cons, List.foldl_append, List.map_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      have hι : (instrNats ι).foldl decRawStep (((0, 0), 0), acc) =
          (((0, 0), 0), rawOfInstr ι :: acc) := by
        cases ι <;> simp [instrNats, rawOfInstr, decRawStep]
      rw [hι, ih (rawOfInstr ι :: acc)]

lemma decodeRawInstrs_flatMap {m : ℕ} (c : List (Instr m)) :
    decodeRawInstrs (c.flatMap instrNats) = c.map rawOfInstr := by
  unfold decodeRawInstrs
  rw [decRawFold_instrNats, List.append_nil, List.reverse_reverse]

lemma encNat_append_encLayer_eq_decode {m : ℕ} (w : ℕ) (c : List (Instr m)) :
    decodeEncNats (encNat w ++ encLayer c) = w :: c.length :: c.flatMap instrNats := by
  have heq : encNat w ++ encLayer c = (((w :: c.length :: c.flatMap instrNats).map encNat).flatten) := by
    simp only [encLayer, encStr, List.length_map, List.map_cons, List.flatten_cons, List.append_assoc]
    congr 2
    clear w
    induction c with
    | nil => simp
    | cons ι c ih => simp [encInstr_eq_map_encNat, ih]
  rw [heq, decodeEncNats_map_encNat]


lemma zip_range_succ {α : Type*} (xs : List α) :
    xs.zip ((List.range xs.length).map (· + 1)) =
      (xs.zip (List.range xs.length)).map fun p => (p.1, p.2 + 1) := by
  have hgen : ∀ (as : List α) (ys : List ℕ), as.zip (ys.map (· + 1)) =
      (as.zip ys).map fun p => (p.1, p.2 + 1) := by
    intro as; induction as with
    | nil => intro _; simp
    | cons a as iha => intro ys; cases ys with | nil => simp | cons y ys => simp [iha ys]
  exact hgen xs _

abbrev BitOp := ℕ × ℕ × ℕ

def encNatCap (cap : List Bool) (k : ℕ) : List Bool := (cap.take k).map (fun _ => true) ++ [false]
@[fun_prop] theorem encNatCap_poly : Poly (fun x : List Bool × ℕ => encNatCap x.1 x.2) := by
  unfold encNatCap; fun_prop
attribute [irreducible] encNatCap
@[fun_prop] theorem encNatCap_poly_comp {α : Type} [Coding α] {cap : α → List Bool} {k : α → ℕ}
    (hc : Poly cap) (hk : Poly k) : Poly (fun x => encNatCap (cap x) (k x)) :=
  Poly.comp (f := fun p : List Bool × ℕ => encNatCap p.1 p.2) encNatCap_poly (Poly.pair hc hk)
lemma encNatCap_eq (cap : List Bool) (k : ℕ) (hk : k ≤ cap.length) :
    encNatCap cap k = encNat k := by
  unfold encNatCap encNat; rw [List.map_const', List.length_take_of_le hk]

def encRawInstrP (cap : List Bool) (g : RawInstr) : List Bool :=
  if g.1 = 0 then encNatCap cap 0 ++ encNatCap cap g.2.1
  else if g.1 = 1 then encNatCap cap 1 ++ encNatCap cap g.2.1
  else if g.1 = 2 then encNatCap cap 2 ++ encNatCap cap g.2.1
  else if g.1 = 3 then encNatCap cap 3 ++ encNatCap cap g.2.1
  else encNatCap cap 4 ++ encNatCap cap g.2.1 ++ encNatCap cap g.2.2
@[fun_prop] theorem encRawInstrP_poly : Poly (fun x : List Bool × RawInstr => encRawInstrP x.1 x.2) := by
  unfold encRawInstrP; fun_prop
attribute [irreducible] encRawInstrP
@[fun_prop] theorem encRawInstrP_poly_comp {α : Type} [Coding α] {cap : α → List Bool} {g : α → RawInstr}
    (hc : Poly cap) (hg : Poly g) : Poly (fun x => encRawInstrP (cap x) (g x)) :=
  Poly.comp (f := fun p : List Bool × RawInstr => encRawInstrP p.1 p.2) encRawInstrP_poly (Poly.pair hc hg)
lemma encRawInstrP_eq {m : ℕ} (cap : List Bool) (hm : m + 4 ≤ cap.length) (ι : Instr m) :
    encRawInstrP cap (rawOfInstr ι) = encInstr ι := by
  cases ι with
  | h i => simp [encRawInstrP, rawOfInstr, encInstr, encNatCap_eq, show 0 ≤ cap.length by omega, show i.val ≤ cap.length by omega]
  | s i => simp [encRawInstrP, rawOfInstr, encInstr, encNatCap_eq, show 1 ≤ cap.length by omega, show i.val ≤ cap.length by omega]
  | t i => simp [encRawInstrP, rawOfInstr, encInstr, encNatCap_eq, show 2 ≤ cap.length by omega, show i.val ≤ cap.length by omega]
  | x i => simp [encRawInstrP, rawOfInstr, encInstr, encNatCap_eq, show 3 ≤ cap.length by omega, show i.val ≤ cap.length by omega]
  | cnot i j _ => simp [encRawInstrP, rawOfInstr, encInstr, encNatCap_eq,
      show 4 ≤ cap.length by omega, show i.val ≤ cap.length by omega, show j.val ≤ cap.length by omega]

def encRawLayerP (cap : List Bool) (gs : List RawInstr) : List Bool :=
  encNatCap cap gs.length ++ gs.flatMap (encRawInstrP cap)
@[fun_prop] theorem encRawLayerP_poly : Poly (fun x : List Bool × List RawInstr => encRawLayerP x.1 x.2) := by
  unfold encRawLayerP; fun_prop
attribute [irreducible] encRawLayerP
@[fun_prop] theorem encRawLayerP_poly_comp {α : Type} [Coding α] {cap : α → List Bool} {gs : α → List RawInstr}
    (hc : Poly cap) (hgs : Poly gs) : Poly (fun x => encRawLayerP (cap x) (gs x)) :=
  Poly.comp (f := fun p : List Bool × List RawInstr => encRawLayerP p.1 p.2) encRawLayerP_poly (Poly.pair hc hgs)
lemma encRawLayerP_eq {m : ℕ} (cap : List Bool) (hm : m + 4 ≤ cap.length) (c : List (Instr m))
    (hc : c.length ≤ cap.length) :
    encRawLayerP cap (c.map rawOfInstr) = encLayer c := by
  have hflat : ((c.map rawOfInstr).flatMap (encRawInstrP cap)) = (c.map encInstr).flatten := by
    induction c with
    | nil => simp
    | cons ι c ih => simp [encRawInstrP_eq cap hm ι, ih (by simp at hc; omega)]
  unfold encRawLayerP encLayer encStr
  rw [List.length_map, List.length_map, encNatCap_eq cap c.length hc, hflat]

def wire3Idx (a b c w : ℕ) : ℕ := if w = 0 then a else if w = 1 then b else c
@[fun_prop] theorem wire3Idx_poly : Poly (fun x : ℕ × (ℕ × (ℕ × ℕ)) => wire3Idx x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold wire3Idx; fun_prop
attribute [irreducible] wire3Idx
@[fun_prop] theorem wire3Idx_poly_comp {α : Type} [Coding α] {a b c w : α → ℕ}
    (ha : Poly a) (hb : Poly b) (hc : Poly c) (hw : Poly w) :
    Poly (fun x => wire3Idx (a x) (b x) (c x) (w x)) :=
  Poly.comp (f := fun p : ℕ × (ℕ × (ℕ × ℕ)) => wire3Idx p.1 p.2.1 p.2.2.1 p.2.2.2)
    wire3Idx_poly (Poly.pair ha (Poly.pair hb (Poly.pair hc hw)))

def ccx3Template : List RawInstr := ccx3.map rawOfInstr

abbrev RawRev := ℕ × ℕ × ℕ × ℕ
def rawOfRevGate {n : ℕ} : RevGate n → RawRev
  | .x i => (0, i.val, 0, 0)
  | .cnot c t _ => (1, c.val, t.val, 0)
  | .ccx a b t _ _ _ => (2, a.val, b.val, t.val)

def compileBitOpP (base : ℕ) (op : BitOp) : List RawRev :=
  if op.1 = 0 then []
  else if op.1 = 1 then [(0, base, 0, 0)]
  else if op.1 = 2 then [(0, base, 0, 0), (1, op.2.1, base, 0)]
  else if op.1 = 3 then [(1, op.2.1, base, 0), (1, op.2.2, base, 0)]
  else if op.2.1 = op.2.2 then [(1, op.2.1, base, 0)]
  else [(2, op.2.1, op.2.2, base)]
@[fun_prop] theorem compileBitOpP_poly : Poly (fun p : ℕ × BitOp => compileBitOpP p.1 p.2) := by
  unfold compileBitOpP; fun_prop
attribute [irreducible] compileBitOpP
@[fun_prop] theorem compileBitOpP_poly_comp {α : Type} [Coding α] {base : α → ℕ} {op : α → BitOp}
    (hb : Poly base) (ho : Poly op) : Poly (fun x => compileBitOpP (base x) (op x)) :=
  Poly.comp compileBitOpP_poly (Poly.pair hb ho)

def compileBitProgP (base : ℕ) (prog : List BitOp) : List RawRev :=
  (prog.zip (List.range prog.length)).flatMap fun p => compileBitOpP (base + p.2) p.1
@[fun_prop] theorem compileBitProgP_poly : Poly (fun p : ℕ × List BitOp => compileBitProgP p.1 p.2) := by
  unfold compileBitProgP; fun_prop

def copyOutRevDisjP (outOff : ℕ) (outs : List ℕ) : List RawRev :=
  (outs.zip (List.range outs.length)).map fun p => (1, p.1, outOff + p.2, 0)
@[fun_prop] theorem copyOutRevDisjP_poly : Poly (fun p : ℕ × List ℕ => copyOutRevDisjP p.1 p.2) := by
  unfold copyOutRevDisjP; fun_prop

def bennettP (base outOff : ℕ) (prog : List BitOp) (outs : List ℕ) : List RawRev :=
  let fwd := compileBitProgP base prog
  fwd ++ copyOutRevDisjP outOff outs ++ fwd.reverse
@[fun_prop] theorem bennettP_poly :
    Poly (fun p : (ℕ × ℕ) × (List BitOp × List ℕ) => bennettP p.1.1 p.1.2 p.2.1 p.2.2) := by
  unfold bennettP; fun_prop
attribute [irreducible] bennettP
@[fun_prop] theorem bennettP_poly_comp {α : Type} [Coding α]
    {base outOff : α → ℕ} {prog : α → List BitOp} {outs : α → List ℕ}
    (hb : Poly base) (ho : Poly outOff) (hp : Poly prog) (houts : Poly outs) :
    Poly (fun x => bennettP (base x) (outOff x) (prog x) (outs x)) :=
  Poly.comp (f := fun p : (ℕ × ℕ) × (List BitOp × List ℕ) => bennettP p.1.1 p.1.2 p.2.1 p.2.2)
    bennettP_poly (Poly.pair (Poly.pair hb ho) (Poly.pair hp houts))

def compileRevGateP (g : RawRev) : List RawInstr :=
  if g.1 = 0 then [(3, g.2.1, 0)]
  else if g.1 = 1 then [(4, g.2.1, g.2.2.1)]
  else ccx3Template.map fun ι =>
    if ι.1 ≤ 3 then (ι.1, wire3Idx g.2.1 g.2.2.1 g.2.2.2 ι.2.1, 0)
    else (4, wire3Idx g.2.1 g.2.2.1 g.2.2.2 ι.2.1, wire3Idx g.2.1 g.2.2.1 g.2.2.2 ι.2.2)
@[fun_prop] theorem compileRevGateP_poly : Poly compileRevGateP := by
  unfold compileRevGateP; fun_prop
attribute [irreducible] compileRevGateP
@[fun_prop] theorem compileRevGateP_poly_comp {α : Type} [Coding α] {g : α → RawRev} (hg : Poly g) :
    Poly (fun x => compileRevGateP (g x)) := Poly.comp compileRevGateP_poly hg

def compileRevP (gs : List RawRev) : List RawInstr := gs.flatMap compileRevGateP
@[fun_prop] theorem compileRevP_poly : Poly compileRevP := by unfold compileRevP; fun_prop
attribute [irreducible] compileRevP
@[fun_prop] theorem compileRevP_poly_comp {α : Type} [Coding α] {gs : α → List RawRev} (hgs : Poly gs) :
    Poly (fun x => compileRevP (gs x)) := Poly.comp compileRevP_poly hgs

lemma compileBitProgP_eq {totW : ℕ} (base : ℕ) (prog : List BitOp)
    (hbt : base + prog.length ≤ totW) (hv : progValid base prog) :
    compileBitProgP base prog = (compileBitProg base prog hbt hv).map rawOfRevGate := by
  unfold compileBitProgP
  induction prog generalizing base with
  | nil => simp [compileBitProg]
  | cons op prog ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.zip_cons_cons, List.flatMap_cons,
        zip_range_succ, List.flatMap_map]
      simp only [compileBitProg, List.map_append]
      have hb : base < totW := by simp only [List.length_cons] at hbt; omega
      have h1w : op.2.1 < totW := by have := hv.1; omega
      have h2w : op.2.2 < totW := by have := hv.2.1; omega
      have hop : compileBitOpP base op = (compileBitOp base op hb hv.1 hv.2.1).map rawOfRevGate := by
        unfold compileBitOpP compileBitOp
        by_cases h0 : op.1 = 0
        · simp [h0]
        · by_cases h1 : op.1 = 1
          · simp [h0, h1, rawOfRevGate]
          · by_cases h2 : op.1 = 2
            · simp [h0, h1, h2, rawOfRevGate]
            · by_cases h3 : op.1 = 3
              · simp [h0, h1, h2, h3, rawOfRevGate]
              · by_cases heq : op.2.1 = op.2.2
                · have heq' : (⟨op.2.1, h1w⟩ : Fin totW) = ⟨op.2.2, h2w⟩ := by simp [heq]
                  simp [h0, h1, h2, h3, heq, heq', rawOfRevGate]
                · have hne : ¬ ((⟨op.2.1, h1w⟩ : Fin totW) = ⟨op.2.2, h2w⟩) := by
                    simp [Fin.ext_iff, heq]
                  simp [h0, h1, h2, h3, heq, hne, rawOfRevGate]
      have ih' := ih (base + 1) (by simp only [List.length_cons] at hbt; omega) hv.2.2
      have hf : (fun p : BitOp × ℕ => compileBitOpP (base + (p.2 + 1)) p.1) =
          fun p : BitOp × ℕ => compileBitOpP ((base + 1) + p.2) p.1 := funext fun p => by
        simp only [show base + (p.2 + 1) = base + 1 + p.2 by omega]
      rw [hf]
      exact congrArg₂ (· ++ ·) (by simpa using hop) ih'

lemma copyOutRevDisjP_eq {totW : ℕ} (outOff : ℕ) (outs : List ℕ)
    (hdisj : ∀ w ∈ outs, w < totW ∧ ¬ (outOff ≤ w ∧ w < outOff + outs.length))
    (hlen : outOff + outs.length ≤ totW) :
    copyOutRevDisjP outOff outs = (copyOutRevDisj outOff outs hdisj hlen).map rawOfRevGate := by
  unfold copyOutRevDisjP copyOutRevDisj
  rw [List.map_map]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range, List.getElem_finRange, Fin.val_mk]
    rfl

lemma compileRevP_eq {totW : ℕ} (c : List (RevGate totW)) :
    compileRevP (c.map rawOfRevGate) = (compileRev c).map rawOfInstr := by
  unfold compileRevP compileRev
  rw [List.flatMap_map, List.map_flatMap]
  congr 2; funext g
  cases g with
  | x i => simp [compileRevGateP, compileRevGate, rawOfRevGate, rawOfInstr]
  | cnot a b h => simp [compileRevGateP, compileRevGate, rawOfRevGate, rawOfInstr]
  | ccx a b t hab hat hbt =>
      simp only [compileRevGateP, rawOfRevGate, ↓reduceIte, compileRevGate, mapCirc, List.map_map,
        ccx3Template]
      congr 1; refine List.map_congr_left fun ι _ => ?_
      cases ι with
      | h i | s i | t i | x i =>
          fin_cases i <;> simp [mapInstr, rawOfInstr, wire3, wire3Idx] <;> rfl
      | cnot i j hij =>
          fin_cases i <;> fin_cases j <;>
            first | exact absurd rfl hij | (simp [mapInstr, rawOfInstr, wire3, wire3Idx]; first | rfl | (constructor <;> rfl))


lemma bennettP_compile_disj_eq {totW : ℕ} (m base : ℕ) (prog : List (ℕ × ℕ × ℕ)) (outs : List ℕ)
    (hm_base : m + outs.length ≤ base)
    (houts : ∀ w ∈ outs, w < base + prog.length ∧ ¬ (m ≤ w ∧ w < m + outs.length))
    (hbt : base + prog.length ≤ totW)
    (hv : progValidDisj m outs.length base prog) :
    compileRevP (bennettP base m prog outs) =
      (compileRev (bennettBitProgDisj m base prog outs hm_base houts hbt hv)).map rawOfInstr := by
  unfold bennettP bennettBitProgDisj
  dsimp only
  rw [compileBitProgP_eq base prog hbt (progValidDisj_to_progValid hv),
    copyOutRevDisjP_eq m outs _ _, ← List.map_reverse, ← List.map_append, ← List.map_append]
  exact compileRevP_eq _

abbrev TripleSt := ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ × ℕ)

def decTripleStep (st : TripleSt) (x : ℕ) : TripleSt :=
  let a := st.1.1.1
  let b := st.1.1.2
  let mode := st.1.2
  if mode = 0 then (((x, 0), 1), st.2)
  else if mode = 1 then (((a, x), 2), st.2)
  else (((0, 0), 0), (a, b, x) :: st.2)

@[fun_prop] theorem decTripleStep_poly : Poly (fun p : TripleSt × ℕ => decTripleStep p.1 p.2) := by
  unfold decTripleStep; fun_prop

@[fun_prop] theorem decTripleFold_poly : Poly (fun p : List ℕ × TripleSt => p.1.foldl decTripleStep p.2) := by
  refine ⟨PolyProgram.listFoldLinear decTripleStep_poly.program 0 10 (fun st x => ?_)⟩
  change (enc (decTripleStep st x)).length ≤ (enc st).length + 10 * (2 * (enc x).length + 1)
  have h0 : ((0 : ℕ).bits).length = 0 := rfl
  have h1 : ((1 : ℕ).bits).length = 1 := rfl
  have h2 : ((2 : ℕ).bits).length = 2 := rfl
  by_cases hm0 : st.1.2 = 0
  · simp only [decTripleStep, hm0, ↓reduceIte, enc, Coding.encode, encodePair_length, h0, h1]
    omega
  · by_cases hm1 : st.1.2 = 1
    · simp only [decTripleStep, hm1, show (1 : ℕ) ≠ 0 from Nat.one_ne_zero, ↓reduceIte,
        enc, Coding.encode, encodePair_length, h1, h2]
      omega
    · simp only [decTripleStep, hm0, hm1, ↓reduceIte, enc, Coding.encode, encodePair_length,
        EncodedList.cons_length, h0]
      omega

@[fun_prop] theorem decTripleFold_poly_comp {α : Type} [Coding α]
    {ns : α → List ℕ} {init : α → TripleSt} (hns : Poly ns) (hi : Poly init) :
    Poly (fun a => (ns a).foldl decTripleStep (init a)) :=
  Poly.comp (f := fun p : List ℕ × TripleSt => p.1.foldl decTripleStep p.2) decTripleFold_poly (Poly.pair hns hi)

def decodeTriples (ns : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (ns.foldl decTripleStep (((0, 0), 0), [])).2.reverse

@[fun_prop] theorem decodeTriples_poly : Poly decodeTriples := by
  unfold decodeTriples; fun_prop
attribute [irreducible] decodeTriples
@[fun_prop] theorem decodeTriples_poly_comp {α : Type} [Coding α] {ns : α → List ℕ} (hns : Poly ns) :
    Poly (fun x => decodeTriples (ns x)) := Poly.comp decodeTriples_poly hns

lemma decodeTriples_flatMap (prog : List (ℕ × ℕ × ℕ)) (acc : List (ℕ × ℕ × ℕ)) :
    (prog.flatMap (fun g => [g.1, g.2.1, g.2.2])).foldl decTripleStep (((0, 0), 0), acc) =
      (((0, 0), 0), prog.reverse ++ acc) := by
  induction prog generalizing acc with
  | nil => simp
  | cons g prog ih =>
      simp only [List.flatMap_cons, List.foldl_append, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      have hg : ([g.1, g.2.1, g.2.2] : List ℕ).foldl decTripleStep (((0, 0), 0), acc) =
          (((0, 0), 0), g :: acc) := by
        simp [decTripleStep]
      rw [hg, ih (g :: acc)]

def bennettParseGen (s : Str) : Str :=
  let ns := decodeEncNats s
  let m := ns[0]?.getD 0
  let base := ns[1]?.getD 0
  let totW := ns[2]?.getD 0
  let nProg := ns[3]?.getD 0
  let prog := decodeTriples ((ns.drop 4).take (3 * nProg))
  let nOuts := (ns.drop (4 + 3 * nProg))[0]?.getD 0
  let outs := (ns.drop (5 + 3 * nProg)).take nOuts
  let cap := (List.range 72).flatMap (fun _ => s) ++ [true, true, true, true]
  let gs := compileRevP (bennettP base m prog outs)
  encNatCap cap totW ++ encRawLayerP cap gs

@[fun_prop] theorem bennettParseGen_poly : Poly bennettParseGen := by
  unfold bennettParseGen; fun_prop

lemma bennettParseGen_eq {totW : ℕ} (m base : ℕ) (prog : List (ℕ × ℕ × ℕ)) (outs : List ℕ)
    (hm_base : m + outs.length ≤ base)
    (houts : ∀ w ∈ outs, w < base + prog.length ∧ ¬ (m ≤ w ∧ w < m + outs.length))
    (hbt : base + prog.length ≤ totW)
    (hv : progValidDisj m outs.length base prog) :
    let s := encNat m ++ encNat base ++ encNat totW ++ encNat prog.length ++
      ((prog.flatMap fun g => encNat g.1 ++ encNat g.2.1 ++ encNat g.2.2)) ++
      encNat outs.length ++ (outs.flatMap encNat)
    bennettParseGen s = encNat totW ++
      encLayer (compileRev (bennettBitProgDisj m base prog outs hm_base houts hbt hv)) := by
  intro s
  have hs_map : s =
      (([m, base, totW, prog.length] ++ prog.flatMap (fun g => [g.1, g.2.1, g.2.2]) ++
        [outs.length] ++ outs).map encNat).flatten := by
    dsimp only [s]
    have hp : ∀ ps : List (ℕ × ℕ × ℕ),
        (ps.flatMap fun g => encNat g.1 ++ encNat g.2.1 ++ encNat g.2.2) =
          ((ps.flatMap fun g => [g.1, g.2.1, g.2.2]).map encNat).flatten := fun ps => by
      induction ps with
      | nil => simp
      | cons g rest ih => simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, ih]; simp [List.append_assoc]
    have ho : ∀ ws : List ℕ, ws.flatMap encNat = (ws.map encNat).flatten := fun ws => by
      induction ws with
      | nil => simp
      | cons w rest ih => simp [ih]
    rw [hp prog, ho outs]
    simp [List.append_assoc]
  have hns : decodeEncNats s =
      [m, base, totW, prog.length] ++ prog.flatMap (fun g => [g.1, g.2.1, g.2.2]) ++
        [outs.length] ++ outs := by
    rw [hs_map, decodeEncNats_map_encNat]
  have hplen : (prog.flatMap fun g => [g.1, g.2.1, g.2.2]).length = 3 * prog.length := by
    induction prog with
    | nil => simp
    | cons _ _ ih => simp [ih]; omega
  have hs_len : totW + 4 ≤ s.length ∧ 3 * prog.length + outs.length ≤ s.length := by
    have hel : ∀ n : ℕ, 1 ≤ (encNat n).length := fun n => by simp [encNat]
    have hpe : ∀ ps : List (ℕ × ℕ × ℕ),
        3 * ps.length ≤ (ps.flatMap fun g => encNat g.1 ++ encNat g.2.1 ++ encNat g.2.2).length := fun ps => by
      induction ps with
      | nil => simp
      | cons g _ ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have := hel g.1; have := hel g.2.1; have := hel g.2.2; omega
    have hoe : ∀ ws : List ℕ, ws.length ≤ (ws.flatMap encNat).length := fun ws => by
      induction ws with
      | nil => simp
      | cons w _ ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have := hel w; omega
    have htot : (encNat totW).length = totW + 1 := by simp [encNat]
    dsimp only [s]
    simp only [List.length_append]
    have := hel m; have := hel base; have := hel prog.length; have := hel outs.length
    have := hpe prog; have := hoe outs
    omega
  set cap := (List.range 72).flatMap (fun _ => s) ++ [true, true, true, true]
  have hcap_len : cap.length = 72 * s.length + 4 := by
    have hf : ∀ k : ℕ, ((List.range k).flatMap fun _ => s).length = k * s.length := fun k => by
      induction k with
      | zero => simp
      | succ k ih => simp [List.range_succ, ih]; ring
    dsimp only [cap]; rw [List.length_append, hf]; rfl
  have hprog_dec : decodeTriples ((decodeEncNats s).drop 4 |>.take (3 * prog.length)) = prog := by
    rw [hns]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
    rw [List.take_left' hplen]
    unfold decodeTriples
    rw [decodeTriples_flatMap, List.append_nil, List.reverse_reverse]
  have hnout_dec : ((decodeEncNats s).drop (4 + 3 * prog.length))[0]?.getD 0 = outs.length := by
    rw [hns]
    have hpre_len : ([m, base, totW, prog.length] ++ prog.flatMap (fun g => [g.1, g.2.1, g.2.2])).length =
        4 + 3 * prog.length := by simp [hplen]; omega
    rw [show [m, base, totW, prog.length] ++ prog.flatMap (fun g => [g.1, g.2.1, g.2.2]) ++ [outs.length] ++ outs =
        ([m, base, totW, prog.length] ++ prog.flatMap (fun g => [g.1, g.2.1, g.2.2])) ++ (outs.length :: outs) by
      simp [List.append_assoc], ← hpre_len, List.drop_left]
    simp
  have houts_dec : ((decodeEncNats s).drop (5 + 3 * prog.length)).take outs.length = outs := by
    rw [hns]
    have hpre_len : ([m, base, totW, prog.length] ++ prog.flatMap (fun g => [g.1, g.2.1, g.2.2]) ++
        [outs.length]).length = 5 + 3 * prog.length := by simp [hplen]; omega
    rw [show [m, base, totW, prog.length] ++ prog.flatMap (fun g => [g.1, g.2.1, g.2.2]) ++ [outs.length] ++ outs =
        ([m, base, totW, prog.length] ++ prog.flatMap (fun g => [g.1, g.2.1, g.2.2]) ++ [outs.length]) ++ outs by
      simp [List.append_assoc], ← hpre_len, List.drop_left, List.take_of_length_le le_rfl]
  set c := compileRev (bennettBitProgDisj m base prog outs hm_base houts hbt hv)
  have hc_len := compileRev_bennettBitProgDisj_length_le m base prog outs hm_base houts hbt hv
  have hm_cap : totW + 4 ≤ cap.length := by rw [hcap_len]; omega
  have htot_cap : totW ≤ cap.length := by omega
  have hcl_cap : c.length ≤ cap.length := by
    calc c.length ≤ 24 * (2 * prog.length + outs.length) := hc_len
      _ ≤ 72 * (3 * prog.length + outs.length) := by omega
      _ ≤ 72 * s.length := Nat.mul_le_mul_left 72 hs_len.2
      _ ≤ cap.length := by rw [hcap_len]; omega
  have hm_dec : (decodeEncNats s)[0]?.getD 0 = m := by rw [hns]; rfl
  have hbase_dec : (decodeEncNats s)[1]?.getD 0 = base := by rw [hns]; rfl
  have htot_dec : (decodeEncNats s)[2]?.getD 0 = totW := by rw [hns]; rfl
  have hnprog_dec : (decodeEncNats s)[3]?.getD 0 = prog.length := by rw [hns]; rfl
  unfold bennettParseGen
  dsimp only
  rw [hm_dec, hbase_dec, htot_dec, hnprog_dec, hprog_dec, hnout_dec, houts_dec]
  change encNatCap cap totW ++ encRawLayerP cap (compileRevP (bennettP base m prog outs)) =
    encNat totW ++ encLayer c
  rw [bennettP_compile_disj_eq m base prog outs hm_base houts hbt hv,
    encNatCap_eq cap totW htot_cap, encRawLayerP_eq cap hm_cap c hcl_cap]

end GL2QFT_ShorDlog_Aux

open GL2QFT QAlgorithms QAlgorithms.Complexity

theorem solution
    {P : FieldData → Prop} (m base totW : FieldData → ℕ → ℕ)
    (prog : ∀ D k, List (ℕ × ℕ × ℕ)) (outs : ∀ D k, List ℕ)
    (hvalid : ∀ D, P D → ∀ k,
      m D k + (outs D k).length ≤ base D k ∧
      (∀ w ∈ outs D k, w < base D k + (prog D k).length ∧
        ¬ (m D k ≤ w ∧ w < m D k + (outs D k).length)) ∧
      base D k + (prog D k).length ≤ totW D k ∧
      ∀ j (hj : j < (prog D k).length),
        (prog D k)[j].2.1 < base D k + j ∧
        ¬ (m D k ≤ (prog D k)[j].2.1 ∧ (prog D k)[j].2.1 < m D k + (outs D k).length) ∧
        (prog D k)[j].2.2 < base D k + j ∧
        ¬ (m D k ≤ (prog D k)[j].2.2 ∧ (prog D k)[j].2.2 < m D k + (outs D k).length))
    (hfProg : ∃ fProg : Str → Str, PolyTimeComputable fProg ∧
      ∀ D, P D → ∀ k,
        fProg (D.encData ++ encNat k) =
          encNat (m D k) ++ encNat (base D k) ++ encNat (totW D k) ++
            encNat (prog D k).length ++
            ((prog D k).flatMap fun g => encNat g.1 ++ encNat g.2.1 ++ encNat g.2.2) ++
            encNat (outs D k).length ++ ((outs D k).flatMap encNat)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ D, P D → ∀ k, ∃ c : List (Instr (totW D k)),
        f (D.encData ++ encNat k) = encNat (totW D k) ++ encLayer c ∧
        c.length ≤ 24 * (2 * (prog D k).length + (outs D k).length) ∧
        ∀ (q : Qubits (totW D k)),
          (∀ j, base D k ≤ j → j < base D k + (prog D k).length →
            ∀ hj : j < totW D k, q ⟨j, hj⟩ = false) →
          act (circUnitary c) (ket q) =
            ket (fun p : Fin (totW D k) =>
              if h : m D k ≤ p.val ∧ p.val < m D k + (outs D k).length then
                xor (q p)
                  (((prog D k).foldl
                    (fun (acc : ℕ × (ℕ → Bool)) (g : ℕ × ℕ × ℕ) =>
                      (acc.1 + 1, fun i => if i = acc.1 then
                        (if g.1 = 0 then false else if g.1 = 1 then true
                         else if g.1 = 2 then !acc.2 g.2.1
                         else if g.1 = 3 then xor (acc.2 g.2.1) (acc.2 g.2.2)
                         else acc.2 g.2.1 && acc.2 g.2.2) else acc.2 i))
                    (base D k, fun j => if hj : j < totW D k then q ⟨j, hj⟩ else false)).2
                    ((outs D k)[p.val - m D k]))
              else q p) := by
  rcases hfProg with ⟨fProg, hfProg_poly, hfProg_eq⟩
  refine ⟨GL2QFT_ShorDlog_Aux.bennettParseGen ∘ fProg,
    GL2QFT_ShorDlog_Aux.polyTime_comp hfProg_poly
      (GL2QFT_ShorDlog_Aux.polyTime_of_poly GL2QFT_ShorDlog_Aux.bennettParseGen_poly),
    fun D hP k => ?_⟩
  have hvk := hvalid D hP k
  have hv := GL2QFT_ShorDlog_Aux.progValidDisj_of_forall (m D k) (outs D k).length (base D k) (prog D k) hvk.2.2.2
  refine ⟨GL2QFT_ShorDlog_Aux.compileRev
    (GL2QFT_ShorDlog_Aux.bennettBitProgDisj (m D k) (base D k) (prog D k) (outs D k)
      hvk.1 hvk.2.1 hvk.2.2.1 hv), ?_, ?_, ?_⟩
  · dsimp only [Function.comp_def]
    rw [hfProg_eq D hP k]
    exact GL2QFT_ShorDlog_Aux.bennettParseGen_eq (m D k) (base D k) (prog D k) (outs D k)
      hvk.1 hvk.2.1 hvk.2.2.1 hv
  · exact GL2QFT_ShorDlog_Aux.compileRev_bennettBitProgDisj_length_le
      (m D k) (base D k) (prog D k) (outs D k) hvk.1 hvk.2.1 hvk.2.2.1 hv
  · intro q hq
    rw [GL2QFT_ShorDlog_Aux.circUnitary_compileRev, GL2QFT_ShorDlog_Aux.act_permMat,
      GL2QFT_ShorDlog_Aux.evalRevList_bennettBitProgDisj _ _ _ _ _ _ _ _ q hq]
    congr 1; funext p
    by_cases hp : m D k ≤ p.val ∧ p.val < m D k + (outs D k).length
    · rw [dif_pos hp, dif_pos hp, GL2QFT_ShorDlog_Aux.foldl_eq_evalBitProg]
    · rw [dif_neg hp, dif_neg hp]
