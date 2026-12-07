-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.reversible_to_cliffordT
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T19:59:04.120776+00:00
-- url     : https://prove2.me/submissions/a21ec840-6308-44e8-8e19-c3a0753bd40d

import Mathlib
import Definitions.hex_77.hex_8f.Def_ConstOverheadCompile_Main_Gadgets
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
open QAlgorithms ConstOverheadCompile.Main QuantumLTF.Membership
open scoped Matrix ComplexOrder
namespace GapCompile
noncomputable section
private theorem embedOp_mul {m n : ℕ} (A B : Matrix (Qubits m) (Qubits m) ℂ)
    (w : Fin m ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    have hsum : (∑ x : Qubits n,
        (if ∀ a : Fin n, a ∉ Set.range w → y a = x a then A (y ∘ w) (x ∘ w) else 0) *
          (if ∀ a : Fin n, a ∉ Set.range w → x a = z a then B (x ∘ w) (z ∘ w) else 0)) =
        ∑ x : Qubits n,
          if ∀ a : Fin n, a ∉ Set.range w → y a = x a then
            A (y ∘ w) (x ∘ w) * B (x ∘ w) (z ∘ w) else 0 := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hyx : ∀ a : Fin n, a ∉ Set.range w → y a = x a
      · have hxz : ∀ a : Fin n, a ∉ Set.range w → x a = z a := fun a ha =>
          (hyx a ha).symm.trans (hyz a ha)
        rw [if_pos hyx, if_pos hxz, if_pos hyx]
      · rw [if_neg hyx, zero_mul, if_neg hyx]
    rw [hsum, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun x _ => x ∘ w)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        funext a
        by_cases ha : a ∈ Set.range w
        · rcases ha with ⟨b, rfl⟩
          exact congrFun h b
        · exact (hx₁ a ha).symm.trans (hx₂ a ha))
      (fun x' _ => by
        refine ⟨fun a => if h : ∃ b : Fin m, w b = a then x' (Classical.choose h) else y a, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro a ha
          have hnot : ¬ ∃ b : Fin m, w b = a := by simpa [Set.mem_range] using ha
          simp [hnot]
        · funext b
          have h : ∃ b' : Fin m, w b' = w b := ⟨b, rfl⟩
          simp only [Function.comp_apply, h, ↓reduceDIte]
          exact congrArg x' (w.injective (Classical.choose_spec h)))
      (fun _ _ => rfl)
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero (fun x _ => ?_)
    by_cases hyx : ∀ a : Fin n, a ∉ Set.range w → y a = x a
    · have hxz : ¬ ∀ a : Fin n, a ∉ Set.range w → x a = z a := fun hxz =>
        hyz (fun a ha => (hyx a ha).trans (hxz a ha))
      rw [if_neg hxz, mul_zero]
    · rw [if_neg hyx, zero_mul]

private theorem embedOp_trans {k m n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (u : Fin k ↪ Fin m) (w : Fin m ↪ Fin n) :
    embedOp (embedOp M u) w = embedOp M (u.trans w) := by
  ext y z
  simp only [embedOp, Matrix.of_apply]
  by_cases hR : ∀ a : Fin n, a ∉ Set.range (u.trans w) → y a = z a
  · rw [if_pos hR]
    have hw : ∀ a : Fin n, a ∉ Set.range w → y a = z a := by
      intro a ha
      apply hR a
      rintro ⟨c, hc⟩
      exact ha ⟨u c, hc⟩
    have hu : ∀ b : Fin m, b ∉ Set.range u → y (w b) = z (w b) := by
      intro b hb
      apply hR (w b)
      rintro ⟨c, hc⟩
      exact hb ⟨c, w.injective hc⟩
    rw [if_pos hw]
    change (if ∀ b : Fin m, b ∉ Set.range u → y (w b) = z (w b)
      then M (y ∘ u.trans w) (z ∘ u.trans w) else 0) = _
    rw [if_pos hu]
  · rw [if_neg hR]
    simp only [not_forall] at hR
    rcases hR with ⟨a, ha, hne⟩
    by_cases haw : a ∈ Set.range w
    · rcases haw with ⟨b, rfl⟩
      have hbu : b ∉ Set.range u := by
        rintro ⟨c, rfl⟩
        exact ha ⟨c, rfl⟩
      by_cases hw : ∀ a : Fin n, a ∉ Set.range w → y a = z a
      · rw [if_pos hw]
        change (if ∀ b : Fin m, b ∉ Set.range u → y (w b) = z (w b)
          then M (y ∘ u.trans w) (z ∘ u.trans w) else 0) = 0
        rw [if_neg (fun hu => hne (hu b hbu))]
      · rw [if_neg hw]
    · rw [if_neg (fun hw => hne (hw a haw))]

private theorem submatrix1_one :
    ((1 : Matrix Bool Bool ℂ).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) = 1 := by
  ext y z
  simp only [Matrix.submatrix_apply, Matrix.one_apply]
  by_cases h : y 0 = z 0
  · have hyz : y = z := by funext i; fin_cases i; exact h
    simp [hyz]
  · have hyz : y ≠ z := fun heq => h (congrFun heq 0)
    simp [h, hyz]

private theorem submatrix1_mul (A B : Matrix Bool Bool ℂ) :
    ((A * B).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) =
      (A.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) *
        (B.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) := by
  ext y z
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm]
  simp [Equiv.funUnique]

private theorem hadamard_mem : Gate.ofMatrix1 hadamard ∈ CliffordT := by
  simp [CliffordT]

private theorem gateT_mem : Gate.ofMatrix1 gateT ∈ CliffordT := by
  simp [CliffordT]

private theorem cnot_mem : Gate.ofMatrix2 cnot ∈ CliffordT := by
  simp [CliffordT]

private theorem unitary_nil {S : Set Gate} {n : ℕ} :
    Circuit.unitary ([] : Circuit S n) = 1 := rfl

private theorem unitary_cons {S : Set Gate} {n : ℕ} (g : GateApp S n) (c : Circuit S n) :
    Circuit.unitary (g :: c) = Circuit.unitary c * embedOp g.gate.mat g.wires := by
  simp [Circuit.unitary]

private theorem unitary_append {S : Set Gate} {n : ℕ} (c₁ c₂ : Circuit S n) :
    Circuit.unitary (c₁ ++ c₂) = Circuit.unitary c₂ * Circuit.unitary c₁ := by
  simp [Circuit.unitary, List.map_append, List.reverse_append, List.prod_append]

private theorem unitary_replicate {S : Set Gate} {n : ℕ} (k : ℕ) (g : GateApp S n) :
    Circuit.unitary (List.replicate k g) = (embedOp g.gate.mat g.wires) ^ k := by
  induction k with
  | zero => simp [Circuit.unitary]
  | succ k ih =>
      rw [List.replicate_succ, unitary_cons, ih, pow_succ]

private theorem gateT_pow_4 : gateT ^ 4 = pauliZ := by
  ext a b
  have hpow : (gateT ^ 4) a b = if a = b then (gateT a a) ^ 4 else 0 := by
    have h : gateT ^ 4 = Matrix.diagonal (fun x => (if x then Complex.exp (Complex.I * Real.pi / 4) else 1) ^ 4) := by
      dsimp [gateT]
      rw [Matrix.diagonal_pow]
      rfl
    rw [h, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp [gateT]
    · simp [hab]
  rw [hpow]
  cases a <;> cases b <;> simp [gateT, pauliZ]
  rw [← Complex.exp_nat_mul]
  have hpi : ((4 : ℕ) : ℂ) * (Complex.I * Real.pi / 4) = Real.pi * Complex.I := by
    push_cast; ring
  rw [hpi, Complex.exp_pi_mul_I]

private theorem gateApp1_unitary_eq (M : Matrix Bool Bool ℂ) (hm : Gate.ofMatrix1 M ∈ CliffordT) :
    embedOp (app1 M hm (0 : Fin 1)).gate.mat (app1 M hm (0 : Fin 1)).wires =
      M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) := by
  change embedOp (M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0))
    (⟨fun _ => (0 : Fin 1), fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin 1) = _
  ext y z
  have hrange : ∀ a : Fin 1, a ∈ Set.range
      (⟨fun _ => (0 : Fin 1), fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin 1) :=
    fun a => ⟨0, Fin.ext (by simp)⟩
  dsimp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply]
  rw [if_pos (fun a ha => absurd (hrange a) ha)]
  rfl

private def cnotFun {n : ℕ} (a t : Fin n) (x : Qubits n) : Qubits n :=
  fun k => if k = t then xor (x t) (x a) else x k

private theorem cnotFun_invol {n : ℕ} (a t : Fin n) (hat : a ≠ t) (x : Qubits n) :
    cnotFun a t (cnotFun a t x) = x := by
  funext k
  by_cases hkt : k = t
  · subst hkt; simp [cnotFun, hat]
  · simp [cnotFun, hkt]

private theorem embedOp_cnotApp_apply {S : Set Gate} {n : ℕ} (h : Gate.ofMatrix2 cnot ∈ S)
    (a t : Fin n) (hat : a ≠ t) (z x : Qubits n) :
    embedOp (cnotApp h a t hat).gate.mat (cnotApp h a t hat).wires z x =
      if z = cnotFun a t x then 1 else 0 := by
  change (if ∀ k : Fin n, k ∉ Set.range ![a, t] → z k = x k
    then (if z a = x a ∧ z t = xor (x t) (x a) then (1 : ℂ) else 0) else 0) =
    if z = cnotFun a t x then 1 else 0
  have hc : (∀ k : Fin n, k ∉ Set.range ![a, t] → z k = x k) ∧
      (z a = x a ∧ z t = xor (x t) (x a)) ↔ z = cnotFun a t x := by
    constructor
    · rintro ⟨hk, ha, ht⟩
      funext k
      by_cases hkt : k = t
      · subst hkt; simp [cnotFun, ht]
      · by_cases hka : k = a
        · subst hka; simp [cnotFun, hat, ha]
        · have hnot : k ∉ Set.range ![a, t] := by
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hka hi.symm
            · exact hkt hi.symm
          simp [cnotFun, hkt, hk k hnot]
    · intro hz
      subst hz
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        have hkt : k ≠ t := fun h => hk ⟨1, by simp [h]⟩
        simp [cnotFun, hkt]
      · simp [cnotFun, hat]
      · simp [cnotFun]
  by_cases h1 : ∀ k : Fin n, k ∉ Set.range ![a, t] → z k = x k
  · rw [if_pos h1]
    by_cases h2 : z a = x a ∧ z t = xor (x t) (x a)
    · rw [if_pos h2, if_pos (hc.1 ⟨h1, h2⟩)]
    · rw [if_neg h2, if_neg (fun h3 => h2 (hc.2 h3).2)]
  · rw [if_neg h1, if_neg (fun h3 => h1 (hc.2 h3).1)]

private noncomputable def hGate3 (q : Fin 3) : GateApp CliffordT 3 :=
  app1 hadamard hadamard_mem q

private noncomputable def tGate3 (q : Fin 3) : GateApp CliffordT 3 :=
  app1 gateT gateT_mem q

private def cnotGate3 (a t : Fin 3) (hat : a ≠ t) : GateApp CliffordT 3 :=
  cnotApp cnot_mem a t hat

private noncomputable def midCircuit : Circuit CliffordT 3 :=
  [tGate3 0, tGate3 1, tGate3 2, cnotGate3 0 1 (by decide)] ++
    List.replicate 7 (tGate3 1) ++
    [cnotGate3 2 1 (by decide), tGate3 1, cnotGate3 0 2 (by decide)] ++
    List.replicate 7 (tGate3 2) ++
    [cnotGate3 0 1 (by decide)] ++
    List.replicate 7 (tGate3 1) ++
    [cnotGate3 0 2 (by decide), cnotGate3 2 1 (by decide)]

private noncomputable def toffoliCircuit : Circuit CliffordT 3 :=
  [hGate3 2] ++ midCircuit ++ [hGate3 2]

private theorem toffoliCircuit_size : toffoliCircuit.size = 33 := by
  simp [toffoliCircuit, midCircuit, Circuit.size]

private noncomputable def ω : ℂ := Complex.exp (Complex.I * Real.pi / 4)

private theorem ω_pow_4 : ω ^ 4 = -1 := by
  dsimp [ω]
  rw [← Complex.exp_nat_mul]
  have h : ((4 : ℕ) : ℂ) * (Complex.I * Real.pi / 4) = Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

private theorem ω_pow_8 : ω ^ 8 = 1 := by
  calc
    ω ^ 8 = (ω ^ 4) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [ω_pow_4]
    _ = 1 := by norm_num

private theorem ω_pow_mod_8 (k : ℕ) : ω ^ k = ω ^ (k % 8) := by
  have h := Nat.div_add_mod k 8
  conv_lhs => rw [← h, pow_add, pow_mul, ω_pow_8, one_pow, one_mul]

private theorem embedOp_app1 {S : Set Gate} {n : ℕ} (M : Matrix Bool Bool ℂ)
    (h : Gate.ofMatrix1 M ∈ S) (q : Fin n) :
    embedOp (app1 M h q).gate.mat (app1 M h q).wires =
      Matrix.of fun y z => if ∀ a : Fin n, a ≠ q → y a = z a then M (y q) (z q) else 0 := by
  ext y z
  change (if ∀ a : Fin n, a ∉ Set.range (fun _ : Fin 1 => q) → y a = z a
    then M (y q) (z q) else 0) = _
  have hr : ∀ a : Fin n, (a ∉ Set.range (fun _ : Fin 1 => q)) ↔ a ≠ q := by
    intro a; simp
  simp only [hr, Matrix.of_apply]

private theorem embedOp_tGate {n : ℕ} (q : Fin n) (h : Gate.ofMatrix1 gateT ∈ CliffordT) :
    embedOp (app1 gateT h q).gate.mat (app1 gateT h q).wires =
      Matrix.diagonal (fun x : Qubits n => ω ^ (if x q then 1 else 0)) := by
  rw [embedOp_app1]
  ext y z
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz
    simp only [ne_eq, implies_true, ↓reduceIte, gateT, Matrix.diagonal_apply]
    cases y q <;> simp [ω]
  · rw [if_neg hyz]
    split_ifs with h1
    · simp only [gateT, Matrix.diagonal_apply]
      have hq : y q ≠ z q := by
        intro hq
        apply hyz
        funext a
        by_cases ha : a = q
        · subst ha; exact hq
        · exact h1 a ha
      exact if_neg hq
    · rfl

private theorem diag_ω_pow {n : ℕ} (f : Qubits n → ℕ) (k : ℕ) :
    (Matrix.diagonal (fun x => ω ^ f x)) ^ k = Matrix.diagonal (fun x => ω ^ (k * f x)) := by
  rw [Matrix.diagonal_pow]
  congr 1
  funext x
  simp only [Pi.pow_apply, ← pow_mul, mul_comm]

private def permMatrix {α : Type*} [DecidableEq α] (f : α → α) : Matrix α α ℂ :=
  Matrix.of fun y z => if y = f z then 1 else 0

private theorem permMatrix_id {α : Type*} [DecidableEq α] :
    permMatrix (id : α → α) = 1 := by
  ext y z
  simp [permMatrix, Matrix.one_apply]

private theorem permMatrix_mul_permMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (f g : α → α) :
    permMatrix f * permMatrix g = permMatrix (f ∘ g) := by
  ext y z
  simp [permMatrix, Matrix.mul_apply]

private theorem permMatrix_cnot_mul_diag_mul {n : ℕ} (a t : Fin n) (hat : a ≠ t)
    (d : Qubits n → ℂ) (X : Matrix (Qubits n) (Qubits n) ℂ) :
    permMatrix (cnotFun a t) * (Matrix.diagonal d * X) =
      Matrix.diagonal (fun x => d (cnotFun a t x)) * (permMatrix (cnotFun a t) * X) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  ext y z
  simp only [permMatrix, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
    mul_ite, mul_zero, mul_one, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hyz : y = cnotFun a t z <;> simp [hyz, cnotFun_invol a t hat z]

private theorem diag_mul_diag_mul {α : Type*} [Fintype α] [DecidableEq α]
    (d₁ d₂ : α → ℂ) (X : Matrix α α ℂ) :
    Matrix.diagonal d₁ * (Matrix.diagonal d₂ * X) =
      Matrix.diagonal (fun x => d₁ x * d₂ x) * X := by
  rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]

private theorem embedOp_cnotApp {S : Set Gate} {n : ℕ} (h : Gate.ofMatrix2 cnot ∈ S)
    (a t : Fin n) (hat : a ≠ t) :
    embedOp (cnotApp h a t hat).gate.mat (cnotApp h a t hat).wires = permMatrix (cnotFun a t) := by
  ext y z
  rw [embedOp_cnotApp_apply h a t hat]
  rfl

private theorem midCircuit_unitary :
    midCircuit.unitary =
      Matrix.diagonal (fun x : Qubits 3 => if x 0 && x 1 && x 2 then (-1 : ℂ) else 1) := by
  have hunit : midCircuit.unitary = midCircuit.unitary * permMatrix id := by
    rw [permMatrix_id, Matrix.mul_one]
  rw [hunit, midCircuit]
  simp only [unitary_append, unitary_cons, unitary_nil, unitary_replicate, one_mul]
  simp only [tGate3, cnotGate3, embedOp_tGate, diag_ω_pow, embedOp_cnotApp]
  simp only [Matrix.mul_assoc,
    permMatrix_cnot_mul_diag_mul (0 : Fin 3) 1 (by decide),
    permMatrix_cnot_mul_diag_mul (2 : Fin 3) 1 (by decide),
    permMatrix_cnot_mul_diag_mul (0 : Fin 3) 2 (by decide),
    diag_mul_diag_mul]
  simp only [permMatrix_mul_permMatrix]
  have hid : (cnotFun (2 : Fin 3) 1 ∘ cnotFun 0 2 ∘ cnotFun 0 1 ∘ cnotFun 0 2 ∘ cnotFun 2 1 ∘
      cnotFun 0 1 ∘ id : Qubits 3 → Qubits 3) = id := by
    funext x k
    fin_cases k <;> cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
      simp [cnotFun, h0, h1, h2]
  rw [hid, permMatrix_id, Matrix.mul_one]
  congr 1
  funext x
  simp only [← pow_add]
  rw [ω_pow_mod_8,
    show (if (x 0 && x 1 && x 2) = true then (-1 : ℂ) else 1) =
      ω ^ (if x 0 && x 1 && x 2 then 4 else 0) by
        by_cases h0 : x 0 && x 1 && x 2 <;> simp [h0, ω_pow_4]]
  congr 1
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    simp [cnotFun, h0, h1, h2]

private theorem hadamard_pauliZ_hadamard : hadamard * pauliZ * hadamard = pauliX := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  ext a b
  cases a <;> cases b <;>
    simp [hadamard, pauliZ, pauliX, Matrix.mul_apply] <;>
    ring_nf <;> field_simp <;> simp [h2]

private theorem hGate3_2_apply (y x : Qubits 3) :
    embedOp (hGate3 2).gate.mat (hGate3 2).wires y x =
      if y 0 = x 0 ∧ y 1 = x 1 then hadamard (y 2) (x 2) else 0 := by
  rw [hGate3, embedOp_app1, Matrix.of_apply]
  have hr : (∀ a : Fin 3, a ≠ 2 → y a = x a) ↔ (y 0 = x 0 ∧ y 1 = x 1) := by
    constructor
    · intro h; exact ⟨h 0 (by decide), h 1 (by decide)⟩
    · intro ⟨h0, h1⟩ a ha
      fin_cases a
      · exact h0
      · exact h1
      · exact absurd rfl ha
  simp only [hr]

private theorem mul_diag_mul_apply {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) (d : α → ℂ) (y z : α) :
    (A * Matrix.diagonal d * B) y z = ∑ x : α, A y x * d x * B x z := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

private def qubits3Equiv : Qubits 3 ≃ Bool × Bool × Bool where
  toFun x := (x 0, x 1, x 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private theorem sum_qubits3 (f : Qubits 3 → ℂ) :
    (∑ x : Qubits 3, f x) = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f ![a, b, c] := by
  rw [← Equiv.sum_comp qubits3Equiv.symm]
  simp_rw [Fintype.sum_prod_type]
  rfl

private theorem toffoliCircuit_unitary : toffoliCircuit.unitary = toffoliMat := by
  rw [toffoliCircuit, unitary_append, unitary_append, unitary_cons, unitary_nil, one_mul]
  rw [midCircuit_unitary]
  ext y z
  rw [← Matrix.mul_assoc, mul_diag_mul_apply]
  simp only [hGate3_2_apply]
  by_cases hyz : y 0 = z 0 ∧ y 1 = z 1
  · have hsum : (∑ x : Qubits 3,
        (if y 0 = x 0 ∧ y 1 = x 1 then hadamard (y 2) (x 2) else 0) *
          (if (x 0 && x 1 && x 2) = true then (-1 : ℂ) else 1) *
          (if x 0 = z 0 ∧ x 1 = z 1 then hadamard (x 2) (z 2) else 0)) =
        ∑ c : Bool, hadamard (y 2) c * (if z 0 && z 1 && c then (-1 : ℂ) else 1) *
          hadamard c (z 2) := by
      rw [sum_qubits3]
      rw [Fintype.sum_eq_single (z 0) (fun a ha => by simp [hyz.1, ha.symm])]
      rw [Fintype.sum_eq_single (z 1) (fun b hb => by simp [hyz.2, hb.symm])]
      simp [hyz.1, hyz.2]
    rw [hsum]
    by_cases h01 : z 0 = true ∧ z 1 = true
    · simp only [h01.1, h01.2, Bool.true_and]
      have hzh : ∑ c : Bool, hadamard (y 2) c * (if c = true then (-1 : ℂ) else 1) *
          hadamard c (z 2) = (hadamard * pauliZ * hadamard) (y 2) (z 2) := by
        simp [Matrix.mul_apply, pauliZ]
      rw [hzh, hadamard_pauliZ_hadamard]
      cases hy2 : y 2 <;> cases hz2 : z 2 <;>
        simp [pauliX, toffoliMat, hyz.1, hyz.2, h01.1, h01.2, hy2, hz2]
    · have hfalse : (z 0 && z 1) = false := by
        cases h0 : z 0 <;> cases h1 : z 1 <;> simp_all
      simp only [hfalse, Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_one]
      have hh : ∑ c : Bool, hadamard (y 2) c * hadamard c (z 2) =
          (hadamard * hadamard) (y 2) (z 2) := rfl
      rw [hh, hadamard_mul_self, Matrix.one_apply]
      simp [toffoliMat, hyz.1, hyz.2, hfalse]
  · have hzero : (∑ x : Qubits 3,
        (if y 0 = x 0 ∧ y 1 = x 1 then hadamard (y 2) (x 2) else 0) *
          (if (x 0 && x 1 && x 2) = true then (-1 : ℂ) else 1) *
          (if x 0 = z 0 ∧ x 1 = z 1 then hadamard (x 2) (z 2) else 0)) = 0 := by
      refine Finset.sum_eq_zero (fun x _ => ?_)
      by_cases h1 : y 0 = x 0 ∧ y 1 = x 1
      · have h2 : ¬ (x 0 = z 0 ∧ x 1 = z 1) := fun h2 =>
          hyz ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul, zero_mul]
    rw [hzero]
    simp only [toffoliMat, Matrix.of_apply]
    rw [if_neg (fun h => hyz ⟨h.1, h.2.1⟩)]


private def notCirc : Circuit CliffordT 1 :=
  [app1 hadamard hadamard_mem 0] ++ List.replicate 4 (app1 gateT gateT_mem 0) ++
  [app1 hadamard hadamard_mem 0]

private theorem notCirc_unitary : notCirc.unitary = (Gate.ofMatrix1 pauliX).mat := by
  rw [notCirc,unitary_append,unitary_append,unitary_replicate]
  simp only [unitary_cons,unitary_nil,one_mul,gateApp1_unitary_eq]
  have hpow : (gateT.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) ^ 4 =
      (gateT ^ 4).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) := by
    rw [pow_succ,pow_succ,pow_succ,pow_one,pow_succ,pow_succ,pow_succ,pow_one,
      ← submatrix1_mul,← submatrix1_mul,← submatrix1_mul]
  rw [hpow,gateT_pow_4,← submatrix1_mul,← submatrix1_mul]
  change ((hadamard * (pauliZ * hadamard)).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) =
    pauliX.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)
  rw [← Matrix.mul_assoc,hadamard_pauliZ_hadamard]

private def liftCirc {S : Set Gate} {k n : ℕ} (w : Fin k ↪ Fin n) (c : Circuit S k) : Circuit S n :=
  c.map fun g => ⟨g.gate,g.mem,g.wires.trans w⟩

private theorem lift_unitary {S : Set Gate} {k n : ℕ} (w : Fin k ↪ Fin n) (c : Circuit S k) :
    (liftCirc w c).unitary = embedOp c.unitary w := by
  induction c with
  | nil => simp [liftCirc,unitary_nil,embedOp_one]
  | cons g c ih =>
    change Circuit.unitary (⟨g.gate,g.mem,g.wires.trans w⟩ :: liftCirc w c) = _
    rw [unitary_cons,ih,unitary_cons,embedOp_mul,embedOp_trans]

private theorem compile_gate {n : ℕ} (g : GateApp gatesRev n) :
    ∃ c : Circuit CliffordT n, c.size ≤ 33 ∧ c.unitary = embedOp g.gate.mat g.wires := by
  obtain ⟨g,hg,w⟩ := g
  have hh : g = Gate.ofMatrix1 pauliX ∨ g = Gate.ofMatrix2 cnot ∨ g = toffoli := by
    simpa [gatesRev,toffoli,toffoliMat] using hg
  rcases hh with rfl|rfl|rfl
  · change Fin 1 ↪ Fin n at w
    refine ⟨liftCirc w notCirc,?_,?_⟩
    · change (liftCirc w notCirc).length ≤ 33
      simp [liftCirc,notCirc]
    · change (liftCirc w notCirc).unitary = embedOp ((Gate.ofMatrix1 pauliX).mat) w
      exact (lift_unitary w notCirc).trans (congrArg (fun M => embedOp M w) notCirc_unitary)
  · refine ⟨[⟨Gate.ofMatrix2 cnot,cnot_mem,w⟩],?_,?_⟩
    · simp [Circuit.size]
    · simp [unitary_cons,unitary_nil]
  · change Fin 3 ↪ Fin n at w
    refine ⟨liftCirc w toffoliCircuit,?_,?_⟩
    · have h : (liftCirc w toffoliCircuit).size = toffoliCircuit.size := by
        simp [liftCirc,Circuit.size]
      rw [h,toffoliCircuit_size]
    · change (liftCirc w toffoliCircuit).unitary = embedOp toffoliMat w
      exact (lift_unitary w toffoliCircuit).trans (congrArg (fun M => embedOp M w) toffoliCircuit_unitary)

theorem compile_rev {n : ℕ} (c : Circuit gatesRev n) :
    ∃ d : Circuit CliffordT n, d.size ≤ 33*c.size ∧ d.unitary = c.unitary := by
  induction c with
  | nil => exact ⟨[],by simp [Circuit.size],rfl⟩
  | cons g c ih =>
    obtain ⟨a,ha,he⟩ := compile_gate g
    obtain ⟨b,hb,hbe⟩ := ih
    refine ⟨a++b,?_,?_⟩
    · simp only [Circuit.size,List.length_append,List.length_cons] at *
      omega
    · rw [unitary_append,unitary_cons,he,hbe]
end
end GapCompile

theorem solution {n : ℕ} (c : Circuit gatesRev n) :
    ∃ d : Circuit CliffordT n, d.size ≤ 33*c.size ∧ d.unitary = c.unitary :=
  GapCompile.compile_rev c
