-- Prove2me | Theorems.hex_03.hex_27.Thm_QAlgorithms_Papers_Independent_Intakethird100_P67_basis_wire_processor
-- name    : QAlgorithms.Papers.Independent.Intakethird100.P67.basis_wire_processor
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T18:08:59.580888+00:00
-- url     : https://prove2.me/theorems/0327494d-35fc-599f-a8f8-fa6dc3f3ab8e
-- title:
--   Basis action of a fixed wire layout for controlled exchange pulses
-- statement:
--   Fix an arbitrary numbering of the wires for an $n$-qubit system, an $n$-qubit anchor, $L$ reference registers of $n$ qubits each, $T$ work bits and two helpers. All non-port bits start at one. A classical command for block $j$ either selects a work bit and an optional Hadamard or disables the control and specifies an anchor exchange. There are no sample vectors or unknown unitaries in this statement.
--
--   Implement the first $L$ pulses with preparation of length at most $T+1$ and at most five instructions per pulse. Allowed instructions are elementary gates and rotations about a helper flip times a controlled register swap. For $n=0$ the physical program must be empty. At pulse $i$ use command $j=\lfloor i/m\rfloor$. The logical matrix $V_i$ acts on system, work (including the anchor) and just the current reference. It applies $\cos(\pi/m)I+i\sin(\pi/m)W_j$ with the selected controlled swap $W_j$. At each block end negate the inactive sector and apply the specified Hadamard or anchor exchange.
--
--   For a string $t$ of computational reference values, let $Z_t$ insert it into the physical layout with the prescribed auxiliary bits. Let $H_0$ insert the minus history in logical coordinates. Supply encodings $A_i(t)$ of system and work such that preparation sends $Z_t$ to $A_0(t)H_0$ and
--   $$G_i A_i(t)=\sum_b A_{i+1}(t[i\gets b])\,\langle b|V_i|t_i\rangle.$$
--   The last encoding must be $I\otimes R_t$ in coordinates that separate the system ports from all other wires, with $R_t^\dagger R_u=\delta_{tu} I$.
-- source:
--   https://arxiv.org/pdf/1606.02734v2, Appendix C, pp. 19–21, Eqs. (C5)–(C11) and Fig. 5. Derived basis-column specification for the circuit, with one reference register per pulse, one anchor and two auxiliary bits.

import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67

noncomputable section

open scoped Kronecker ComplexConjugate Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

open MeasureTheory Filter

namespace QAlgorithms.Papers.Independent.Intakethird100.P67

variable {I J K L A : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]

theorem basis_wire_processor (n T L m N : ℕ) (hm : 1 ≤ m)
    (q : ((Fin n ⊕ (Fin (L+1) × Fin n)) ⊕ (Fin T ⊕ Bool)) ≃ Fin N)
    (cmd : ℕ → Option (Fin T × Bool)) :
      let p0 : (Fin n ⊕ (Fin (L+1) × Fin n)) ↪ Fin N :=
        ⟨fun p => q (.inl p),fun _ _ h => Sum.inl.inj (q.injective h)⟩
      let Op := ℕ × Matrix (Qubits N) (Qubits N) ℂ
      ∃ (start : List Op) (steps : ℕ → List Op),
      let plan := start ++ (List.range L).flatMap steps
      (∀ g ∈ plan,
        (g.1 = 1 ∧ ∃ e : ElementaryGate N, g.2 = elementaryMatrix e) ∨
        (g.1 = 2*n+1 ∧ ∃ (θ : ℝ) (w : (Bool ⊕ (Fin n × Bool)) ↪ Fin N)
          (p : Qubits N → Qubits N),
          (∀ y, p y (w (.inl false)) = !(y (w (.inl false))) ∧
            p y (w (.inl true)) = y (w (.inl true)) ∧
            (∀ i b, p y (w (.inr (i,b))) = if y (w (.inl true)) then
              y (w (.inr (i,!b))) else y (w (.inr (i,b)))) ∧
            (∀ q, q ∉ Set.range w → p y q = y q)) ∧
          g.2 = (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) •
            Matrix.of (fun x y => if x = p y then 1 else 0))) ∧
      start.length ≤ T+1 ∧ (∀ i < L, (steps i).length ≤ 5) ∧
      (n = 0 → plan = []) ∧
      let prep := (start.map Prod.snd).foldl (fun V g => g * V) 1
      let G := fun i => ((steps i).map Prod.snd).foldl (fun V g => g * V) 1
      ∃ r : ℕ,
      let D := Qubits n × Qubits r
      ∃ (post : ℕ → Matrix D D ℂ)
        (c : ℕ → Qubits r → Bool),
      let θ := Real.pi / m
      let F0 := fun j => Matrix.diagonal (fun x : D => if c j x.2 then (1 : ℂ) else -1)
      let Swap := fun j => Matrix.of fun x y : D × Qubits n =>
        if x = (if c j y.1.2 then ((y.2,y.1.2),y.1.1) else y) then (1 : ℂ) else 0
      let B0 := fun i : ℕ => if i % m + 1 = m then post (i/m) * F0 (i/m) else 1
      let V := fun i => (B0 i ⊗ₖ (1 : Matrix (Qubits n) (Qubits n) ℂ)) *
        ((Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • Swap (i/m))
      (∀ j, post j ∈ unitary _) ∧
      let Tape := Fin L → Qubits n
      ∃ (w : Qubits T × Qubits n ≃ Qubits r)
        (A : ℕ → Tape → Matrix (Qubits N) D ℂ)
        (s : ℕ) (e : Qubits n × Qubits s ≃ Qubits N)
        (R : Tape → Matrix (Qubits s) (Qubits r) ℂ),
      let p := fun l => p0 (.inl l)
      let Z := fun t : Tape => Matrix.of fun (x : Qubits N) (y : Qubits n × Qubits n) =>
        if (∀ i, i ∉ Set.range p0 → x i = true) ∧
          (fun (i : Fin L) (j : Fin n) => x (p0 (.inr (i.succ,j)))) = t ∧
          ((fun j => x (p j)),(fun j => x (p0 (.inr (0,j))))) = y then (1:ℂ) else 0
      let H0 := Matrix.of fun (x : D) (y : Qubits n × Qubits n) =>
        if (x.1,(w.symm x.2).2) = y then minusRegister T (w.symm x.2).1 else 0
      let f := fun x : (Qubits n × Qubits T) × Qubits n => (x.1.1,w (x.1.2,x.2))
      let flip := fun x : (Qubits n × Qubits T) × Qubits n => ((x.2,x.1.2),x.1.1)
      let Id := (1 : Matrix (Qubits n) (Qubits n) ℂ)
      (∀ j, match cmd j with
        | none => (∀ y, c j y = false) ∧
            (post j).submatrix f f = (1 : Matrix ((Qubits n × Qubits T) × Qubits n)
              ((Qubits n × Qubits T) × Qubits n) ℂ).submatrix flip id
        | some (i,t) =>
            (∀ x y, c j (w (x,y)) = x i) ∧
            (post j).submatrix f f = (if t then
              onAncilla (Id ⊗ₖ QAlgorithms.hadamard) i ⊗ₖ Id else 1)) ∧
      (∀ t, prep * Z t = A 0 t * H0) ∧
      (∀ (i : Fin L) (t : Tape), G i.val * A i.val t =
        ∑ b : Qubits n, A (i.val+1) (Function.update t i b) *
          (V i.val).submatrix (fun x => (x,b)) (fun x => (x,t i))) ∧
      (∀ x a l, e (x,a) (p l) = x l) ∧
      (∀ x y a b, (∀ q, q ∉ Set.range p → e (x,a) q = e (y,b) q) ↔ a=b) ∧
      (∀ a b, (R a)ᴴ * R b = if a = b then 1 else 0) ∧
      (∀ d x, (A L d).submatrix (fun a => e (x,a)) id =
        R d * (1 : Matrix D D ℂ).submatrix (fun b => (x,b)) id) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P67

end
