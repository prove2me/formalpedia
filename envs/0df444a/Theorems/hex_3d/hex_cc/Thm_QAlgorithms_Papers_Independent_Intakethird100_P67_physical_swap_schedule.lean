-- Prove2me | Theorems.hex_3d.hex_cc.Thm_QAlgorithms_Papers_Independent_Intakethird100_P67_physical_swap_schedule
-- name    : QAlgorithms.Papers.Independent.Intakethird100.P67.physical_swap_schedule
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T06:41:57.115484+00:00
-- url     : https://prove2.me/theorems/3dcc0d9b-6b5a-5666-aead-586a67f8a43f
-- title:
--   Physical schedule of controlled swaps and sample reflections for a fixed history
-- statement:
--   Fix a classical erasure history of length $T$, an anchor and $m\ge 1$. Construct a layout and program independent of the sample states and unknown unitary. With $L=(4T+1)m$, the copy count is at most $BL$ and the weight at most $BnL$ for an absolute $B>0$. Elementary gates cost one and rotations about a helper flip times a controlled register swap cost $2n+1$. Factor the program into preparation and $L$ physical steps $G_i$.
--
--   In logical coordinates, the work register starts with the minus history and output anchor. Each of $4T+1$ blocks has a normalized sample $v_j$, a Boolean control $c_j$ on work coordinates and an exact final unitary $D_j$. For the ideal schedule each block consists of the controlled sample reflection followed by $D_j$. Their ordered product must be forward erasure, exchange with the output anchor, and inverse transported erasure.
--
--   For the physical schedule block $j$ uses $m$ fresh references. Each step inserts $v_j$ and applies $\cos(\pi/m)I+i\sin(\pi/m)W_j$ with $W_j$ the literal swap controlled by $c_j$. The last step also negates the inactive branch and then applies $D_j$. Denote this step including insertion by $J_i$. For each string $d$ of spent computational reference indices, provide maps $E_i(d)$ into the physical wires such that preparation embeds the initial logical density by $E_0$ and
--   $$G_i E_i(d)=\sum_b E_{i+1}(b,d)\langle b|_{\rm ref}J_i.$$
--   In coordinates separating the actual system ports from the other wires the final maps must be $I\otimes R_d$ with $R_a^\dagger R_b=\delta_{ab}I$. These are ordinary computational basis indices for the discarded samples, without any sample-dependent basis rotation.
-- source:
--   https://arxiv.org/pdf/1606.02734v2, pp. 3–4, Eqs. (9)–(11), Fig. 5 and pp. 19–21, Eqs. (C5)–(C11). Derived scheduling problem in the computational basis, with the inactive phase in (C7) explicitly compensated and a spare block for system replacement.

import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67

noncomputable section

open scoped Kronecker ComplexConjugate Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

open MeasureTheory Filter

namespace QAlgorithms.Papers.Independent.Intakethird100.P67

variable {I J K L A : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]

theorem physical_swap_schedule :
    ∃ (B : ℝ) (F : EmulatorFamily), 0 < B ∧
    ∀ (n k : ℕ), 2 ≤ k → ∀ (a : Fin k) (T m : ℕ), 1 ≤ m → ∀ h : Fin T → Fin k,
      let cost := B * (4 * (T : ℝ) + 1) * m
      let L := (4*T+1)*m
      let C := F n k a T m h
      ∃ plan : List (ℕ × Matrix (Qubits C.N) (Qubits C.N) ℂ),
      (∀ g ∈ plan,
        (g.1 = 1 ∧ ∃ e : ElementaryGate C.N, g.2 = elementaryMatrix e) ∨
        (g.1 = 2*n+1 ∧ ∃ (θ : ℝ) (w : (Bool ⊕ (Fin n × Bool)) ↪ Fin C.N)
          (p : Qubits C.N → Qubits C.N),
          (∀ y, p y (w (.inl false)) = !(y (w (.inl false))) ∧
            p y (w (.inl true)) = y (w (.inl true)) ∧
            (∀ i b, p y (w (.inr (i,b))) = if y (w (.inl true)) then
              y (w (.inr (i,!b))) else y (w (.inr (i,b)))) ∧
            (∀ q, q ∉ Set.range w → p y q = y q)) ∧
          g.2 = (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) •
            Matrix.of (fun x y => if x = p y then 1 else 0))) ∧
      (C.copies : ℝ) ≤ cost ∧
      ((plan.map Prod.fst).sum : ℕ) ≤ cost * n ∧
      ∃ (prep : Matrix (Qubits C.N) (Qubits C.N) ℂ)
        (G : ℕ → Matrix (Qubits C.N) (Qubits C.N) ℂ),
      (plan.map Prod.snd).foldl (fun V g => g * V) 1 =
        (List.range L).foldl (fun V i => G i * V) 1 * prep ∧
      ∀ (phi : Fin k → EuclideanSpace ℂ (Qubits n)), (∀ j, IsState (phi j)) →
      ∀ U : Matrix.unitaryGroup (Qubits n) ℂ,
      let u := (U : Matrix (Qubits n) (Qubits n) ℂ)
      let W := erasureGate phi a
      ∃ r : ℕ,
      let D := Qubits n × Qubits r
      ∃ (σ : Matrix (Qubits r) (Qubits r) ℂ)
        (post : ℕ → Matrix D D ℂ)
        (c : ℕ → Qubits r → Bool) (v : ℕ → EuclideanSpace ℂ (Qubits n)),
      let θ := Real.pi / m
      let F0 := fun j => Matrix.diagonal (fun x : D => if c j x.2 then (1 : ℂ) else -1)
      let Refl := fun j => Matrix.of fun x y : D => if x.2 = y.2 then
        if c j x.2 then sampleReflection (v j) x.1 y.1 else
          (1 : Matrix (Qubits n) (Qubits n) ℂ) x.1 y.1 else 0
      let Swap := fun j => Matrix.of fun x y : D × Qubits n =>
        if x = (if c j y.1.2 then ((y.2,y.1.2),y.1.1) else y) then (1 : ℂ) else 0
      let Ins := fun j => Matrix.of fun (x : D × Qubits n) (y : D) =>
        if x.1 = y then v j x.2 else 0
      let B0 := fun i : ℕ => if i % m + 1 = m then post (i/m) * F0 (i/m) else 1
      let J := fun i => (((B0 i) ⊗ₖ (1 : Matrix (Qubits n) (Qubits n) ℂ)) *
        ((Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • Swap (i/m))) * Ins (i/m)
      IsDensityMatrix σ ∧
      (∀ j, post j ∈ unitary _ ∧ IsState (v j)) ∧
      ∃ (w : Qubits T × Qubits n ≃ Qubits r)
        (E : (i : ℕ) → (Fin i → Qubits n) → Matrix (Qubits C.N) D ℂ)
        (s : ℕ) (e : Qubits n × Qubits s ≃ Qubits C.N)
        (R : (Fin L → Qubits n) → Matrix (Qubits s) (Qubits r) ℂ),
      let p := fun l => C.ports (.inl l)
      let f := fun x : (Qubits n × Qubits T) × Qubits n => (x.1.1,w (x.1.2,x.2))
      let flip := fun x : (Qubits n × Qubits T) × Qubits n => ((x.2,x.1.2),x.1.1)
      let Id := (1 : Matrix (Qubits n) (Qubits n) ℂ)
      σ.submatrix w w = pureDensity (minusRegister T) ⊗ₖ pureDensity (act u (phi a)) ∧
      ((List.range (4*T+1)).foldl (fun A j => (post j * Refl j) * A) 1).submatrix f f =
        ((historyUnitary (transportedGate u W) h)ᴴ ⊗ₖ Id) *
        (historyUnitary W h ⊗ₖ Id).submatrix flip id ∧
      (∀ rho : Matrix (Qubits n) (Qubits n) ℂ, IsDensityMatrix rho →
        densityConjugation prep (C.initial (inputOutputRecords phi u) rho) =
          E 0 default * (rho ⊗ₖ σ) * (E 0 default)ᴴ) ∧
      (∀ i < L, ∀ d, G i * E i d =
        ∑ b : Qubits n, E (i+1) (Fin.cons b d) * (J i).submatrix (fun x => (x,b)) id) ∧
      (∀ x a l, e (x,a) (p l) = x l) ∧
      (∀ x y a b, (∀ q, q ∉ Set.range p → e (x,a) q = e (y,b) q) ↔ a=b) ∧
      (∀ a b, (R a)ᴴ * R b = if a = b then 1 else 0) ∧
      (∀ d x, (E L d).submatrix (fun a => e (x,a)) id =
        R d * (1 : Matrix D D ℂ).submatrix (fun b => (x,b)) id) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P67

end
