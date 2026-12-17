-- Prove2me | Theorems.hex_34.hex_49.Thm_QAlgorithms_Papers_Independent_Intakethird100_P67_register_pulse_history
-- name    : QAlgorithms.Papers.Independent.Intakethird100.P67.register_pulse_history
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T05:18:41.633695+00:00
-- url     : https://prove2.me/theorems/3449ef75-02c3-57e7-8fc5-b2c79b9cd547
-- title:
--   Register program and fresh-reference dynamics for a fixed emulator history
-- statement:
--   Fix an $n$-qubit system, $k\ge 2$ labels, anchor $a$, length-$T$ history and $m\ge1$. There is a layout of the system, independent labeled sample copies and auxiliary bits, and a program fixed before the sample vectors, unknown unitary and input state. Only the layout fields of the sample circuit are used. The program supplies its own gates. For an absolute $B>0$ it uses at most $BL$ copies and weight $BnL$, where $L=(4T+1)m$.
--
--   Elementary gates have weight one. A register instruction of weight $2n+1$ acts on distinct helper, control and two $n$-qubit registers by
--   $$\cos(t) I+i\sin(t)(X_{\rm helper}\otimes\mathrm{controlled\ swap}),$$
--   with identity on spectators. The output is the marginal on the system ports after the ordered program.
--
--   For each normalized sample family and unitary, there is a common description for all input densities. Start both evolutions in $\rho\otimes\sigma$ on system and workspace. At step $j<L$, use a Hermitian involution $S_j$ on these registers and a fresh reference, written in coordinates with the initial reference first. Its first diagonal reference block $P_j$ is idempotent. Put $\theta=\pi/m$. The actual step applies $\cos(\theta)I+i\sin(\theta)S_j$, applies a fixed unitary $B_j$ on system and workspace and traces out the reference. The ideal step applies
--   $$B_j[I+(e^{i\theta}-1)P_j].$$
--   The actual final system marginal equals the program output. The ideal marginal equals the forward erasure history followed by system replacement with the output anchor and the inverse transported history.
--
--   This register synthesis statement separates history scheduling, state preparation and marginal identities from the compilation of a register instruction and the analysis of its reference-return amplitude.
-- source:
--   https://arxiv.org/pdf/1606.02734v2, pp. 13–15, Fig. 5 and pp. 19–21, Appendix C, Eqs. (C5)–(C11). Derived register formulation of the forward and reverse circuit, with the helper retained explicitly and the inactive phase of (C7) correctable in the exact unitary.

import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67

noncomputable section

open scoped Kronecker ComplexConjugate Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

open MeasureTheory Filter

namespace QAlgorithms.Papers.Independent.Intakethird100.P67

variable {I J K L A : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]

theorem register_pulse_history :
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
      ∀ (phi : Fin k → EuclideanSpace ℂ (Qubits n)), (∀ j, IsState (phi j)) →
      ∀ U : Matrix.unitaryGroup (Qubits n) ℂ,
      let u := (U : Matrix (Qubits n) (Qubits n) ℂ)
      let W := erasureGate phi a
      ∃ r : ℕ,
      let D := Qubits n × Qubits r
      ∃ (σ : Matrix (Qubits r) (Qubits r) ℂ)
        (B' : ℕ → Matrix D D ℂ)
        (S : ℕ → Matrix (D × Qubits n) (D × Qubits n) ℂ),
      let z : D → D × Qubits n := fun x => (x,fun _ => false)
      let P := fun i => (S i).submatrix z z
      let θ := Real.pi / m
      let V := fun i => B' i * (1 + ((Real.cos θ : ℂ) + Complex.I * Real.sin θ - 1) • P i)
      let J := fun i => ((B' i ⊗ₖ (1 : Matrix (Qubits n) (Qubits n) ℂ)) *
        ((Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • S i)).submatrix id z
      IsDensityMatrix σ ∧
      (∀ i < L, B' i ∈ unitary _ ∧ (S i)ᴴ = S i ∧ S i * S i = 1 ∧ P i * P i = P i) ∧
      ∀ rho : Matrix (Qubits n) (Qubits n) ℂ, IsDensityMatrix rho →
      ∃ X Y : ℕ → Matrix D D ℂ,
        X 0 = rho ⊗ₖ σ ∧ Y 0 = X 0 ∧
        (∀ i < L, X (i+1) = traceRight (J i * X i * (J i)ᴴ) ∧
          Y (i+1) = densityConjugation (V i) (Y i)) ∧
        traceRight (X L) = (let A := (plan.map Prod.snd).foldl (fun V G => G * V) 1
          let R := densityConjugation A (C.initial (inputOutputRecords phi u) rho)
          fun i j => ∑ x : Qubits C.N, ∑ y : Qubits C.N,
            if (∀ l, x (C.ports (.inl l)) = i l ∧ y (C.ports (.inl l)) = j l) ∧
              (∀ q, q ∉ Set.range (fun l => C.ports (.inl l)) → x q = y q) then R x y else 0) ∧
        traceRight (Y L) = traceRight (densityConjugation
          (historyUnitary (transportedGate u W) h)ᴴ
          (pureDensity (act u (phi a)) ⊗ₖ traceLeft (densityConjugation (historyUnitary W h)
            (rho ⊗ₖ pureDensity (minusRegister T))))) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P67

end
