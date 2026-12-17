-- Prove2me | Theorems.hex_10.hex_3d.Thm_QAlgorithms_Papers_Independent_Intakethird100_P67_controlled_swap_history_dilation
-- name    : QAlgorithms.Papers.Independent.Intakethird100.P67.controlled_swap_history_dilation
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T04:07:30.910526+00:00
-- url     : https://prove2.me/theorems/103daa58-d22d-5385-9179-1ce141a69f93
-- title:
--   Controlled partial swaps for a fixed emulator history and their reference-return amplitude
-- statement:
--   Fix $n$ system qubits, $k\ge2$ labels, an anchor, a history of $T$ rounds, and $m\ge1$ copies per reflection. A single sample circuit family, chosen before the samples and unitary, uses at most $B(4T+1)m$ copies and $Bn(4T+1)m$ gates per history for an absolute $B>0$.
--
--   For each normalized sample family and unitary, the implemented and ideal histories admit the following joint description, uniform in the input density matrix. Put $L=(4T+1)m$ and $\delta=1-\cos(\pi/m)$. The system and a finite work register start in $X_0=Y_0=\rho\otimes\sigma$. At each step $i<L$, there are a unitary $V_i$, an orthogonal projector $Q_i$, and an isometry $J_i$ into the work system with one additional $n$-qubit reference. In a basis of the discarded reference with its initial state first, the relations are
--
--   $$\langle 0|_{\rm ref} J_i=V_i(I-\delta Q_i),\qquad X_{i+1}=\operatorname{Tr}_{\rm ref} J_iX_iJ_i^\dagger,\qquad Y_{i+1}=V_iY_iV_i^\dagger.$$
--
--   The system marginal of $X_L$ is the elementary circuit output. That of $Y_L$ is the ideal forward history followed by discarding the system, inserting the output anchor and applying the transported reverse history. The work register may retain the discarded system. Exact operations may be absorbed in adjacent steps or represented with $Q_i=0$.
--
--   This fixed-history formulation of controlled partial swaps isolates circuit synthesis and the exact reference-return amplitude from the accumulated error estimate. The reference basis is used only in the mathematical dilation.
-- source:
--   https://arxiv.org/pdf/1606.02734v2, pp. 19–21, Eqs. (B19)–(B21), (C5)–(C11), and pp. 13–15, Fig. 5. Derived isometry formulation for pure references, with the inactive control phase in (C7) corrected by a single-qubit gate.

import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67

noncomputable section

open scoped Kronecker ComplexConjugate Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

open MeasureTheory Filter

namespace QAlgorithms.Papers.Independent.Intakethird100.P67

variable {I J K L A : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]

theorem controlled_swap_history_dilation :
    ∃ (B : ℝ) (F : EmulatorFamily), 0 < B ∧
    ∀ (n k : ℕ), 2 ≤ k → ∀ (a : Fin k) (T m : ℕ), 1 ≤ m → ∀ h : Fin T → Fin k,
      let cost := B * (4 * (T : ℝ) + 1) * m
      let L := (4*T+1)*m
      let δ := 1 - Real.cos (Real.pi / m)
      ((F n k a T m h).copies : ℝ) ≤ cost ∧
      ((F n k a T m h).gates.length : ℝ) ≤ cost * n ∧
      ∀ (phi : Fin k → EuclideanSpace ℂ (Qubits n)), (∀ j, IsState (phi j)) →
      ∀ U : Matrix.unitaryGroup (Qubits n) ℂ,
      let u := (U : Matrix (Qubits n) (Qubits n) ℂ)
      let W := erasureGate phi a
      ∃ r : ℕ,
      let D := Qubits n × Qubits r
      ∃ (σ : Matrix (Qubits r) (Qubits r) ℂ)
        (V Q : ℕ → Matrix D D ℂ)
        (J : ℕ → Matrix (D × Qubits n) D ℂ),
      IsDensityMatrix σ ∧
      (∀ i < L, V i ∈ unitary _ ∧ (Q i)ᴴ = Q i ∧ Q i * Q i = Q i ∧
        (J i)ᴴ * J i = 1 ∧
        (J i).submatrix (fun x => (x, fun _ => false)) id = V i * (1 - (δ : ℂ) • Q i)) ∧
      ∀ rho : Matrix (Qubits n) (Qubits n) ℂ, IsDensityMatrix rho →
      ∃ X Y : ℕ → Matrix D D ℂ,
        X 0 = rho ⊗ₖ σ ∧ Y 0 = X 0 ∧
        (∀ i < L, X (i+1) = traceRight (J i * X i * (J i)ᴴ) ∧
          Y (i+1) = densityConjugation (V i) (Y i)) ∧
        traceRight (X L) = (F n k a T m h).output (inputOutputRecords phi u) rho ∧
        traceRight (Y L) = traceRight (densityConjugation
          (historyUnitary (transportedGate u W) h)ᴴ
          (pureDensity (act u (phi a)) ⊗ₖ traceLeft (densityConjugation (historyUnitary W h)
            (rho ⊗ₖ pureDensity (minusRegister T))))) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P67

end
