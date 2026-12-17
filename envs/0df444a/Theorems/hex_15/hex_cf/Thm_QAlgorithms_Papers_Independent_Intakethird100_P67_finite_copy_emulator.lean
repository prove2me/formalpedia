-- Prove2me | Theorems.hex_15.hex_cf.Thm_QAlgorithms_Papers_Independent_Intakethird100_P67_finite_copy_emulator
-- name    : QAlgorithms.Papers.Independent.Intakethird100.P67.finite_copy_emulator
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:30:49.211741+00:00
-- url     : https://prove2.me/theorems/15cfe5ba-b51f-5d1e-9d03-44181533d8a2
-- title:
--   Finite-copy simulation of the ideal emulator at fixed round count
-- statement:
--   There is an absolute constant $A>0$ and a single family of sample circuits independent of the unknown states and unitary. Fix $n$ qubits, $k\ge 2$ labels, an anchor, $T\ge 0$ rounds and $m\ge 1$ copies per simulated reflection. Put $R=4T+1$. Each history uses at most $ARm$ supplied registers and $ARmn$ elementary gates.
--
--   For normalized pure samples and a density operator $\rho$ on their span, let $E_T$ denote the ideal emulator and $F_{T,m}$ the circuit output averaged over independent nonanchor histories using the input and output records of $U$. For every unitary $U$, the trace distance satisfies
--
--   $$D(F_{T,m}(\rho),U\rho U^\dagger)\le D(E_T(\rho),U\rho U^\dagger)+AR/m.$$
--
--   This is the accumulated simulation error estimate before choosing a spectral stopping time.
-- source:
--   https://arxiv.org/pdf/1606.02734v2, p. 19, Eqs. (B19)–(B21), pp. 20–21, Eqs. (C6)–(C11). Fixed-round bound specialized to the mission circuit model.

import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67

noncomputable section

open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

open MeasureTheory Filter

namespace QAlgorithms.Papers.Independent.Intakethird100.P67

variable {I J K L A : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]

theorem finite_copy_emulator :
    ∃ (A : ℝ) (F : EmulatorFamily), 0 < A ∧
    ∀ (n k : ℕ), 2 ≤ k → ∀ (a : Fin k) (T m : ℕ), 1 ≤ m →
      let calls : ℝ := 4 * T + 1
      let cost := A * calls * m
      (∀ h : Fin T → Fin k, ((F n k a T m h).copies : ℝ) ≤ cost ∧
        ((F n k a T m h).gates.length : ℝ) ≤ cost * n) ∧
      (∀ (phi : Fin k → EuclideanSpace ℂ (Qubits n)), (∀ j, IsState (phi j)) →
      ∀ (U : Matrix.unitaryGroup (Qubits n) ℂ) (rho : Matrix (Qubits n) (Qubits n) ℂ),
        IsDensityMatrix rho → InSampleSupport (pureSamples phi) rho →
        traceDistance
          (∑ h : Fin T → Fin k, (historyWeight (nonanchorProbability a) h : ℂ) •
            (F n k a T m h).output (inputOutputRecords phi (U : Matrix (Qubits n) (Qubits n) ℂ)) rho)
          (densityConjugation (U : Matrix (Qubits n) (Qubits n) ℂ) rho)
          ≤ traceDistance (emulate phi a (U : Matrix (Qubits n) (Qubits n) ℂ) T rho)
              (densityConjugation (U : Matrix (Qubits n) (Qubits n) ℂ) rho) +
            A * calls / m) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P67

end
