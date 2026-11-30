-- Prove2me | Theorems.hex_01.hex_2d.Thm_QuantumOnePCA369_PauliPCA_trace_compress_le
-- name    : QuantumOnePCA369.PauliPCA.trace_compress_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:38:23.205126+00:00
-- url     : https://prove2.me/theorems/012d371f-2fa1-4e79-8661-ebcdf188fa19
-- title:
--   Compression by an isometry does not increase the trace of a PSD matrix (proof of Lemma 4.3)
-- statement:
--   Let $A\in\mathbb C^{d\times d}$ be positive semidefinite and let $U\in\mathbb C^{d\times w}$ have orthonormal columns ($U^\dagger U=I_w$). Then the compression of $A$ to the range of $U$ has no larger trace:
--
--   $$\operatorname{tr}\big(U^\dagger AU\big)\le\operatorname{tr}(A).$$
--
--   In the proof of Lemma 4.3 this is applied to the noise part $\nu$ of $\rho$ at prefix $s$ and the isometry $\tilde U_s$. It gives $\operatorname{tr}\big((\langle s|\otimes\tilde U_s^\dagger)\nu(|s\rangle\otimes\tilde U_s)\big)\le\operatorname{tr}\big((|s\rangle\langle s|\otimes I)\nu\big)$. The compressed block estimated by Algorithm 3 therefore carries at most the noise mass of the prefix, and that mass is the parameter $t$ in Lemma 4.2.
--
--   **Formalization Note** Traces are complex numbers in Lean, so the real parts are compared. `IsIsometry U` means $U^\dagger U=I$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 16): "We observe that $\operatorname{tr}\big((\langle s|\otimes\tilde U_s^\dagger)\nu(|s\rangle\otimes\tilde U_s)\big)\le\operatorname{tr}(|s\rangle\langle s|\otimes I\,\nu)$"

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem trace_compress_le :
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (A : Matrix ι ι ℂ) (U : Matrix ι κ ℂ),
      A.PosSemidef → IsIsometry U →
      (Matrix.trace (U.conjTranspose * A * U)).re ≤ (Matrix.trace A).re := by sorry

end QuantumOnePCA369.PauliPCA
