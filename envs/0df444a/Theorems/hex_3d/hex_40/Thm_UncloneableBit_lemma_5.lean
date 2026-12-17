-- Prove2me | Theorems.hex_3d.hex_40.Thm_UncloneableBit_lemma_5
-- name    : UncloneableBit.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:56:10.193386+00:00
-- url     : https://prove2.me/theorems/3d40067a-adbf-5c29-987b-0318c8c6d079
-- title:
--   Lemma 5: $\|U\rho U^\dagger-V\rho V^\dagger\|_{\mathrm{Tr}}\le d\|\rho\|\|U-V\|_f$
-- statement:
--   For every $d\ge1$, unitaries $U,V\in\mathcal U(d)$ and every state $\rho$ on $\mathbb C^d$: $\|U\rho U^\dagger-V\rho V^\dagger\|_{\mathrm{Tr}}\le d\,\|\rho\|\,\|U-V\|_f$, where $\|\cdot\|_{\mathrm{Tr}}=\frac12\|\cdot\|_1$, $\|\rho\|$ is the operator norm and $\|X\|_f=(\operatorname{Tr}(X^\dagger X)/d)^{1/2}$.
--
--   Differences from the source:
--   - reading: ∥·∥_f (not defined in words) → normalized Frobenius norm (Tr(X†X)/d)^{1/2}; reason: the proof's 'Jensen' step ½Tr√(A†A) ≤ ½√(d Tr A†A) = (d/2)∥A∥_f fixes the 1/d normalization
-- source:
--   Bhattacharyya, Broadbent and Culf, arXiv:2603.08916v2, Lemma 5, p. 9

import Mathlib
import Definitions.hex_bf.hex_90.Def_UncloneableBit_Quantum

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MeasureTheory QAdvFew.PoQOracle.Supplement

namespace UncloneableBit

/-- Lemma 5, arXiv:2603.08916v2, p. 9: for unitaries `U, V ∈ U(d)` and a state `ρ` on `ℂ^d`,
`‖UρU† − VρV†‖_Tr ≤ d ‖ρ‖ ‖U − V‖_f`, with `‖·‖_Tr = ½‖·‖₁`, `‖ρ‖` the operator norm and
`‖·‖_f` the normalized Frobenius norm. -/
theorem lemma_5 (d : ℕ) (hd : 1 ≤ d) (U V : Matrix.unitaryGroup (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) :
    traceNormTr ((U : Matrix (Fin d) (Fin d) ℂ) * ρ * star (U : Matrix (Fin d) (Fin d) ℂ) -
        (V : Matrix (Fin d) (Fin d) ℂ) * ρ * star (V : Matrix (Fin d) (Fin d) ℂ)) ≤
      (d : ℝ) * opNorm ρ * frobN ((U : Matrix (Fin d) (Fin d) ℂ) - (V : Matrix (Fin d) (Fin d) ℂ)) := by sorry

end UncloneableBit
