-- Prove2me | Theorems.hex_19.hex_c2.Thm_QCloneFan_eq_68
-- name    : QCloneFan.eq_68
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:09:13.761477+00:00
-- url     : https://prove2.me/theorems/19c2d780-1d4b-5377-9d38-43309d4ab577
-- title:
--   Eqs. (66)-(68) — the Fan et al. cloner (64)-(65) and Werner's cloner (57) have the same output
-- statement:
--   For `d ≥ 2`, `1 ≤ N ≤ M` (`M = N + k`) and every unit `ψ ∈ ℂ^d`, the Fan et al. cloner (64)-(65) applied to `|ψ⟩^{⊗N}` (expanded as in (63)), with the ancilla traced out, outputs exactly Werner's state (57): `ρ′_out = ρ_out`.
--
--   Differences from the source:
--   - reading: "These two expressions are apparently equivalent" → equality of the two output states; reason: the text quotes Wang et al. as proving the outputs are the same
--   - encoding: orthonormal |R_j⟩ → the standard basis of ℂ^J, J the occupation vectors j with |j| = M − N; reason: any orthonormal family gives the same reduced state
--   - encoding: N ≤ M → M = N + k; reason: no natural-number subtraction
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. III.B, Eqs. (66)-(68), p. 21

import Mathlib
import Definitions.hex_53.hex_61.Def_QCloneFan_Machines

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. III.B, Eqs. (66)-(68)** (arXiv:1301.2956v4, p. 21; Wang et al.). For `d ≥ 2`,
`1 ≤ N ≤ M` (`M = N + k`) and every unit `ψ ∈ ℂ^d`, the Fan et al. cloner (64)-(65) applied to
`|ψ⟩^{⊗N}` (expanded as in (63)), with the ancilla traced out, outputs exactly Werner's state (57):
`ρ′_out = ρ_out`. -/
theorem eq_68 (d N k : ℕ) (hd : 2 ≤ d) (hN : 1 ≤ N) (ψ : Fin d → ℂ) (hψ : IsUnitVec ψ) :
    QAlgorithms.traceRight (ketbra (fanOut d N k ψ) (fanOut d N k ψ)) = wernerOut d N k ψ := by sorry

end QCloneFan
