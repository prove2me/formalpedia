-- Prove2me | Theorems.hex_03.hex_a9.Thm_QCloneFan_theorem_2
-- name    : QCloneFan.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:20:21.448977+00:00
-- url     : https://prove2.me/theorems/03a9e537-f9f3-54d3-af1d-e62683f93df6
-- title:
--   Theorem 2 — the correlation of ρ_ab can be locally broadcast iff ρ_ab is classical-classical
-- statement:
--   The correlation in a bipartite state `ρ_ab` (finite-dimensional `a`, `b`) can be locally broadcast — quantum operations `E_a : S(H_a) → S(H_{a1} ⊗ H_{a2})`, `E_b : S(H_b) → S(H_{b1} ⊗ H_{b2})` give `I(ρ_{a1 b1}) = I(ρ_{a2 b2}) = I(ρ_ab)` — if and only if `ρ_ab` is classical (classical-classical), `ρ_ab = Σ_{ij} p_{ij} |i⟩⟨i| ⊗ |j⟩⟨j|` with orthonormal `{|i⟩}`, `{|j⟩}`.
--
--   Differences from the source:
--   - reading: unspecified output spaces H_{a1}, H_{a2}, H_{b1}, H_{b2} → arbitrary finite systems ℂ^{n₁}, ℂ^{n₂}, ℂ^{m₁}, ℂ^{m₂}; reason: the definition on p. 11 leaves them free; finite dimension is the standing assumption of p. 6
--   - encoding: quantum operation (finite dimension, ancilla allowed, traced out at the end) → QAlgorithms.IsChannel (a finite normalized Kraus family); reason: Stinespring/Kraus: in finite dimension the CPTP maps are exactly the Kraus families, and an ancilla traced out yields such a map
--   - encoding: E_a ⊗ E_b on ρ_ab → QFairEx.kronMap E_a E_b; reason: equals E_a ⊗ E_b on every operator
--   - encoding: S(ρ) = −Tr ρ ln ρ → Σ −λ ln λ over the eigenvalues of the Hermitian matrix (value 0 on non-Hermitian input, never used); reason: same value on every state; the natural log of p. 10
--   - encoding: classical (classical-classical) state (p. 10) → NoLocalBroadcast.Broadcast.IsClassicalClassical: orthonormal families on both sides and a joint distribution; reason: the same definition (rule-9 check in MODERATION_NOTES.md)
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Theorem 2, p. 11

import Mathlib
import Definitions.hex_9e.hex_cc.Def_QCloneFan_Broadcast

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Theorem 2** (arXiv:1301.2956v4, Sec. II.C, p. 11; Piani et al.). The correlation in a
bipartite state `ρ_ab` (finite-dimensional `a`, `b`) can be locally broadcast — quantum operations
`E_a : S(H_a) → S(H_{a1} ⊗ H_{a2})`, `E_b : S(H_b) → S(H_{b1} ⊗ H_{b2})` give
`I(ρ_{a1 b1}) = I(ρ_{a2 b2}) = I(ρ_ab)` — if and only if `ρ_ab` is classical (classical-classical),
`ρ_ab = Σ_{ij} p_{ij} |i⟩⟨i| ⊗ |j⟩⟨j|` with orthonormal `{|i⟩}`, `{|j⟩}`. -/
theorem theorem_2 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    IsLocalCorrBroadcast ρ ↔ NoLocalBroadcast.Broadcast.IsClassicalClassical ρ := by sorry

end QCloneFan
