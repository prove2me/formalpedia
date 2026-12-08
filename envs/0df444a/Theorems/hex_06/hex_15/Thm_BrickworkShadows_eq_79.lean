-- Prove2me | Theorems.hex_06.hex_15.Thm_BrickworkShadows_eq_79
-- name    : BrickworkShadows.eq_79
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:46:41.216253+00:00
-- url     : https://prove2.me/theorems/061553ad-3573-5318-964d-6dcd0e244945
-- title:
--   Eqs. (78)-(79) — $\Gamma\Delta^2\le2.2$, $\Delta^2\le4.4$ and $\sigma^2_{BW}\le2.2^{|\mathrm{part}_{BW}(v)|}4.4^{|\tilde v|}$ (corrected: open boundary, $v$ trivial on qubits $1$, $n$)
-- statement:
--   With $\Gamma=\frac1c\frac1{1-(d'/c)|b/a|^4}$ and $\Delta=1/a$: (a) $1/\Sigma_{ob}(m)\le\Gamma\Delta^m$ for every even $m\ge4$; (b) $\Gamma\Delta^2\le2.2$ and $\Delta^2\le4.4$; (c) for every multiset $p$ of positive integers, $\prod_{l\in p}\Sigma_{ob}(2l+2)^{-1}\le(\Gamma\Delta^2)^{|p|}\Delta^{2\Sigma p}\le2.2^{|p|}4.4^{\Sigma p}$ (Eq. (78)); (d) in the product case of Theorem 1 (for open boundary conditions, $v$ trivial on qubits $1$ and $n$), $\Sigma(\mathrm{part}_{BW}(v))=|\tilde v|$ and $\sigma^2_{BW}=1/(v|S|v)\le2.2^{|\mathrm{part}_{BW}(v)|}4.4^{\Sigma(\mathrm{part}_{BW}(v))}$ (Eq. (79)).
--
--   Differences from the source:
--   - correction: open boundary conditions: the formula for every v ∈ F₂^{2n} → open boundary conditions: only v with wt(v)₁ = wt(v)_n = 0 (hypothesis β = periodic ∨ (wt v (firstQ M) = false ∧ wt v (lastQ M) = false)); reason: the printed open-boundary value is false when W(v) acts on qubit 1 or n, which the first layer scrambles but ṽ ignores: n = 4, W(v) = 1⊗1⊗1⊗X has ṽ = (0,0), printed value 1 (empty product), true value 1/5 (Monte Carlo 0.2013 with Haar bricks); excluded cases: open boundary with v supported on qubit 1 or n; the periodic case is unchanged (DISPROOF.md)
--   - generalization: the product step (78) for p = part_BW(v) → (c) for every multiset p of positive integers; reason: every part of part_BW(v) is a positive integer, so (c) specializes to (78); (d) states (79) for part_BW(v) itself
--   - encoding: σ²_BW = 1/(v|S|v) and σ²_LC = 1/(v|S_LC|v) = 3^{|supp_LC(v)|} (Sec. 4 convention: variances up to first-moment terms) → comparisons of reciprocals written multiplicatively for the real frame element s = (v|S|v) with 0 < s proved, e.g. 1/s < X as 1 < X·s; reason: avoids the x/0 = 0 default; equivalent for s > 0, which is a conclusion
--   - reading: frame operator with effects E_{i,U} = U†|i⟩⟨i|U (Eq. (5)) → effects E_{i,U} = U|i⟩⟨i|U† with U = L_shift·L_align (the paper's D U₂ D† U₁), as in Eq. (17); reason: the paper evaluates (u|S|v) with Eq. (17), which uses U|i⟩⟨i|U†; with the literal Eq. (5) the periodic formula fails (n = 4, W(v) = 1⊗1⊗X⊗X gives 0.104, not Σ_pb(4) = 0.0528)
--   - encoding: n even, qubits 1,…,n (1-based), brick i of the second layer on (2i, 2i+1), n+1 ≡ 1 → n = 2M with [NeZero M], qubits Fin (2M) (0-based), brick j on (2j+1, (2j+2) mod 2M); part_BW(v) a Multiset ℕ; reason: Lean conventions; the same circuits and labels (the paper calls the order of part_BW(v) non-unique)
--   - encoding: independent Haar random two-qubit unitaries, E_U the expectation over the circuit → independent bricks with the published Haar probability measure haarU on U(4) (product measure brickMeasure), E_U a Bochner integral; frame elements are complex numbers, equated to real values; reason: Lean convention; the integrands are polynomial in the gate entries, hence integrable, and the values are real
-- source:
--   arXiv:2211.09835v2, App. D, Eqs. (78)-(79), p. 24

import Mathlib
import Definitions.hex_47.hex_de.Def_BrickworkShadows_ClosedForms
import Definitions.hex_99.hex_18.Def_BrickworkShadows_FrameOperator
import Definitions.hex_b4.hex_19.Def_BrickworkShadows_SupportedBricks

namespace BrickworkShadows

/-- arXiv:2211.09835v2, App. D, Eqs. (78)-(79), p. 24. With `Γ = (1/c)/(1 − (d'/c)|b/a|⁴)` and
`Δ = 1/a`: (a) `1/Σ_ob(m) ≤ Γ Δ^m` for every even `m ≥ 4`; (b) `ΓΔ² ≤ 2.2` and `Δ² ≤ 4.4`;
(c) for every multiset `p` of positive part sizes,
`∏_{l∈p} Σ_ob(2l+2)^{−1} ≤ (ΓΔ²)^{|p|} Δ^{2Σp} ≤ 2.2^{|p|} 4.4^{Σp}` (Eq. (78)); (d) in the product
case of Theorem 1 (open boundary: `v` trivial on qubits 1 and `n`), `Σ(part_BW(v)) = |ṽ|` and
`σ²_BW = 1/(v|S|v) ≤ 2.2^{|part_BW(v)|} 4.4^{Σ(part_BW(v))}` (Eq. (79)). Comparisons with
reciprocals are written multiplicatively. -/
theorem eq_79 :
    (∀ M : ℕ, 2 ≤ M → 1 ≤ sigmaOB (2 * M) * (constGamma * constDelta ^ (2 * M))) ∧
    constGamma * constDelta ^ 2 ≤ 2.2 ∧ constDelta ^ 2 ≤ 4.4 ∧
    (∀ p : Multiset ℕ, 0 ∉ p →
      1 ≤ (p.map fun l => sigmaOB (2 * l + 2)).prod *
        ((constGamma * constDelta ^ 2) ^ Multiset.card p * constDelta ^ (2 * p.sum)) ∧
      (constGamma * constDelta ^ 2) ^ Multiset.card p * constDelta ^ (2 * p.sum) ≤
        2.2 ^ Multiset.card p * 4.4 ^ p.sum) ∧
    (∀ (M : ℕ) [NeZero M] (β : Boundary) (v : PauliLabel (2 * M)),
      ¬ (β = .periodic ∧ partBW β M v = {M}) →
      (β = .periodic ∨ (wt v (firstQ M) = false ∧ wt v (lastQ M) = false)) →
      (partBW β M v).sum = numSupported β M v ∧
      ∃ s : ℝ, bwFrameElem haarU4 β M v v = s ∧ 0 < s ∧
        1 ≤ s * (2.2 ^ Multiset.card (partBW β M v) * 4.4 ^ numSupported β M v)) := by sorry

end BrickworkShadows
