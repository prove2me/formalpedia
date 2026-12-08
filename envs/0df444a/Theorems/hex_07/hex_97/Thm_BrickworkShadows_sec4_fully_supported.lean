-- Prove2me | Theorems.hex_07.hex_97.Thm_BrickworkShadows_sec4_fully_supported
-- name    : BrickworkShadows.sec4_fully_supported
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:49:57.271486+00:00
-- url     : https://prove2.me/theorems/07972f42-4f94-5a6c-a5e0-8f21abc00f3d
-- title:
--   Sec. 4 — fully supported bricks: $\sigma^2_{BW}<2.1^{n+1}$, $\sigma^2_{BW}<3^n=\sigma^2_{LC}$ (corrected: $3^n>2.1^{n+1}$ only for $n\ge4$; factor $\approx7.5\cdot10^{-4}$ at $n=20$)
-- statement:
--   For periodic boundary conditions and every brick fully supported: $|\mathrm{supp}_{LC}(v)|=n$, $\sigma^2_{LC}=1/(v|S_{LC}|v)=3^n$, and for every even $n\ge2$, $\sigma^2_{BW}=1/(v|S|v)<2.1^{n+1}$ and $\sigma^2_{BW}<3^n=\sigma^2_{LC}$; moreover $3^n>2.1^{n+1}$ for every even $n\ge4$; the number of samples is reduced by at least one order of magnitude ($\sigma^2_{LC}\ge10\,\sigma^2_{BW}$) for $n\ge8$; and at $n=20$ the factor $\sigma^2_{BW}/\sigma^2_{LC}$ lies in $(7\cdot10^{-4},8\cdot10^{-4})$.
--
--   Differences from the source:
--   - correction: "σ²_LC = 3^n > 2.1^{n+1} > σ²_BW for all n ≥ 2" → σ²_BW < 2.1^{n+1} and σ²_BW < 3^n for every even n ≥ 2; 3^n > 2.1^{n+1} for every even n ≥ 4; reason: the middle inequality fails at n = 2 (3² = 9 < 2.1³ = 9.261); the outer comparison still holds there (1/Σ_pb(2) = 5 < 9); excluded case: the middle inequality at n = 2 only
--   - correction: "reduced … by a factor of about 0.5 · 10^{−4} for n = 20" → at n = 20: 7·10^{−4} < σ²_BW/σ²_LC < 8·10^{−4}; reason: by Theorem 1, σ²_BW/σ²_LC = (1/Σ_pb(20))/3^{20} = 7.53·10^{−4}, so the printed figure is off by a factor 15; the corrected claim keeps the comparison at n = 20 (DISPROOF.md)
--   - reading: "the number of samples is reduced by one order of magnitude for n ≥ 8" → 10 ≤ 3^n·(v|S|v), i.e. σ²_LC ≥ 10 σ²_BW, for n = 2M with M ≥ 4; reason: "one order of magnitude" read as a factor of at least 10 (ratio 0.0563 at n = 8, 0.1159 at n = 6)
--   - encoding: σ²_BW = 1/(v|S|v) and σ²_LC = 1/(v|S_LC|v) = 3^{|supp_LC(v)|} (Sec. 4 convention: variances up to first-moment terms) → comparisons of reciprocals written multiplicatively for the real frame element s = (v|S|v) with 0 < s proved, e.g. 1/s < X as 1 < X·s; reason: avoids the x/0 = 0 default; equivalent for s > 0, which is a conclusion
--   - reading: frame operator with effects E_{i,U} = U†|i⟩⟨i|U (Eq. (5)) → effects E_{i,U} = U|i⟩⟨i|U† with U = L_shift·L_align (the paper's D U₂ D† U₁), as in Eq. (17); reason: the paper evaluates (u|S|v) with Eq. (17), which uses U|i⟩⟨i|U†; with the literal Eq. (5) the periodic formula fails (n = 4, W(v) = 1⊗1⊗X⊗X gives 0.104, not Σ_pb(4) = 0.0528)
--   - encoding: n even, qubits 1,…,n (1-based), brick i of the second layer on (2i, 2i+1), n+1 ≡ 1 → n = 2M with [NeZero M], qubits Fin (2M) (0-based), brick j on (2j+1, (2j+2) mod 2M); part_BW(v) a Multiset ℕ; reason: Lean conventions; the same circuits and labels (the paper calls the order of part_BW(v) non-unique)
--   - encoding: independent Haar random two-qubit unitaries, E_U the expectation over the circuit → independent bricks with the published Haar probability measure haarU on U(4) (product measure brickMeasure), E_U a Bochner integral; frame elements are complex numbers, equated to real values; reason: Lean convention; the integrands are polynomial in the gate entries, hence integrable, and the values are real
-- source:
--   arXiv:2211.09835v2, Sec. 4, p. 11

import Mathlib
import Definitions.hex_99.hex_18.Def_BrickworkShadows_FrameOperator
import Definitions.hex_b4.hex_19.Def_BrickworkShadows_SupportedBricks
import Definitions.hex_4d.hex_3e.Def_BrickworkShadows_Clifford

namespace BrickworkShadows

/-- arXiv:2211.09835v2, Sec. 4, p. 11, first bullet (corrected: `3^n > 2.1^{n+1}` for `n ≥ 4`, and the
`n = 20` factor is `≈ 7.5 · 10^{−4}`, not `0.5 · 10^{−4}`). For
periodic boundary conditions and every brick fully supported (so `part_BW(v) = (n/2)`):
`|supp_LC(v)| = n`, `σ²_LC = 1/(v|S_LC|v) = 3^n`, `σ²_BW = 1/(v|S|v) < 2.1^{n+1}` and
`σ²_BW < 3^n = σ²_LC` for every even `n = 2M ≥ 2`; `3^n > 2.1^{n+1}` for every even `n ≥ 4` (it fails
at `n = 2`: `9 < 9.261`); and the number of samples is reduced by at least one order of magnitude,
`σ²_LC ≥ 10 σ²_BW`, for `n ≥ 8`; at `n = 20` the factor `σ²_BW/σ²_LC` lies in
`(7 · 10^{−4}, 8 · 10^{−4})` (printed: "about `0.5 · 10^{−4}`"). Comparisons with `1/(v|S|v)` are written multiplicatively. -/
theorem sec4_fully_supported :
    (∀ (M : ℕ) [NeZero M] (v : PauliLabel (2 * M)), (∀ j, fullySupported M v j) →
      (suppLC v).card = 2 * M ∧
      lcFrameElem (2 * M) v v = (((1 / 3 : ℝ) ^ (2 * M) : ℝ) : ℂ) ∧
      ∃ s : ℝ, bwFrameElem haarU4 .periodic M v v = s ∧ 0 < s ∧
        1 < 2.1 ^ (2 * M + 1) * s ∧ 1 < 3 ^ (2 * M) * s ∧ (4 ≤ M → 10 ≤ 3 ^ (2 * M) * s) ∧
        (M = 10 → 7 / 10000 * (3 ^ (2 * M) * s) < 1 ∧ 1 < 8 / 10000 * (3 ^ (2 * M) * s))) ∧
    (∀ M : ℕ, 2 ≤ M → (2.1 : ℝ) ^ (2 * M + 1) < 3 ^ (2 * M)) := by sorry

end BrickworkShadows
