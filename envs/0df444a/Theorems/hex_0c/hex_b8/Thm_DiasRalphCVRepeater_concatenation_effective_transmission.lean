-- Prove2me | Theorems.hex_0c.hex_b8.Thm_DiasRalphCVRepeater_concatenation_effective_transmission
-- name    : DiasRalphCVRepeater.concatenation_effective_transmission
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:36.056001+00:00
-- url     : https://prove2.me/theorems/0cb8fd88-fc20-5839-b6f0-450f9f1fddde
-- title:
--   Concatenation keeps the effective transmission $\sqrt\eta$
-- statement:
--   Use the ideal-box model: a box with entanglement strength $\chi$ and gain $g$ turns a channel of transmission $t$ into one of transmission $g^2\chi^2t$, and channels in series multiply transmissions. Let $\eta\in(0,1]$ and $\chi\in(0,1)$, and impose the gain condition (3), $g=1/(\eta^{1/4}\chi)$, at every box. Then for every $k$ the level-$k$ repeater with $M=2^k$ links satisfies
--   $$\mathrm{phys}(k)=\eta^{2^k},\qquad\mathrm{eff}(k)=\sqrt\eta .$$
--   That is, a channel of transmission $\eta^{2^k}$ is error corrected, with $k$ levels of concatenation, to effective transmission $\sqrt\eta$.
--
--   Differences from the source:
--   - reading: 'Each individual error correction box … takes the initial transmission of the channel η to an effective transmission √η'; nesting as in Fig. 2 → ideal-box model: box(t) = g²χ²t, series(t₁, t₂) = t₁t₂, eff(0) = box(η), eff(k+1) = box(series(eff k, eff k)); reason: (2) maps |α⟩ to |g√tχα⟩ on a channel of transmission t, i.e. transmission g²χ²t; the nested boxes take the position of the loss channel (p. 2)
--   - encoding: entanglement strength χ ∈ [0,1) → χ ∈ (0,1); reason: the gain condition g = 1/(η^{1/4}χ) is undefined at χ = 0; the condition only excludes that undefined case
-- source:
--   Dias, Ralph, Quantum Repeaters Using Continuous Variable Teleportation, arXiv:1611.02794v1, Concatenation keeps the effective transmission sqrt(eta) (pp. 2-3, unlabelled), pp. 2-3

import Mathlib
import Definitions.hex_85.hex_46.Def_DiasRalphCVRepeater_RepeaterModel

namespace DiasRalphCVRepeater

/-- arXiv:1611.02794v1, pp. 2-3 (Fig. 2): in the ideal-box model, for a segment transmission
`η ∈ (0,1]`, entanglement strength `χ ∈ (0,1)` and the gain condition (3) `g = 1/(η^{1/4}χ)` at
every box, the level-`k` repeater (`M = 2^k` links) has physical transmission `η^{2^k}` and
effective transmission `√η`, for every `k`. -/
theorem concatenation_effective_transmission (η χ g : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hχ0 : 0 < χ) (hχ1 : χ < 1) (hg : g = 1 / (η ^ ((1 : ℝ) / 4) * χ)) (k : ℕ) :
    physTrans η k = η ^ (2 ^ k) ∧ effTrans g χ η k = Real.sqrt η := by sorry

end DiasRalphCVRepeater
