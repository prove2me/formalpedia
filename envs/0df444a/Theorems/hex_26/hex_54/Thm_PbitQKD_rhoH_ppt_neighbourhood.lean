-- Prove2me | Theorems.hex_26.hex_54.Thm_PbitQKD_rhoH_ppt_neighbourhood
-- name    : PbitQKD.rhoH_ppt_neighbourhood
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:16.046666+00:00
-- url     : https://prove2.me/theorems/26543b7d-a59e-5a2e-8925-021ccc84ee43
-- title:
--   Sec. IV (corrected: Eq. (14) Bell states) — for every $\kappa>0$, $\rho_H(p,\kappa)$ is PPT on a neighbourhood of $p=\sqrt2/(1+\sqrt2)$
-- statement:
--   For every $\kappa\in(0,1]$ there is $\varepsilon>0$ such that for every $p\in[0,1]$ with $|p-\sqrt2/(1+\sqrt2)|<\varepsilon$ the partial transpose $\rho_H(p,\kappa)^{T_{BB'}}$ on Bob's $BB'$ is positive semidefinite.
--
--   Differences from the source:
--   - correction: Eq. (14) prints |ψ_{2,3}⟩ = (|01⟩ ± |01⟩)/√2 → bell 2, bell 3 = (|01⟩ ± |10⟩)/√2 (the Bell states); reason: evidence: Eq. (19) requires |00⟩, |11⟩, ψ2, ψ3 orthonormal and the operational branches (σx_B Φ = ψ2) need the Bell states; the printed vectors are 0 and √2|01⟩, not a Bell basis
--   - generalization: choosing a small nonzero κ gives a corresponding neighbourhood of p → for every κ ∈ (0, 1] there is a neighbourhood; reason: covers every small nonzero κ
--   - reading: ρH will remain PPT and thus bound entangled → only the PPT conclusion; reason: 'thus bound entangled' combines PPT with the quoted facts PPT ⇒ undistillable ([20]) and the entanglement of ρH ([37]); it is not this paper's result. 'the 1−κ term need not be PPT anymore' is a hedge, not a claim
-- source:
--   Horodecki, Horodecki, Horodecki, Leung, Oppenheim, arXiv:quant-ph/0608195v4, Sec. IV, PPT neighbourhood of p for κ > 0 (p. 11), p. 11

import Mathlib
import Definitions.hex_df.hex_7a.Def_PbitQKD_RhoH

open Matrix
open scoped ComplexOrder

namespace PbitQKD

/-- **Sec. IV, PPT neighbourhood of `p` for `κ > 0`** (Horodecki, Horodecki, Horodecki, Leung,
Oppenheim, arXiv:quant-ph/0608195v4, p. 11). For every `κ ∈ (0, 1]` there is a neighbourhood of
`p* = √2/(1 + √2)` on which `ρ_H(p, κ)` stays PPT: some `ε > 0` such that for every `p ∈ [0, 1]` with
`|p − p*| < ε` the partial transpose of `ρ_H(p, κ)` on Bob's `BB'` is positive semidefinite. -/
theorem rhoH_ppt_neighbourhood (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℝ, 0 ≤ p → p ≤ 1 → |p - Real.sqrt 2 / (1 + Real.sqrt 2)| < ε →
      (ptBob (rhoH p κ)).PosSemidef := by sorry

end PbitQKD
