-- Prove2me | Theorems.hex_34.hex_b6.Thm_MadhokDiscord_discord_nonneg
-- name    : MadhokDiscord.discord_nonneg
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:59.593076+00:00
-- url     : https://prove2.me/theorems/34b673cb-724a-5bb7-9c8d-664b1efdecaf
-- title:
--   Nonnegativity of discord — $\mathcal D(\rho_{AB})\ge0$
-- statement:
--   For every bipartite density matrix $\rho_{AB}$, $\mathcal D(\rho_{AB})\ge0$, where $\mathcal D$ is the discord over all POVMs on $B$.
--
--   Differences from the source:
--   - reading: discord 'will always be greater than zero' → 0 ≤ discord ρ; reason: the next paragraph gives states of zero discord, so 'greater than zero' means nonnegative
-- source:
--   Madhok, Datta, Interpreting quantum discord through quantum state merging, arXiv:1008.4135v2, Nonnegativity of discord, p. 3

import Definitions.hex_b5.hex_b9.Def_MadhokDiscord_Basic

namespace MadhokDiscord

/-- **Nonnegativity of discord** (Madhok, Datta, arXiv:1008.4135v2, p. 3): `D(ρ_AB) ≥ 0` for every
bipartite density matrix (the paper's "greater than zero", read as `≥ 0`). -/
theorem discord_nonneg {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    0 ≤ discord ρ := by sorry

end MadhokDiscord
