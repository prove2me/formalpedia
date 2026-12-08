-- Prove2me | Theorems.hex_17.hex_c8.Thm_ModiDiscord_classical_corr_pos
-- name    : ModiDiscord.classical_corr_pos
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:43:04.684887+00:00
-- url     : https://prove2.me/theorems/17c8ab05-0f8e-562c-86eb-d69c65808549
-- title:
--   Sec. III.F.2 — $J(B|A)>0$ for every correlated state
-- statement:
--   For every finite-dimensional state with $\rho_{AB}\ne\rho_A\otimes\rho_B$, $J(B|A)>0$.
--
--   Differences from the source: none.
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. III.F.2, p. 24

import Definitions.hex_95.hex_f3.Def_ModiDiscord_Discord

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **No quantum correlations without classical ones** (Modi et al., arXiv:1112.6238v3,
Sec. III.F.2, p. 24). For every finite-dimensional state with `ρ_AB ≠ ρ_A ⊗ ρ_B`, `J(B|A) > 0`. -/
theorem classical_corr_pos {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hcorr : ρ ≠ QAlgorithms.traceRight ρ ⊗ₖ QAlgorithms.traceLeft ρ) :
    0 < classicalCorr ρ := by sorry

end ModiDiscord
