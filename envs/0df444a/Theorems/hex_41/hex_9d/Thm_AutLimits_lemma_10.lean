-- Prove2me | Theorems.hex_41.hex_9d.Thm_AutLimits_lemma_10
-- name    : AutLimits.lemma_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:15:16.98479+00:00
-- url     : https://prove2.me/theorems/419d5d8c-23a8-52ab-a52d-62edacc8229a
-- title:
--   Lemma 10 (p. 68) — Orthogonal subgroups larger than Siegel parabolic contain orthogonal cores
-- statement:
--   **Lemma 10** (arXiv:2609.19250v1, p. 68). For every k ≥ 3, ε ∈ {+,−} and every G ≤ O^ε(2k,F2) acting irreducibly on F2^{2k}: if |G| > |P(2k,F2)| then Ω^ε(2k,F2) ≤ G.
--
--   Conventions: binary symplectic model of Clifford-level logical groups ($\mathrm{PCl}_k\cong\mathrm{Sp}(2k,\mathbb F_2)$, $(x\,|\,z)$ order, $P(2k,\mathbb F_2)=P_z$, $U(2k,\mathbb F_2)=U_z$, $\mathrm{GL}(k,\mathbb F_2)=\{\mathrm{diag}(A,A^{-\top})\}$); every code has $n\ge k\ge1$.
--
--   Differences from the source:
--   - encoding: ε ∈ {+, −} → one clause per sign; reason: same
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Lemma 10, p. 68

import Mathlib
import Definitions.hex_56.hex_3f.Def_AutLimits_Symplectic

set_option autoImplicit false

open Matrix Pointwise

namespace AutLimits

/-- **Lemma 10** (orthogonal subgroups larger than the Siegel parabolic contain orthogonal cores;
arXiv:2609.19250v1, p. 68). Let `k ≥ 3`, `ε ∈ {+, -}` and `G ≤ O_ε(2k, F₂)` act irreducibly on
`V = F₂^{2k}`. If `|G| > |P(2k, F₂)|`, then `G ≥ Ω_ε(2k, F₂)`. -/
theorem lemma_10 (k : ℕ) (hk : 3 ≤ k) :
    (∀ G : Subgroup (Sp (Fin k)), G ≤ Oplus k → ¬ IsReducible G →
      Nat.card (P (Fin k)) < Nat.card G → OmegaPlus k ≤ G) ∧
    (∀ G : Subgroup (Sp (Fin k)), G ≤ Ominus k → ¬ IsReducible G →
      Nat.card (P (Fin k)) < Nat.card G → OmegaMinus k ≤ G) := by sorry

end AutLimits
