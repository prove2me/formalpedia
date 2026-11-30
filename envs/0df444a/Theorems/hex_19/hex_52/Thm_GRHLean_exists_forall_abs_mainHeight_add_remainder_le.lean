-- Prove2me | Theorems.hex_19.hex_52.Thm_GRHLean_exists_forall_abs_mainHeight_add_remainder_le
-- name    : GRHLean.exists_forall_abs_mainHeight_add_remainder_le
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T07:51:23.058672+00:00
-- url     : https://prove2.me/theorems/19527a46-38bf-4cbf-8c26-a24c01cb06d9
-- title:
--   A crude bound on the main height and prime-sum remainder
-- statement:
--   Fix admissible parameters $P$ for the compact Alpöge–Claude argument. There is a threshold $c_0(P)$ such that, for every real $\kappa\ge c_0(P)$ and every admissible data record $D$ at that scale, the absolute main height plus $m$ times the absolute prime-sum remainder is at most $b^2x^{99}$. This controls the contribution from missing rows in the proof of the starred inequality.
-- source:
--   https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L74-L82

import Definitions.hex_de.hex_ad.Def_GRHLeanT007

noncomputable section
open scoped Classical

theorem GRHLean.exists_forall_abs_mainHeight_add_remainder_le (P : GRHLean.Parameters) :
    ∃ c₀ : ℝ, ∀ κ, c₀ ≤ κ → ∀ D : GRHLean.Data P κ,
      let Ω := (GRHLean.chowlaSelbergConst P.d).exp *
        (2 * Real.pi / NumberField.rootDiscr (P.E D.s))
      let k := D.r + 1 - D.m
      let w (j : ℕ) (σ : D.Φ) :=
        (if σ ∈ D.thick then D.b₁ else D.b₂) + j * (2 * D.r ^ 8) + D.r ^ 8
      let jet (j : ℕ) := Real.log j.factorial -
        j * Real.log (Ω / ((D.g 0 * D.g 1 : ℕ) : ℝ))
      let cost := ∑ σ : D.Φ, (jet (w 0 σ) - D.primeSum (D.nominalWeight σ) σ)
      let mainHeight := D.m * k * cost
      |mainHeight| + D.m * |D.remainder| ≤ D.b ^ 2 * D.x ^ 99 := by
  sorry

end
