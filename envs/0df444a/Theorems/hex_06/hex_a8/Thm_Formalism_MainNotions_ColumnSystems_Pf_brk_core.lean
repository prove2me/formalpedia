-- Prove2me | Theorems.hex_06.hex_a8.Thm_Formalism_MainNotions_ColumnSystems_Pf_brk_core
-- name    : Formalism.MainNotions.ColumnSystems.Pf.brk_core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:33:56.336132+00:00
-- url     : https://prove2.me/theorems/06a81083-d6a0-5140-ab2b-bd1b10fb2440
-- title:
--   Pf: brk core
-- statement:
--   The Pf construction uses the brk core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/Bracket.lean#L28-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/Bracket.lean#L28-L218

import Definitions.hex_dc.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NkExponent
import Definitions.hex_a9.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreesLargeBeyond
import Definitions.hex_7d.hex_e6.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Bracket
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
set_option maxHeartbeats 400000

theorem Formalism.MainNotions.ColumnSystems.Pf.brk_core (s m : ℕ) (La p A lam0 : ℝ) (Ai Ci ρ u nn : Fin s → ℝ) (cc : ℕ → ℝ)
    (hroom : 2 * s + 1 ≤ m) (hk10 : 10 ≤ (m : ℝ) + 1) (hLa1 : 1 ≤ La) (hLak : 4 * La ≤ (m : ℝ) + 1)
    (hpk : ((m : ℝ) + 1) ^ 2 ≤ p) (hkA : ((m : ℝ) + 1) ^ 3 ≤ A) (hkAi : ∀ i, ((m : ℝ) + 1) ^ 3 ≤ Ai i)
    (hkCi : ∀ i, ((m : ℝ) + 1) ^ 3 ≤ Ci i) (hC0 : cc 0 = A) (hCnn : ∀ l, 0 ≤ cc l)
    (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ cc i ∧ ρ i ≤ Ai i * (1 + 4 / p ^ 2) ∧ -(4 * Ai i / p ^ 2) ≤ u i)
    (hrec : ∀ i : Fin s, cc (i + 1) = cc i + Ai i - u i - ρ i)
    (hl0 : 0 ≤ lam0) (hls : lam0 ≤ cc s) (hn : ∀ i, 0 ≤ nn i ∧ nn i ≤ Ci i * (1 + 4 / p ^ 2))
    (hk : ∃ i0, ¬ (u i0 + 4 * (Ai i0 + m) / p ^ 2 ≤ La * max (cc i0) (Ai i0) / ((m : ℝ) + 1) ∧
      Ci i0 * (1 - La / ((m : ℝ) + 1)) ≤ nn i0)) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ^ (m - 1) ≤ Real.exp (2 - La / 5) ∧
      (lam0 + m) * (∏ i, (ρ i + m)) * (∏ i, (nn i + m)) ≤ θ * (A * (∏ i, Ai i) * ∏ i, Ci i) := by sorry
