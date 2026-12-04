-- Prove2me | Theorems.hex_46.hex_b5.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_eig_bounds
-- name    : PositivityTheory.Rg.Sw.HSt.HolTPf.eig_bounds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:01:09.528234+00:00
-- url     : https://prove2.me/theorems/46b5b454-3921-51a7-be21-f1154c6c4527
-- title:
--   Hol TPf: eig bounds
-- statement:
--   The Hol TPf construction uses the eig bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/ZOfSurjBdd.lean#L198-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/ZOfSurjBdd.lean#L198-L238

import Definitions.hex_38.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolTBase
import Definitions.hex_fb.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ZOfSurjBdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.LVs.HolB
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.HSt.HolTPf.eig_bounds {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y.PosDef) (c M : ℝ) (hc : 0 ≤ c)
    (hcv : ∀ v : Fin n → ℂ, c * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ (Y *ᵥ v)).re) (hM : ‖toP Y‖ ≤ M)
    (j : Fin n) : c / n ≤ hY.1.eigenvalues j ∧ hY.1.eigenvalues j ≤ (n : ℝ) ^ 2 * M := by sorry
