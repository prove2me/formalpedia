-- Prove2me | Theorems.hex_29.hex_49.Thm_GlobalTheory_CompanionTheory_RgExhFar_two_bound
-- name    : GlobalTheory.CompanionTheory.RgExhFar.two_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:54:31.27295+00:00
-- url     : https://prove2.me/theorems/2949e1cc-3ba5-5051-884f-48359e84847c
-- title:
--   Rg Exh Far: two bound
-- statement:
--   The Rg Exh Far construction uses the two bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/TotalBound.lean#L81-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/TotalBound.lean#L81-L89

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_ed.hex_75.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TotalBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhFar
open CompanionTheory.RgExh.U

theorem GlobalTheory.CompanionTheory.RgExhFar.two_bound {n : ℕ} (d : Fin n → ℝ) (a b : Fin n) (hab : a ≠ b) (D : ℝ) (hD : 0 ≤ D)
    (h : D ≤ |d a - d b|) : D ^ 2 / 2 ≤ ∑ c, d c ^ 2 := by sorry
