-- Prove2me | Theorems.hex_07.hex_9a.Thm_GlobalTheory_FlagBundle_QuotDual_restBlock_mul
-- name    : GlobalTheory.FlagBundle.QuotDual.restBlock_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:20:55.220203+00:00
-- url     : https://prove2.me/theorems/079a4dac-98a6-5221-8ce2-aff66a16882b
-- title:
--   Quot Dual: rest Block mul
-- statement:
--   The Quot Dual construction uses the rest Block mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLatticeDualBasisQuotientFrameBlock.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLatticeDualBasisQuotientFrameBlock.lean#L17-L26

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_99.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeDualBasisQuotientFrameBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.FlagBundle
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.QuotDual
variable {ι : Type} {m k : ι → ℕ} {K : Type} [Field K]

theorem GlobalTheory.FlagBundle.QuotDual.restBlock_mul {O : Subring K} (τ : ι) (g : Mat m K) {h : Mat m K} (hh : Par k O h) :
    restBlock k τ (g * h) = restBlock k τ g * restBlock k τ h := by sorry
