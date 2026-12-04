-- Prove2me | Theorems.hex_21.hex_e0.Thm_GlobalTheory_WH_PullCoc_comp_pow
-- name    : GlobalTheory.WH.PullCoc.comp_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:49:03.543484+00:00
-- url     : https://prove2.me/theorems/21e0d9ad-7c21-558d-90a7-b6d2b410bc06
-- title:
--   Pull Coc: comp pow
-- statement:
--   The Pull Coc construction uses the comp pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L38-L44

import Mathlib
import Definitions.hex_1d.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCanFam
import Definitions.hex_5d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.WH GlobalTheory.PD GlobalTheory.W1 GlobalTheory.CechDR KaehlerDifferential
open scoped TensorProduct
open GlobalTheory GlobalTheory.WH GlobalTheory.WH.PullCoc
variable {k : Type} [Field k] {ι : Type} [LinearOrder ι] {E E' : Type} [AddCommGroup E] [Module k E]
  [AddCommGroup E'] [Module k E']

theorem GlobalTheory.WH.PullCoc.comp_pow (φ : E →ₗ[k] E') (u : Module.End k E) (u' : Module.End k E') (h : φ ∘ₗ u = u' ∘ₗ φ) (n : ℕ) :
    φ ∘ₗ (u ^ n) = (u' ^ n) ∘ₗ φ := by sorry
