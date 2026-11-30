-- Prove2me | Theorems.hex_17.hex_7e.Thm_GroundTheory_Global_integrable_norm_mul_rpow
-- name    : GroundTheory.Global.integrable_norm_mul_rpow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:44:48.341385+00:00
-- url     : https://prove2.me/theorems/177e78fe-61a5-5980-b4ea-18427decb90f
-- title:
--   Global: integrable norm mul rpow
-- statement:
--   The Global construction uses the integrable norm mul rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZeta.lean#L110-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZeta.lean#L110-L140

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_f7.hex_af.Def_GroundTheory_GlobalFields_TateThesis_GlobalZeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory NumberField.mixedEmbedding Metric
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap nonZeroDivisors Classical
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup

theorem GroundTheory.Global.integrable_norm_mul_rpow {F : 𝔸[K] → ℂ} (hF : F ∈ schwartzBruhat K) {σ : ℝ}
    (hσ : 1 < σ) :
    Integrable (fun x : IdeleGroup K ↦ ‖F x‖ * (ideleModule K x : ℝ) ^ σ) (ideleMeasure K) := by sorry
