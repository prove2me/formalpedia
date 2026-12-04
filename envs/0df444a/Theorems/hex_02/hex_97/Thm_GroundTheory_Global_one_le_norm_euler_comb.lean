-- Prove2me | Theorems.hex_02.hex_97.Thm_GroundTheory_Global_one_le_norm_euler_comb
-- name    : GroundTheory.Global.one_le_norm_euler_comb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:49.887688+00:00
-- url     : https://prove2.me/theorems/029733cd-8fc9-59fb-b052-fc04b17f0654
-- title:
--   Global: one le norm euler comb
-- statement:
--   The Global construction uses the one le norm euler comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/NonvanishingPrimes.lean#L103-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/NonvanishingPrimes.lean#L103-L155

import Mathlib
import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Complex Topology Filter
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup

theorem GroundTheory.Global.one_le_norm_euler_comb {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z w : ℂ}
    (h : (‖z‖ = 1 ∧ w = z ^ 2) ∨ (z = 0 ∧ ‖w‖ ≤ 1)) :
    1 ≤ ‖(1 - (a : ℂ))⁻¹ ^ 3 * (1 - a * z)⁻¹ ^ 4 * (1 - a * w)⁻¹‖ := by sorry
