-- Prove2me | Theorems.hex_3a.hex_1d.Thm_GlobalTheory_EisDist_dist_geom0
-- name    : GlobalTheory.EisDist.dist_geom0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:12.450642+00:00
-- url     : https://prove2.me/theorems/3a1dfa45-dac9-405c-9802-6e8d5208c617
-- title:
--   Eis Dist: dist geom0
-- statement:
--   The Eis Dist construction uses the dist geom0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisFDistribution.lean#L146-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisFDistribution.lean#L146-L152

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisFDistribution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisDist
open scoped Classical

theorem GlobalTheory.EisDist.dist_geom0 (p : ℕ) {K : Type} [Field K] (ω : K) (hω : ω ^ p = 1) :
    ∑ i ∈ range p, ω ^ i = if ω = 1 then (p : K) else 0 := by sorry
