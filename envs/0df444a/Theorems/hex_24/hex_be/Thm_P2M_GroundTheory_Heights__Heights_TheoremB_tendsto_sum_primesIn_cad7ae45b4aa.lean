-- Prove2me | Theorems.hex_24.hex_be.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_tendsto_sum_primesIn_cad7ae45b4aa
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_tendsto_sum_primesIn_cad7ae45b4aa
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:36:42.666131+00:00
-- url     : https://prove2.me/theorems/24be63d2-28a2-521d-98c9-c037b02a5a14
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B tendsto sum primes In cad7ae45b4aa: P2 M Ground Theory Heights  Heights Theorem B tendsto sum primes In cad7ae45b4aa
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B tendsto sum primes In cad7ae45b4aa construction uses the P2 M Ground Theory Heights  Heights Theorem B tendsto sum primes In cad7ae45b4aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PLimitsExist.lean#L12-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PLimitsExist.lean#L12-L32

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_ce.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PLimitsExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology

theorem P2M_GroundTheory_Heights__Heights_TheoremB_tendsto_sum_primesIn_cad7ae45b4aa {d : IndexData} (S : EndSystem d) (B0 : ℕ) (g : ℕ → ℝ)
    (hg : Summable (fun p : primesAbove S B0 => g p)) :
    Tendsto (fun B : ℕ => ∑ p ∈ primesIn S B0 B, g p) atTop
      (𝓝 (∑' p : primesAbove S B0, g p)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«tendsto_sum_primesIn» := P2M_GroundTheory_Heights__Heights_TheoremB_tendsto_sum_primesIn_cad7ae45b4aa
