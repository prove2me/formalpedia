-- Prove2me | Theorems.hex_1e.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_hasDerivAt_of_contDiffAt_two_6f97a5c90702
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_hasDerivAt_of_contDiffAt_two_6f97a5c90702
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:55:43.680192+00:00
-- url     : https://prove2.me/theorems/1efa5bda-6de3-5622-8494-b9c649820075
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb has Deriv At of cont Diff At two 6f97a5c90702: P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb has Deriv At of c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb has Deriv At of cont Diff At two 6f97a5c90702 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb has Deriv At of cont Diff At two 6f97a5c90702 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviHolPerturb.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviHolPerturb.lean#L16-L24

import Mathlib
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_a0.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLeviHolPerturb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.LeviHolPerturb
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_hasDerivAt_of_contDiffAt_two_6f97a5c90702 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (hf : ContDiffAt ℝ 2 f 0) :
    (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (deriv f t) t) ∧ HasDerivAt (deriv f) (deriv (deriv f) 0) 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LeviHolPerturb».«hasDerivAt_of_contDiffAt_two» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_hasDerivAt_of_contDiffAt_two_6f97a5c90702
