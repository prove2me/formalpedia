-- Prove2me | Theorems.hex_3b.hex_54.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_aeval_ratio_of_homog_457edb7b0a45
-- name    : P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_aeval_ratio_of_homog_457edb7b0a45
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:37:14.523655+00:00
-- url     : https://prove2.me/theorems/3b54eb52-0c67-5e40-91a2-227f5aedb6d5
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Point Surjective aeval ratio of homog 457edb7b0a45: P2 M Ground Theory Heights  Heights Vertical Point Surjective aeval ratio of homog 457edb7b0a45
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Point Surjective aeval ratio of homog 457edb7b0a45 construction uses the P2 M Ground Theory Heights  Heights Vertical Point Surjective aeval ratio of homog 457edb7b0a45 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointSurj.lean#L45-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointSurj.lean#L45-L50

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_53.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.VerticalPointSurjective
variable {T : Type} [Fintype T]
variable {K' : Type} [Field K']

theorem P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_aeval_ratio_of_homog_457edb7b0a45 (y : (Σ _ : Unit, T) → K') (t : T) {g : MRing (fun _ : Unit => T)}
    {d : ℕ} (hg : IsMultiHomog g (fun _ => d)) :
    aeval (fun p => y p / y ⟨(), t⟩) g = aeval y g / y ⟨(), t⟩ ^ d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VerticalPointSurjective».«aeval_ratio_of_homog» := P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_aeval_ratio_of_homog_457edb7b0a45
