-- Prove2me | Theorems.hex_44.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_form_pair_left_3418bed4612b
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_form_pair_left_3418bed4612b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T04:10:34.773817+00:00
-- url     : https://prove2.me/theorems/44b4ecaa-d3ab-41fb-af83-2e26fdfa5af7
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR exists form pair left 3418bed4612b: P2 M Ground Theory Heights  Heights Numbers DVR exists form pair left 3418bed4612b
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR exists form pair left 3418bed4612b construction uses the P2 M Ground Theory Heights  Heights Numbers DVR exists form pair left 3418bed4612b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PVertCutEff.lean#L25-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PVertCutEff.lean#L25-L42

import Mathlib
import Definitions.hex_24.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_DivisorIdealBotUniformiser
import Definitions.hex_53.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PRepresentative
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_f0.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleFiniteSupport
import Definitions.hex_dc.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDimStrictDrop
import Definitions.hex_fa.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialQuotDim
import Definitions.hex_c3.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialIdealCorresp
import Definitions.hex_3e.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialIdealMultiHomog
import Definitions.hex_4e.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialDimBound
import Definitions.hex_6a.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVertCutEff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u
variable {K : Type*} [DecidableEq K] {ι : K → Type*} {R : Type*} [CommRing R]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_form_pair_left_3418bed4612b {P H : Ideal (MRing ι R)} [hP : P.IsPrime]
    (hPm : IsMultiHomogIdeal P) (hPH : P ≤ H) {f g u v : MRing ι R} {bf bg : K → ℕ}
    (hf : IsMultiHomog f bf) (hg : IsMultiHomog g bg) (hfP : f ∉ P) (hu : u ∉ H)
    (h : u * f - v * g ∈ P) :
    ∃ (u' v' : MRing ι R) (e d : K → ℕ), IsMultiHomog u' e ∧ IsMultiHomog v' d ∧
      d + bg = e + bf ∧ u' ∉ H ∧ u' * f - v' * g ∈ P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«exists_form_pair_left» := P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_form_pair_left_3418bed4612b
