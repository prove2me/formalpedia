-- Prove2me | Theorems.hex_38.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_exists_chowForm_components_b3c6ae582c55
-- name    : P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_exists_chowForm_components_b3c6ae582c55
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:53:46.372754+00:00
-- url     : https://prove2.me/theorems/38d2c7f4-40cb-5952-bde6-55fe8e5d9a8a
-- title:
--   P2 M Ground Theory Heights  Heights Cone Integral Components exists chow Form components b3c6ae582c55: P2 M Ground Theory Heights  Heights Cone Integral Components exists chow Form components b3c6ae58
-- statement:
--   The P2 M Ground Theory Heights  Heights Cone Integral Components exists chow Form components b3c6ae582c55 construction uses the P2 M Ground Theory Heights  Heights Cone Integral Components exists chow Form components b3c6ae582c55 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeIntegralComponents.lean#L82-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeIntegralComponents.lean#L82-L90

import Mathlib
import Definitions.hex_9c.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeComponents
import Definitions.hex_2e.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeMeetNull
import Definitions.hex_38.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConePtsIntegral
import Definitions.hex_0e.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PComplexFibreCycle
import Definitions.hex_0b.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeLogBound
import Definitions.hex_a7.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreDim
import Definitions.hex_47.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Statements
import Definitions.hex_95.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeIntegralComponents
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar)
open GroundTheory.Heights₂.Heights.ConeIntegralComponents
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_exists_chowForm_components_b3c6ae582c55 (hEx : ChowFormExists.Statement) (hBC : ChowFormBaseChange.Statement)
    {e : ℕ} {P : Ideal (MRing (PBlk n))} (hP : IsArithVar P (e + 1)) :
    ∃ g : Ideal (MvPolynomial (Fin n) ℂ) → MvPolynomial (Fin (e + 1) × Fin n) ℂ,
      ∀ W ∈ (fundCycle (complexFibreIdeal P)).support, IsProjPrime W ∧ IsChowForm W (e + 1) (g W) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ConeIntegralComponents».«exists_chowForm_components» := P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_exists_chowForm_components_b3c6ae582c55
