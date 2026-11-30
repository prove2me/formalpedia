-- Prove2me | Theorems.hex_37.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_ringKrullDim_mvPolynomial_rat_9722056f63a0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_ringKrullDim_mvPolynomial_rat_9722056f63a0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:23:53.492132+00:00
-- url     : https://prove2.me/theorems/37cc4e4b-576a-50a5-a8de-fe02c2bcd95b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Rat Noether Frame ring Krull Dim mv Polynomial rat 9722056f63a0: P2 M Ground Theory Heights  Heights Hilbert Samuel Rat Noether Frame ring Krull Dim
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Rat Noether Frame ring Krull Dim mv Polynomial rat 9722056f63a0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Rat Noether Frame ring Krull Dim mv Polynomial rat 9722056f63a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRatNoetherFrame.lean#L147-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRatNoetherFrame.lean#L147-L150

import Mathlib
import Definitions.hex_8e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRatNoetherFrame
import Definitions.hex_e8.hex_8e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodA
import Definitions.hex_8e.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodB
import Definitions.hex_0b.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodE
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_d6.hex_f6.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRat
import Definitions.hex_2e.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatNoetherFrame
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.RatNoetherFrame
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_ringKrullDim_mvPolynomial_rat_9722056f63a0 (r : ℕ) :
    ringKrullDim (MvPolynomial (Fin r) ℚ) = (r : WithBot ℕ∞) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RatNoetherFrame».«ringKrullDim_mvPolynomial_rat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_ringKrullDim_mvPolynomial_rat_9722056f63a0
