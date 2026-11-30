-- Prove2me | Theorems.hex_43.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_coneMap_map_int_cd36a13fdae0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_coneMap_map_int_cd36a13fdae0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:16:31.321062+00:00
-- url     : https://prove2.me/theorems/439b0f68-1a66-53fd-b8db-4b2187e383ef
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Rat Noether Frame cone Map map int cd36a13fdae0: P2 M Ground Theory Heights  Heights Hilbert Samuel Rat Noether Frame cone Map map int cd36a13fdae0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Rat Noether Frame cone Map map int cd36a13fdae0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Rat Noether Frame cone Map map int cd36a13fdae0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRatNoetherFrame.lean#L77-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRatNoetherFrame.lean#L77-L82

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_coneMap_map_int_cd36a13fdae0 (x : J → Ω) (f : MvPolynomial J ℤ) :
    coneMap ℚ x (MvPolynomial.map (Int.castRingHom ℚ) f) = coneMap ℤ x f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RatNoetherFrame».«coneMap_map_int» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_coneMap_map_int_cd36a13fdae0
