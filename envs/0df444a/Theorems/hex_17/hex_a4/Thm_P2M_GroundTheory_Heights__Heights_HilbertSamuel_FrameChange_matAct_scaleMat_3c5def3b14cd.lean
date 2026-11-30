-- Prove2me | Theorems.hex_17.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FrameChange_matAct_scaleMat_3c5def3b14cd
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FrameChange_matAct_scaleMat_3c5def3b14cd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:06:18.496836+00:00
-- url     : https://prove2.me/theorems/17a489d0-a752-4643-9c6c-b0abbd9a407c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Frame Change mat Act scale Mat 3c5def3b14cd: P2 M Ground Theory Heights  Heights Hilbert Samuel Frame Change mat Act scale Mat 3c5def3b14cd
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Frame Change mat Act scale Mat 3c5def3b14cd construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Frame Change mat Act scale Mat 3c5def3b14cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFrameChange.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFrameChange.lean#L40-L47

import Mathlib
import Definitions.hex_62.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsNatMulMemConeRingIntFin
import Definitions.hex_12.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFrameChange
import Definitions.hex_8e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRatNoetherFrame
import Definitions.hex_ff.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHSMTransport
import Definitions.hex_31.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResChiIndex
import Definitions.hex_40.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFrameChange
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FrameChange
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J]
open Classical

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FrameChange_matAct_scaleMat_3c5def3b14cd {D : ℕ} (e : Fin (D + 1) → J) (m : ℕ) (y : J → Ω) :
    matAct (scaleMat e m) y = scaleOff e m y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FrameChange».«matAct_scaleMat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FrameChange_matAct_scaleMat_3c5def3b14cd
