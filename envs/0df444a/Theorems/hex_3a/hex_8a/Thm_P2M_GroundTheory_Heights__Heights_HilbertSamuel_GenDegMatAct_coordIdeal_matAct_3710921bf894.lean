-- Prove2me | Theorems.hex_3a.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_coordIdeal_matAct_3710921bf894
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_coordIdeal_matAct_3710921bf894
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:21:09.373802+00:00
-- url     : https://prove2.me/theorems/3a8ae4a7-83fb-5c54-b382-f83d26eb3a14
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act coord Ideal mat Act 3710921bf894: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act coord Ideal mat Act 3710921bf894
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act coord Ideal mat Act 3710921bf894 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act coord Ideal mat Act 3710921bf894 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenDegMatAct.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenDegMatAct.lean#L63-L66

import Mathlib
import Definitions.hex_de.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegMatAct
import Definitions.hex_2c.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegMatAct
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenDegMatAct
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_coordIdeal_matAct_3710921bf894 (B : Matrix J J ℚ) (x : J → Ω) :
    coordIdeal ℚ (matAct B x) = (coordIdeal ℚ x).comap (linSubst B) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenDegMatAct».«coordIdeal_matAct» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_coordIdeal_matAct_3710921bf894
