-- Prove2me | Theorems.hex_41.hex_19.Thm_P2M_GroundTheory_Heights__Heights_NormalModelPlace_curveToPoint_injective_54e3d085a766
-- name    : P2M_GroundTheory_Heights__Heights_NormalModelPlace_curveToPoint_injective_54e3d085a766
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:35:08.706372+00:00
-- url     : https://prove2.me/theorems/41195166-c6b5-5317-9df5-6985b5e569e6
-- title:
--   P2 M Ground Theory Heights  Heights Normal Model Place curve To Point injective 54e3d085a766: P2 M Ground Theory Heights  Heights Normal Model Place curve To Point injective 54e3d085a766
-- statement:
--   The P2 M Ground Theory Heights  Heights Normal Model Place curve To Point injective 54e3d085a766 construction uses the P2 M Ground Theory Heights  Heights Normal Model Place curve To Point injective 54e3d085a766 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PNormalModelPlace.lean#L113-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PNormalModelPlace.lean#L113-L133

import Mathlib
import Definitions.hex_b6.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StNormalModelPlace
import Definitions.hex_b2.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelPlace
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
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.NormalModelPlace
variable {n : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} (M : IndefiniteRowSideFullHecke.ComplexSets.NormalModel J) (w : Fin n ⊕ Fin M.m → ℂ)

theorem P2M_GroundTheory_Heights__Heights_NormalModelPlace_curveToPoint_injective_54e3d085a766 (hw : w ∈ IndefiniteRowSideFullHecke.ComplexSets.zeroSetIn M.ideal) :
    Function.Injective (curveToPoint M w) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NormalModelPlace».«curveToPoint_injective» := P2M_GroundTheory_Heights__Heights_NormalModelPlace_curveToPoint_injective_54e3d085a766
