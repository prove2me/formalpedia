-- Prove2me | Theorems.hex_11.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_NormalModelPlace_algebraMap_pointLocalRing_eq_zero_iff_3992dedce5da
-- name    : P2M_GroundTheory_Heights__Heights_NormalModelPlace_algebraMap_pointLocalRing_eq_zero_iff_3992dedce5da
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:35:08.535336+00:00
-- url     : https://prove2.me/theorems/11d0c640-c860-56f7-88d3-18a208b5f111
-- title:
--   P2 M Ground Theory Heights  Heights Normal Model Place algebra Map point Local Ring eq zero iff 3992dedce5da: P2 M Ground Theory Heights  Heights Normal Model Place algebra Map point Local Ring eq zer
-- statement:
--   The P2 M Ground Theory Heights  Heights Normal Model Place algebra Map point Local Ring eq zero iff 3992dedce5da construction uses the P2 M Ground Theory Heights  Heights Normal Model Place algebra Map point Local Ring eq zero iff 3992dedce5da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PNormalModelPlace.lean#L99-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PNormalModelPlace.lean#L99-L111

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

theorem P2M_GroundTheory_Heights__Heights_NormalModelPlace_algebraMap_pointLocalRing_eq_zero_iff_3992dedce5da (hw : w ∈ IndefiniteRowSideFullHecke.ComplexSets.zeroSetIn M.ideal)
    (b : MvPolynomial (Fin n ⊕ Fin M.m) ℂ) :
    algebraMap (MvPolynomial (Fin n ⊕ Fin M.m) ℂ) (pointLocalRing M.ideal w) b = 0 ↔ b ∈ M.ideal := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NormalModelPlace».«algebraMap_pointLocalRing_eq_zero_iff» := P2M_GroundTheory_Heights__Heights_NormalModelPlace_algebraMap_pointLocalRing_eq_zero_iff_3992dedce5da
