-- Prove2me | Theorems.hex_02.hex_36.Thm_P2M_GroundTheory_Heights__Heights_NormalModelPlace_isPrime_map_normalModel_ac8191fa341d
-- name    : P2M_GroundTheory_Heights__Heights_NormalModelPlace_isPrime_map_normalModel_ac8191fa341d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:17:34.806049+00:00
-- url     : https://prove2.me/theorems/0236b817-f665-5105-8538-6af2fa1e18f7
-- title:
--   P2 M Ground Theory Heights  Heights Normal Model Place is Prime map normal Model ac8191fa341d: P2 M Ground Theory Heights  Heights Normal Model Place is Prime map normal Model ac8191fa341d
-- statement:
--   The P2 M Ground Theory Heights  Heights Normal Model Place is Prime map normal Model ac8191fa341d construction uses the P2 M Ground Theory Heights  Heights Normal Model Place is Prime map normal Model ac8191fa341d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PNormalModelPlace.lean#L84-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PNormalModelPlace.lean#L84-L89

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

theorem P2M_GroundTheory_Heights__Heights_NormalModelPlace_isPrime_map_normalModel_ac8191fa341d (hw : w ∈ IndefiniteRowSideFullHecke.ComplexSets.zeroSetIn M.ideal) :
    (M.ideal.map (algebraMap (MvPolynomial (Fin n ⊕ Fin M.m) ℂ)
      (Localization.AtPrime (RingHom.ker (eval w : MvPolynomial (Fin n ⊕ Fin M.m) ℂ →+* ℂ))))).IsPrime := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NormalModelPlace».«isPrime_map_normalModel» := P2M_GroundTheory_Heights__Heights_NormalModelPlace_isPrime_map_normalModel_ac8191fa341d
