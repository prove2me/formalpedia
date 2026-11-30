-- Prove2me | Theorems.hex_30.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_aeval_matSubst_7e86d686b330
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_aeval_matSubst_7e86d686b330
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:24:12.482539+00:00
-- url     : https://prove2.me/theorems/30c9ad8f-f4a3-5102-8bee-38471ad82d81
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index aeval mat Subst 7e86d686b330: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index aeval mat Subst 7e86d686b330
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index aeval mat Subst 7e86d686b330 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index aeval mat Subst 7e86d686b330 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiIndex.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiIndex.lean#L57-L61

import Mathlib
import Definitions.hex_31.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResChiIndex
import Definitions.hex_f4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymGram
import Definitions.hex_01.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResChiIndexLattice
import Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiIndex
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_aeval_matSubst_7e86d686b330 (B : Matrix J J ℚ) (x : J → Ω) (b : MvPolynomial J ℚ) :
    aeval x (matSubst B b) = aeval (matAct B x) b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResChiIndex».«aeval_matSubst» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_aeval_matSubst_7e86d686b330
