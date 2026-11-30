-- Prove2me | Theorems.hex_18.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_LineFuller_lineFuller_cuspU_13808d2c32b9
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_LineFuller_lineFuller_cuspU_13808d2c32b9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:28:53.483465+00:00
-- url     : https://prove2.me/theorems/18a5f090-41f4-5199-af75-285784a37bd6
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Line Fuller line Fuller cusp U 13808d2c32b9: P2 M Ground Theory Heights  Heights Nine Statements Line Fuller line Fuller cusp U 13808d2c32b9
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Line Fuller line Fuller cusp U 13808d2c32b9 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Line Fuller line Fuller cusp U 13808d2c32b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/Objects.lean#L155-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/Objects.lean#L155-L156

import Mathlib
import Definitions.hex_c3.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ThreeLeLevel
import Definitions.hex_83.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GaussCM
import Definitions.hex_2e.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_TwistVecLinearIndependent
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
  GroundTheory.Heights₂.Heights.LowerBoundFree.Line GroundTheory.Heights₂.Heights.NineStatements.Twist
open scoped Matrix
open GroundTheory.Heights₂.Heights.NineStatements.LineFuller
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])

theorem P2M_GroundTheory_Heights__Heights_NineStatements_LineFuller_lineFuller_cuspU_13808d2c32b9 (z : (Σ _ : Unit, Fin 2) → ℂ) : (lineFuller II hII).cuspU z = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«LineFuller».«lineFuller_cuspU» := P2M_GroundTheory_Heights__Heights_NineStatements_LineFuller_lineFuller_cuspU_13808d2c32b9
