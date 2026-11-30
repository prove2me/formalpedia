-- Prove2me | Theorems.hex_26.hex_52.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_isMultiHomog_X_blk_2a1c0db2debf
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_isMultiHomog_X_blk_2a1c0db2debf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:17:48.377053+00:00
-- url     : https://prove2.me/theorems/26524240-a5be-5ecc-aea3-1317dfd7c39a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Coeff Cycle is Multi Homog X blk 2a1c0db2debf: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Coeff Cycle is Multi Homog X bl
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Coeff Cycle is Multi Homog X blk 2a1c0db2debf construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Coeff Cycle is Multi Homog X blk 2a1c0db2debf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockCoeffCycle.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockCoeffCycle.lean#L29-L38

import Mathlib
import Definitions.hex_b5.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockCoeffCycle
import Definitions.hex_0e.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockHorizDiv
import Definitions.hex_d9.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockTop
import Definitions.hex_e1.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricTransportSmooth
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_c5.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockCoeffCycle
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
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockCoeffCycle
variable {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_isMultiHomog_X_blk_2a1c0db2debf (b : Fin 2) (i : κ) :
    IsMultiHomog (X ⟨b, i⟩ : MRing (FinTwoTypeFamily κ)) (Pi.single b 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockCoeffCycle».«isMultiHomog_X_blk» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_isMultiHomog_X_blk_2a1c0db2debf
