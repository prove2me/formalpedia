-- Prove2me | Theorems.hex_1e.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphDeg_proof_e82dce64efde
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphDeg_proof_e82dce64efde
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:20:35.137941+00:00
-- url     : https://prove2.me/theorems/1e1e4e4c-fb1e-5404-a8e1-33e2086191d1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Deg proof e82dce64efde: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Deg proof e82dce64efde
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Deg proof e82dce64efde construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Deg proof e82dce64efde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockGraphDeg.lean#L45-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockGraphDeg.lean#L45-L97

import Mathlib
import Definitions.hex_69.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockGraphDeg
import Definitions.hex_52.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockGraphFibreRatio
import Definitions.hex_91.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsChartRankAdjoin
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_e3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockGraphDeg
import Theorems.hex_e9.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Inter_GenericPointExists_proof_ea6d93ea06df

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open BlockGraphDeg

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphDeg_proof_e82dce64efde (hGr : GraphStatement) (hImg : BlockGraphImage.Statement)
    (hEx : GenFibreExistsStatement) (hDim : FibreDimStatement)
    (hEU : ∀ (F : Type) [Field F] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)],
      ExistsUniqueStatement F ι)
    (hCR : Inter.ChartRankAdjoin.Statement) (hRat : BlockGraphFibreRatio.Statement) :
    BlockGraphDeg.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockGraphDeg».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphDeg_proof_e82dce64efde
