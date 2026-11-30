-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexGramMetricChange_resPt_ne_zero_9b220f3864e7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:06:26.723701+00:00
-- url     : https://prove2.me/submissions/b311ea95-8366-464f-bfbe-897dac87a318

import Mathlib
import Definitions.hex_f2.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComplexGramMetricChange
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_71.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionMetricPair
import Definitions.hex_2d.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionFormsIndependent
import Definitions.hex_72.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionDegree
import Definitions.hex_01.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComplexGramMetricChange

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Asymptotics
open scoped ComplexConjugate Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ComplexGramMetricChange
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ComplexGramMetricChange
theorem _root_.solution (d : HSMDatum D Ω κ) (y : d.R.X) : resPt d y ≠ 0 := by
  obtain ⟨i, hi⟩ := (d.R.mem y y (d.R.mem_U y)).1 ()
  intro h
  exact hi (congrFun h ⟨(), i⟩)
end GroundTheory.Heights₂.Heights.HilbertSamuel.ComplexGramMetricChange
