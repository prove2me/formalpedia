-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_NbarLeviChart_of_reg_7b901c0235bf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:48:55.520192+00:00
-- url     : https://prove2.me/submissions/494e05a9-b79e-4c94-9820-b8cf929a35b2

import Mathlib
import Definitions.hex_d3.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StNbarLeviChartFam
import Definitions.hex_85.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StNbarLeviChartReg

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree Filter Topology
open ReciprocityTheory.AnForm (levi)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E}
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace NbarLeviChart
theorem _root_.solution (h : NbarLeviChartReg.Statement) : LowerBoundFree.NbarLeviChart.Statement := by
  intro II Ψ _ _ K _ ι _ Ω _ _ E _ _ D O Lt _ _ _ X B p q t hs z hz w hw k hk
  exact h II Ψ K ι Ω E D X.H X.M X.S X.S_tied B p q t hs z hz w hw k hk
end NbarLeviChart
end GroundTheory.Heights₂.Heights.NineStatements
