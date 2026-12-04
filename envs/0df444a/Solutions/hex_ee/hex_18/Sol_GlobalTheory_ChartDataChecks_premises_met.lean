-- Prove2me | solution 1 for GlobalTheory.ChartDataChecks.premises_met
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:41:58.271911+00:00
-- url     : https://prove2.me/submissions/20ae4164-baa4-4f47-8938-abfe05163c9d

import Mathlib
import Definitions.hex_a0.hex_f1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartCut
import Definitions.hex_fd.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_ChartLawPf
import Definitions.hex_12.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsChartGOfBasis
import Definitions.hex_68.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifBijectiveOfParam
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_50.hex_c4.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotSurjectiveSplitTorus
import Definitions.hex_cf.hex_de.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_WitnessIsFormalParam
import Theorems.hex_63.hex_de.Thm_GlobalTheory_ChartDataChecks_tanBasis_of_lieBasis
import Theorems.hex_b8.hex_0c.Thm_GlobalTheory_KeyPow_exists_isLieBasis
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_da.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_isLieBasis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (FGLaw)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartDataChecks
open GlobalTheory.ChartCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S : Type} [CommRing S] (x0 : Sp S ⟶ X0)
namespace GlobalTheory.ChartDataChecks
theorem _root_.solution [IsLocalRing S] :
    ∃ (n : ℕ) (tg : Fin n → (Sp (DualNumber S) ⟶ t.G.left)), IsTanBasisG t x0 tg := by
  have := t.semi.smooth
  have : Smooth ((Over.pullback x0).obj t.G).hom :=
    smooth_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _) this
  obtain ⟨n, v, hv⟩ := Chart.exists_isLieBasis _ this
  exact ⟨n, tanBasis_of_lieBasis t x0 v hv⟩
end GlobalTheory.ChartDataChecks
