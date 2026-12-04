-- Prove2me | solution 1 for GlobalTheory.DepthBoundTest.theta_mem_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:47:25.677938+00:00
-- url     : https://prove2.me/submissions/1d14d276-5e86-49ab-9b80-07332ef114e5

import Mathlib
import Definitions.hex_78.hex_08.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RStatement
import Definitions.hex_e7.hex_49.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RPfVal
import Definitions.hex_14.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightFloorInequalities
import Definitions.hex_4e.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_FormAtOfClause
import Definitions.hex_ab.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_NuAlgLeOfCharts
import Definitions.hex_03.hex_74.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ThetaMemLattice
import Theorems.hex_ad.hex_25.Thm_GlobalTheory_DepthBoundTest_lastPos_run
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA
import Theorems.hex_13.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_lastPos_wtA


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
open GlobalTheory GlobalTheory.DepthBoundTest
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
variable {D : D7}
variable {L : SizeData₂ D} {P : ParameterChoice' D L}
namespace GlobalTheory.DepthBoundTest
theorem _root_.solution (Tp : ParamsT D L P) (hK : DV.KapDef D) {T : Top D} (h : LawsP T) {j : ℕ} (hj : InR D j)
    {f : T.R j} (hf : f ∈ T.th j (lR Tp hK j)) :
    ∃ F ∈ (recPJ h j hj).thAll (lR Tp hK j), F.1 = f := by
  have hc : f ∈ cutR T.C j (lR Tp hK j) := by
    rw [cutR_eq T.C hj]
    exact h.thCusp j hj _ _ (dom_wtA _) (ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.lastPos_wtA h hj _ (lastPos_run Tp hK hj)) f hf
  exact ⟨⟨f, hc⟩, Submodule.subset_span hf, rfl⟩
end GlobalTheory.DepthBoundTest
