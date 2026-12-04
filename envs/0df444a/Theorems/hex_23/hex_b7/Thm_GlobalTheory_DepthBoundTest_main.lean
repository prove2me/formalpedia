-- Prove2me | Theorems.hex_23.hex_b7.Thm_GlobalTheory_DepthBoundTest_main
-- name    : GlobalTheory.DepthBoundTest.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:35:02.492902+00:00
-- url     : https://prove2.me/theorems/23b7e7ca-2615-5043-b20d-a6663989755f
-- title:
--   Depth Bound Test: main
-- statement:
--   The Depth Bound Test construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ThetaMemLattice.lean#L121-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ThetaMemLattice.lean#L121-L139

import Mathlib
import Definitions.hex_78.hex_08.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RStatement
import Definitions.hex_e7.hex_49.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RPfVal
import Definitions.hex_14.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightFloorInequalities
import Definitions.hex_4e.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_FormAtOfClause
import Definitions.hex_ab.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_NuAlgLeOfCharts
import Definitions.hex_03.hex_74.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ThetaMemLattice
import Theorems.hex_f0.hex_d6.Thm_GlobalTheory_AdditiveBiext_main
import Theorems.hex_a7.hex_42.Thm_GlobalTheory_ChartCmp_FrameRatio_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main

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

theorem GlobalTheory.DepthBoundTest.main (Tp : ParamsT D L P) (hK : DV.KapDef D) {T : Top D} (h : LawsP T)
    (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) (nuWW : ℕ → HeightOneSpectrum (𝓞 T.Q.c.F) → ℝ)
    {j : ℕ} (hj : InR D j) (la : HeightOneSpectrum (𝓞 T.Q.c.F))
    (hg : ∀ i : Fin 2, ((D.host.g i : ℕ) : 𝓞 T.Q.c.F) ∉ la.asIdeal) (y : (recPJ h j hj).Pt la) :
    (recPJ h j hj).depth (runOf Tp hK (recB h.toLawsCore) hinj EX nuWW j).S.sW (lR Tp hK j) la y =
        (recPJ h j hj).depth 1 (lR Tp hK j) la y + (((ramOverZ la : ℝ) * clOf (lR Tp hK j) la : ℝ) : EReal) ∧
      (∀ f ∈ T.th j (lR Tp hK j), ∃ F ∈ (recPJ h j hj).thAll (lR Tp hK j), F.1 = f) ∧
      (lR Tp hK j).n = Tp.nWn ∧ (T.Q.l.M : ℕ) = D.host.g 0 * D.host.g 1 := by sorry
