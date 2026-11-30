-- Prove2me | solution 1 for Formalism.MainNotions.DIV.L1index_inst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:51:14.184788+00:00
-- url     : https://prove2.me/submissions/ebc460d5-9275-49b5-b6f9-f63f2a3ba4d2

import Mathlib
import Definitions.hex_26.hex_14.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ParahoricIdxZ
import Definitions.hex_5b.hex_e3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DatumConjInv
import Definitions.hex_b6.hex_5a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DatumBlockEigen
import Definitions.hex_48.hex_3a.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_LemmaU
import Definitions.hex_88.hex_a6.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_UMultOne
import Definitions.hex_d3.hex_ec.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_FamilyAuxiliaryPrimeSize
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_14.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GoodPartEigenspaceKernelSplitting
import Definitions.hex_82.hex_ea.Def_Formalism_DoubleCosetMeasures_StatementV
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_7a.hex_d4.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_FreeFamilyOfLeavesAndAdmissible
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions MeasureTheory Matrix ComplexConjugate
namespace Formalism.MainNotions.DIV
theorem _root_.solution (h : Formalism.MainNotions.ZetaProductPairs.L1index) {qn : ℝ} {a t idx : ℕ} {Zv : ℂ}
    (H : LemmaUInst qn a t idx Zv) :
    (idx : ℂ) * ((Formalism.MainNotions.ZetaProductPairs.zetaProd qn (a + t) : ℝ) : ℂ) * Zv =
      ((Formalism.MainNotions.ZetaProductPairs.zetaProd qn t : ℝ) : ℂ) := by
  obtain ⟨F, _, _, _, _, _, _, _, O, hO, ϖ, hϖ, h0, hl, hf, J', hJ1, hJ2, hJc, ρ, hρ, χ, nrm, lam, hc, c, hcl,
    hc1, μ, _, hμ, ν₁, _, _, hν₁, ν₂, _, _, hν₂, J, hJ, rfl, rfl, rfl⟩ := H
  exact h F O hO ϖ hϖ h0 hl hf a t J' hJ1 hJ2 hJc ρ hρ χ nrm lam hc c hcl hc1 μ hμ ν₁ hν₁ ν₂ hν₂ J hJ
end Formalism.MainNotions.DIV
