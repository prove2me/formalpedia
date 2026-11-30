-- Prove2me | solution 1 for Formalism.MainNotions.DIV.division_chain_lift_recursive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:38:08.230575+00:00
-- url     : https://prove2.me/submissions/e1f2d072-1f49-403b-82b6-373be8c14734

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
import Theorems.hex_6c.hex_5d.Thm_Formalism_MainNotions_DIV_lift_hypotheses_of_parts
import Theorems.hex_5b.hex_7e.Thm_Formalism_MainNotions_DIV_lift_hypotheses_of_definitions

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
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.DIV
theorem _root_.solution (D : D7) (L : SizeData₂ D) (Z : DivX D) (T : ThetaX D) (A : ProvA) (X20 : Formalism.MainNotions.InnerProductFormulaField.Loc D)
    (Csz Ksz : ℝ) (h1 : Formalism.MainNotions.SchurIrreducible.ArchimedeanRallisFirst A) (hL1 : Formalism.MainNotions.ZetaProductPairs.L1) (hL2 : Formalism.MainNotions.ZetaProductPairs.L2 Z)
    (twenty_words_le_b : Formalism.MainNotions.InnerProductFormulaField.Stmt D Z T A X20) (S20z : Formalism.MainNotions.InnerProductFormulaField.SizesStatement D Z T A X20 L Csz Ksz)
    (hV : Formalism.MainNotions.PrimeDegreeVariant.ThetaUpInV0 D) (h3 : Formalism.MainNotions.PrimeDegreeVariant.ExactRowOccurrence D)
    (hW : Formalism.MainNotions.ZetaProductPairs.WtHyp T) (hR : Formalism.MainNotions.InnerProductFormulaField.TieRowTyp T) (hl : DV.LamDef D) (hk : DV.KapRBase Z)
    (hg : Formalism.MainNotions.InnerProductFormulaField.GapHyp T) (lintegral_lt_top_of_thetaIP_ne : LiftLeaves D Z T A X20) (hC : 0 ≤ Csz) (hS : Formalism.MainNotions.InnerProductFormulaField.admS D X20 L Csz)
    (hLp0 : 0 ≤ Formalism.MainNotions.InnerProductFormulaField.Lp D L) (hLp : Formalism.MainNotions.InnerProductFormulaField.Lp D L ≤ Ksz * L.La) :
    Formalism.MainNotions.InnerProductFormulaField.aux₃ D Z T X20 ∧ Formalism.MainNotions.InnerProductFormulaField.RallisSizeBound D L (3 * Csz) ∧ Formalism.MainNotions.InnerProductFormulaField.LogEigenvalueLowerBound D L (3 * Csz * Ksz) := by
  obtain ⟨c1, c2, c3, c4, tg, c7, c8, c9, hI, hRk⟩ := lintegral_lt_top_of_thetaIP_ne
  have LocalHeightDeterminant := lift_hypotheses_of_definitions D Z T hW hR hl hk hg
  have A20 := lift_hypotheses_of_parts D Z T A X20 h1 hL1 hL2 hV h3 c1 c2 c3 c4 tg c7 c8 c9 hI hRk
  obtain ⟨pz, -, p6⟩ := S20z LocalHeightDeterminant A20 hC hS
  exact ⟨twenty_words_le_b LocalHeightDeterminant A20, pz, p6 hLp0 hLp⟩
end Formalism.MainNotions.DIV
