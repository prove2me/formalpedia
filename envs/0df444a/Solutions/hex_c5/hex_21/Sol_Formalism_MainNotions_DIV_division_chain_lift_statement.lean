-- Prove2me | solution 1 for Formalism.MainNotions.DIV.division_chain_lift_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:40:06.909235+00:00
-- url     : https://prove2.me/submissions/990ec920-42a7-4000-b678-f37f13080d64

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
import Theorems.hex_d7.hex_dd.Thm_Formalism_MainNotions_DIV_lift_hypotheses_family_of_parts
import Theorems.hex_a1.hex_58.Thm_Formalism_MainNotions_DIV_lift_hypotheses_family_leaves
import Theorems.hex_be.hex_4a.Thm_Formalism_MainNotions_DIV_lattice_length_bound_family_of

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
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions.DIV
theorem _root_.solution (A : ProvA) (XF20 : Formalism.MainNotions.InnerProductFormulaField.LocF Fm) (Csz Ksz CH : ℝ)
    (h1 : Formalism.MainNotions.SchurIrreducible.ArchimedeanRallisFirst A)
    (h19 : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, Formalism.MainNotions.ZetaProductPairs.L1 ∧ Formalism.MainNotions.ZetaProductPairs.L2 (Fm.X x i))
    (twenty_words_le_b : Formalism.MainNotions.InnerProductFormulaField.KudlaFamilyStatement Fm A XF20) (S20z : Formalism.MainNotions.InnerProductFormulaField.SizesFamily Csz Ksz Fm A XF20)
    (hV : Formalism.MainNotions.PrimeDegreeVariant.familyThetaUpInV0 Fm) (h3 : Formalism.MainNotions.PrimeDegreeVariant.familyExactRowOccurrence Fm)
    (hW : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.ZetaProductPairs.WtHyp (Fm.ex x hx i).th)
    (hR : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.InnerProductFormulaField.TieRowTyp (Fm.ex x hx i).th)
    (lintegral_lt_top_of_thetaIP_ne : LeafHypothesesFamily Fm A XF20) (hC : 0 ≤ Csz)
    (hS : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.InnerProductFormulaField.admS (Fm.D x i) (XF20 x hx i) (Fm.L x i) Csz)
    (hLp : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, 0 ≤ Formalism.MainNotions.InnerProductFormulaField.Lp (Fm.D x i) (Fm.L x i) ∧
      Formalism.MainNotions.InnerProductFormulaField.Lp (Fm.D x i) (Fm.L x i) ≤ Ksz * (Fm.L x i).La) :
    Formalism.MainNotions.InnerProductFormulaField.OrbitValuationBound Fm XF20 ∧
      ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, Formalism.MainNotions.InnerProductFormulaField.LogEigenvalueLowerBound (Fm.D x i) (Fm.L x i) (3 * Csz * Ksz) := by
  have LocalHeightDeterminant := lift_hypotheses_family_of_parts Fm hW hR
  have A20 := lift_hypotheses_family_leaves Fm A XF20 h1 h19 hV h3 lintegral_lt_top_of_thetaIP_ne
  exact ⟨twenty_words_le_b LocalHeightDeterminant A20, lattice_length_bound_family_of Fm A XF20 Csz Ksz CH S20z LocalHeightDeterminant A20 hC hS hLp⟩
end Formalism.MainNotions.DIV
