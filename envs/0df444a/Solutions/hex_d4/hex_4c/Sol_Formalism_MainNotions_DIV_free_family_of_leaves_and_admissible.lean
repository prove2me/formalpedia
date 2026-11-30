-- Prove2me | solution 1 for Formalism.MainNotions.DIV.free_family_of_leaves_and_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:00:41.897245+00:00
-- url     : https://prove2.me/submissions/1c5843ae-1f2b-466f-9fc8-e75bff9b7cc4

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
import Theorems.hex_87.hex_e2.Thm_Formalism_MainNotions_DIV_constant_free_items_of_parts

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
theorem _root_.solution (GF : ∀ x (i : Fm.Ix x), Formalism.MainNotions.product_first_zeroth_parts.Th22 (Fm.D x i))
    (XF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.ZetaProductPairs.Loc (Fm.D x i) (Fm.ex x hx i).th)
    (S : Formalism.MainNotions.ZetaProductPairs.ConstantFreeFamily Fm GF XF)
    (hT : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.ZetaProductPairs.Tied (XF x hx i)) (link_brest_alt₂ : MultiplicityLeavesFamily Fm GF)
    (h5k : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, Formalism.MainNotions.ZetaProductPairs.HeckeKernelCommutation (Fm.D x i)) :
    ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ConstantFreeMultiplicityItems (Fm.X x i) (XF x hx i) := by
  intro x hx i
  obtain ⟨sFF, sL1, IsSettingL2, sL4, s0, sRE, sINT, -, -⟩ := S x hx i
  exact constant_free_items_of_parts _ (GF x i) _ sFF sL1 IsSettingL2 sL4 s0 sRE sINT (hT x hx i) (link_brest_alt₂ x hx i) (h5k x hx i)
end Formalism.MainNotions.DIV
