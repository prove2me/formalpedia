-- Prove2me | solution 1 for Formalism.MainNotions.DIV.sumHkM_nonneg_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:08:01.442522+00:00
-- url     : https://prove2.me/submissions/749c52b7-c2af-4225-b457-2cc7ee91882a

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
import Theorems.hex_bf.hex_eb.Thm_Formalism_MainNotions_DIV_logHk_nonneg_of_int
import Theorems.hex_ce.hex_6d.Thm_Formalism_MainNotions_DIV_aMinusQ_mono
import Theorems.hex_91.hex_49.Thm_Formalism_MainNotions_DIV_aMinusQ_first
import Theorems.hex_03.hex_64.Thm_Formalism_BasicNotions_DV_aMinusQ_int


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
theorem _root_.solution (D : D7) (j : ℕ) (h1 : 1 ≤ j) : 0 ≤ Formalism.MainNotions.InnerProductFormulaField.sumHkM D j := by
  unfold Formalism.MainNotions.InnerProductFormulaField.sumHkM
  refine Finset.sum_nonneg fun τ _ => ?_
  have hq : (D.R.sigW j).2 = D.R.m - j := rfl
  rw [hq]
  choose zz hz using fun c => DV.aMinusQ_int D j τ c
  refine logHk_nonneg_of_int _ _ (fun i => zz (D.R.m - j - 1 - i)) (fun i => ?_) (fun i l hil hl => ?_)
    (fun i hi => ?_)
  · unfold DV.aMinus
    rw [hz]
    norm_cast
  · have h := aMinusQ_mono D j τ (D.R.m - j - 1 - l) (D.R.m - j - 1 - i) (by omega) (by omega)
    rw [hz, hz] at h
    exact_mod_cast h
  · have a := aMinusQ_first D j h1 (by omega) τ
    have b := aMinusQ_mono D j τ 0 (D.R.m - j - 1 - i) (by omega) (by omega)
    have c := a.trans b
    rw [hz] at c
    have c' : (1 : ℤ) ≤ zz (D.R.m - j - 1 - i) := by exact_mod_cast c
    show 0 ≤ zz (D.R.m - j - 1 - i)
    omega
end Formalism.MainNotions.DIV
