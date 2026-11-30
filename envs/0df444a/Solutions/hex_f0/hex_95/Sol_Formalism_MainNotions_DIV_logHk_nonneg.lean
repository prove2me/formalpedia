-- Prove2me | solution 1 for Formalism.MainNotions.DIV.logHk_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:49:19.032598+00:00
-- url     : https://prove2.me/submissions/b1c08d97-b5cb-4d34-82f8-2a1b1c850ef9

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
import Theorems.hex_24.hex_02.Thm_Formalism_MainNotions_DIV_hook_row
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution (n : ℕ) (a : ℕ → ℝ) (z : ℕ → ℕ) (ha : ∀ i < n, a i = z i)
    (hmono : ∀ i l, i < l → l < n → z l ≤ z i) : 0 ≤ Formalism.MainNotions.InnerProductFormulaField.logHk n a := by
  unfold Formalism.MainNotions.InnerProductFormulaField.logHk
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hG : Real.Gamma (a i + n - i) = ((z i + n - 1 - i).factorial : ℝ) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = i + k + 1 := ⟨n - i - 1, by omega⟩
    have e : z i + (i + k + 1) - 1 - i = z i + k := by omega
    rw [e, ← Real.Gamma_nat_eq_factorial, ha i hi']
    congr 1
    push_cast
    ring
  have hS : ∑ l ∈ Finset.Ioo i n, Real.log (a i - a l + l - i) =
      Real.log ((∏ l ∈ Finset.Ioo i n, (z i - z l + l - i) : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun l hl => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hl
      have a1 := hmono i l h1 h2
      have e : z i - z l + l - i = (z i - z l) + (l - i) := by omega
      rw [e, ha i hi', ha l h2, Nat.cast_add, Nat.cast_sub a1, Nat.cast_sub h1.le]
      congr 1
      ring
    · intro l hl
      obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hl
      have : 0 < z i - z l + l - i := by omega
      exact_mod_cast this.ne'
  rw [hG, hS, sub_nonneg]
  refine Real.log_le_log ?_ (by exact_mod_cast hook_row n i z hmono)
  have : 0 < ∏ l ∈ Finset.Ioo i n, (z i - z l + l - i) := by
    refine Finset.prod_pos fun l hl => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hl
    omega
  exact_mod_cast this
end Formalism.MainNotions.DIV
