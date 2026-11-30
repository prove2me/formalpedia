-- Prove2me | solution 1 for Formalism.MainNotions.DIV.lift_sum_bound_admissible_of_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:29:57.539777+00:00
-- url     : https://prove2.me/submissions/f8f2763f-3f89-4004-a37e-a6e8adced5ec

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
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_93.Thm_Formalism_MainNotions_PDVN_ramIdx_conj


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
open Formalism.BasicNotions Formalism.BasicNotions.DV
namespace Formalism.MainNotions.DIV
theorem _root_.solution (D : D7) (L : SizeData₂ D) (X : Formalism.MainNotions.LocalQuadraticParts.Loc D) (C' BJ C Cabs : ℝ)
    (h : Formalism.MainNotions.PDVN.ONTwJ D L C') (hJ0 : ∀ j w, 0 ≤ X.Jx j w)
    (hJ : ∀ j ∈ SizeData₂.lifts D, ∀ T : Finset D.what₂.places.Pl,
      ∑ w ∈ T, SizeData₂.lwP w * ur D w (X.Jx j w) ≤ BJ)
    (hsz : Formalism.MainNotions.PDVN.onBoundJ D L C' + BJ ≤ C * L.sc.x ^ (Cabs * L.sc.eps) * (L.B0 + L.Nc)) :
    Formalism.MainNotions.LocalQuadraticParts.ArchimedeanSignatureMatching D L X C Cabs := by
  obtain ⟨fl, r, h1, h2, h3, h4, -⟩ := h
  have hl : ∀ w : D.what₂.places.Pl, 0 ≤ SizeData₂.lwP w := by
    intro w
    unfold SizeData₂.lwP lw
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have herr : ∀ j w, 0 ≤ Formalism.MainNotions.PDVN.onRj D fl r j w := by
    intro j w
    unfold Formalism.MainNotions.PDVN.onRj
    exact add_nonneg (h1 _ _) (div_nonneg (add_nonneg (h2 _ _) (h2 _ _)) (Nat.cast_nonneg _))
  refine ⟨fun j w => Formalism.MainNotions.PDVN.onRj D fl r j w, fl, r, h1, h2, hJ0, fun j w => rfl, fun w hw => ?_,
    fun j hj => ?_⟩
  · have he : (0 : ℝ) < (D.what₂.places.ramIdx w : ℝ) := by exact_mod_cast D.what₂.places.ramIdx_pos w
    have k := mul_le_mul_of_nonneg_left (h3 w hw) he.le
    have e : (D.what₂.places.ramIdx w : ℝ) * Formalism.MainNotions.PDVN.onL D L (D.what₂.muAt w) w =
        ∑ j ∈ SizeData₂.lifts D,
          (((D.what₂.Ij (D.what₂.muAt w) j w : ℝ) +
            (D.what₂.Ij (D.what₂.muAt w) j (D.what₂.places.conj w) : ℝ)) /
            (D.what₂.D0 : ℝ) - 2 * ur D w (L.F j w)) := by
      unfold Formalism.MainNotions.PDVN.onL Formalism.MainNotions.PDVN.inL ur
      rw [Finset.mul_sum, Formalism.MainNotions.PDVN.ramIdx_conj]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [e] at k
    exact k
  · have hnn : ∀ w, 0 ≤ SizeData₂.lwP w * ur D w (Formalism.MainNotions.PDVN.onRj D fl r j w + X.Jx j w) := fun w =>
      mul_nonneg (hl w) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (herr j w) (hJ0 j w)))
    have hb : ∀ T : Finset D.what₂.places.Pl,
        ∑ w ∈ T, SizeData₂.lwP w * ur D w (Formalism.MainNotions.PDVN.onRj D fl r j w + X.Jx j w) ≤
          C * L.sc.x ^ (Cabs * L.sc.eps) * (L.B0 + L.Nc) := by
      intro T
      have : ∑ w ∈ T, SizeData₂.lwP w * ur D w (Formalism.MainNotions.PDVN.onRj D fl r j w + X.Jx j w) =
          ∑ w ∈ T, SizeData₂.lwP w * ur D w (Formalism.MainNotions.PDVN.onRj D fl r j w) +
            ∑ w ∈ T, SizeData₂.lwP w * ur D w (X.Jx j w) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        unfold ur
        ring
      rw [this]
      exact le_trans (add_le_add (h4 j hj T) (hJ j hj T)) hsz
    have hs := summable_of_sum_le hnn hb
    exact ⟨hs, hs.tsum_le_of_sum_le hb⟩
end Formalism.MainNotions.DIV
