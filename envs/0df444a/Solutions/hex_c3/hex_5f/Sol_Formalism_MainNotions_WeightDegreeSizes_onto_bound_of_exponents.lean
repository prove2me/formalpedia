-- Prove2me | solution 1 for Formalism.MainNotions.WeightDegreeSizes.onto_bound_of_exponents
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:22:19.972135+00:00
-- url     : https://prove2.me/submissions/64917dd2-5fe2-4c11-9bee-3d7d115ec4b1

import Mathlib
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Theorems.hex_b1.hex_2c.Thm_Formalism_MainNotions_WeightDegreeSizes_logWeight_nonneg
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_WeightDegreeSizes_onRj_nonneg
import Theorems.hex_61.hex_a9.Thm_Formalism_MainNotions_WeightDegreeSizes_onBoundJ_eq
import Theorems.hex_f5.hex_17.Thm_Formalism_MainNotions_WeightDegreeSizes_termwise_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightDegreeSizes
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable (D : D7)
namespace Formalism.MainNotions.WeightDegreeSizes
theorem _root_.solution {D : D7} {L : SizeData₂ D} {X : LocalQuadraticParts.Loc D} {C1 CJ A C C' Cabs : ℝ} (hC1 : 0 ≤ C1) (hO : PDVN.ONTwJ D L C1)
    (hJ : admJ D L X CJ A) (hS1 : OntoSizeBound D L C Cabs) (hS2 : ExponentSumSize D L CJ A C' Cabs) :
    LocalQuadraticParts.ArchimedeanSignatureMatching D L X (C1 * C + C') Cabs := by
  obtain ⟨fl, r, h1, h2, h3, h4, -⟩ := hO
  have hS : PDVN.onBoundJ D L C1 + JB D L CJ A ≤ (C1 * C + C') * L.sc.x ^ (Cabs * L.sc.eps) * (L.B0 + L.Nc) := by
    have := mul_le_mul_of_nonneg_left hS1 hC1
    unfold ExponentSumSize at hS2
    rw [onBoundJ_eq]
    nlinarith
  refine ⟨PDVN.onRj D fl r, fl, r, h1, h2, hJ.1, fun _ _ => rfl, fun w hw => termwise_of (h3 w hw), fun j hj => ?_⟩
  have h0 : ∀ w, 0 ≤ SizeData₂.lwP w * ur D w (PDVN.onRj D fl r j w + X.Jx j w) := fun w =>
    mul_nonneg (logWeight_nonneg w) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (onRj_nonneg h1 h2 j w) (hJ.1 j w)))
  have hb : ∀ T : Finset D.what₂.places.Pl, ∑ w ∈ T, SizeData₂.lwP w * ur D w (PDVN.onRj D fl r j w + X.Jx j w) ≤
      (C1 * C + C') * L.sc.x ^ (Cabs * L.sc.eps) * (L.B0 + L.Nc) := fun T => by
    refine le_trans (le_of_eq ?_) (le_trans (add_le_add (h4 j hj T) (hJ.2 j hj T)) hS)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold ur; ring
  have hs : Summable fun w => SizeData₂.lwP w * ur D w (PDVN.onRj D fl r j w + X.Jx j w) := summable_of_sum_le h0 hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb⟩
end Formalism.MainNotions.WeightDegreeSizes
