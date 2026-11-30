-- Prove2me | solution 1 for Formalism.MainNotions.WeightDegreeSizes.on4F
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:03:05.257011+00:00
-- url     : https://prove2.me/submissions/4eca8849-6df5-4773-8eac-24b22f5f2f0b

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
import Theorems.hex_c3.hex_5f.Thm_Formalism_MainNotions_WeightDegreeSizes_onto_bound_of_exponents
import Theorems.hex_4e.hex_96.Thm_Formalism_MainNotions_WeightDegreeSizes_onszF
import Theorems.hex_cd.hex_ba.Thm_Formalism_MainNotions_WeightDegreeSizes_jszF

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
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions.WeightDegreeSizes
theorem _root_.solution (he : 0 < eps) (XF : ∀ x (i : Fm.Ix x), LocalQuadraticParts.Loc (Fm.D x i)) {C1 CJ A : ℝ} (hC1 : 0 ≤ C1) (hCJ : 0 ≤ CJ)
    (hO : ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, PDVN.ONTwJ (Fm.D x i) (Fm.L x i) C1)
    (hJ : ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, admJ (Fm.D x i) (Fm.L x i) (XF x i) CJ A) :
    ∃ C x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, LocalQuadraticParts.ArchimedeanSignatureMatching (Fm.D x i) (Fm.L x i) (XF x i) C 1 := by
  obtain ⟨a, hO⟩ := hO
  obtain ⟨b, hJ⟩ := hJ
  obtain ⟨C, c, h1⟩ := onszF Fm
  obtain ⟨C', d, h2⟩ := jszF Fm hCJ A
  refine ⟨C1 * C + C', max (max a b) (max c d), fun x hx0 hx i => ?_⟩
  have ga : a ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx0
  have gb : b ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx0
  have gc : c ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx0
  have gd : d ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx0
  exact onto_bound_of_exponents hC1 (hO x ga hx i) (hJ x gb hx i) (h1 x gc hx i) (h2 x gd hx i)
end Formalism.MainNotions.WeightDegreeSizes
