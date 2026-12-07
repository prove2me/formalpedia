-- Prove2me | solution 1 for GlobalTheory.AinfK.exists_thetaW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:20:34.723524+00:00
-- url     : https://prove2.me/submissions/026c2ba4-c0f9-49ae-9161-3bbaaf8149a5

import Mathlib
import Definitions.hex_0a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisPrescribedUnramifiedKummer
import Definitions.hex_15.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSumRootsOfUnity
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_cf.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalMapSurjective
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_76.hex_e9.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocF
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c0.hex_74.Thm_GlobalTheory_BKReal_exists_gen
import Theorems.hex_89.hex_23.Thm_GlobalTheory_BKReal_intToOC_thetaW
import Theorems.hex_b4.hex_c1.Thm_GlobalTheory_BKReal_wA_teich
import Theorems.hex_30.hex_61.Thm_GlobalTheory_MemLoc_IsTiltOf_untilt_eq
import Theorems.hex_91.hex_8f.Thm_GlobalTheory_MemLoc_PhiInj_exists_teich
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_d7.hex_85.Thm_GlobalTheory_UnramIdem_exists_gen
import Theorems.hex_81.hex_e4.Thm_GlobalTheory_UnramSpan_exists_teich
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal IsLocalRing Polynomial Formalism.BasicNotions.Examples₂.LB
open scoped Formalism.Per TensorProduct
open GlobalTheory GlobalTheory.AinfK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable {K} {a : ℕ} [NeZero a]
namespace GlobalTheory.AinfK
theorem _root_.solution [HasUnr a K] (h : Nat.card (ResidueField ↥(OL K)) = l ^ a) (x : ↥(OL K)) :
    ∃ w : Wq l a, residue _ (thetaW a K w) = residue _ x := by
  obtain ⟨y, hy, hx⟩ := exists_teich h x
  rw [← hx]
  rcases eq_or_ne y 0 with rfl | h0
  · exact ⟨0, by rw [map_zero]⟩
  obtain ⟨z, ω, hω, hz, -⟩ := exists_gen l a
  have h1 := one_lt_pow_l l a
  have : NeZero (l ^ a - 1) := ⟨by omega⟩
  have h2 : y ^ (l ^ a - 1) = 1 :=
    mul_right_cancel₀ h0 (by rw [← pow_succ, Nat.sub_add_cancel h1.le, hy, one_mul])
  obtain ⟨k, -, hk⟩ := hω.eq_pow_of_pow_eq_one (ξ := toOm K y) (by rw [← map_pow, h2, map_one])
  refine ⟨WittVector.teichmuller l z ^ k, congrArg _ (intToOC_injective K (Subtype.ext ?_))⟩
  rw [intToOC_thetaW, map_pow, map_pow, wA_teich, WittVector.fontaineTheta_teichmuller, SubmonoidClass.coe_pow,
    GlobalTheory.MemLoc.IsTiltOf.untilt_eq hz]
  exact (map_pow (algebraMap (Om l) ℂ_[l]) ω k).symm.trans (congrArg _ hk)
end GlobalTheory.AinfK
