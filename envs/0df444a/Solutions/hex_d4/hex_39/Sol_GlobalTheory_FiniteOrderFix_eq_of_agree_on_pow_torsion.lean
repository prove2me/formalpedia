-- Prove2me | solution 1 for GlobalTheory.FiniteOrderFix.eq_of_agree_on_pow_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:11:15.552601+00:00
-- url     : https://prove2.me/submissions/e38cfaec-5a41-49ef-9146-650bb6fc1818

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_EqOneOfPowEqOneOfCongrOne
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsEqPowOfTorsionCompEqOne
import Definitions.hex_e9.hex_39.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOddNeZero
import Definitions.hex_a6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqOfDominantGeometricPointsOfUnramified
import Definitions.hex_31.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionZerosTwistLe
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_72.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqOneOfFiniteOrderOfFixThreeTorsion
import Theorems.hex_cf.hex_2d.Thm_GlobalTheory_FiniteOrderFix_exists_sec_le
import Theorems.hex_3a.hex_4e.Thm_GlobalTheory_EndOnTorsion_eq_of_dim_zero
import Theorems.hex_4a.hex_61.Thm_GlobalTheory_PowSec_exists_basis_sections
import Theorems.hex_fb.hex_d4.Thm_GlobalTheory_SectionRing_exists_sectionRing
import Theorems.hex_9e.hex_19.Thm_GlobalTheory_SmoothDim_ringKrullDim_affineOpen
import Theorems.hex_40.hex_58.Thm_GlobalTheory_TorsionZero_top_le_iff
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_39.hex_c1.Thm_GlobalTheory_card_zeros_on_torsion_coset_le
import Theorems.hex_12.hex_0c.Thm_GlobalTheory_exists_mulPull_sec
import Theorems.hex_02.hex_90.Thm_GlobalTheory_graded_bezout_bound
import Theorems.hex_c3.hex_86.Thm_GlobalTheory_isIntegral_adjoin_of_mul_pow_mem
import Theorems.hex_9d.hex_28.Thm_GlobalTheory_polAV_isIntegral_of_isAlgClosed
import Theorems.hex_14.hex_4f.Thm_GlobalTheory_veryAmple_lbPow
import Theorems.hex_dd.hex_23.Thm_P2M_GlobalTheory_isClosedImmersion_equalizer___of_isSeparated_bdcf708e7a7d
import Theorems.hex_26.hex_6d.Thm_P2M_GlobalTheory_range_subset_range_equalizer___aeb7241b0453
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
open GlobalTheory GlobalTheory.FiniteOrderFix
namespace GlobalTheory.FiniteOrderFix
theorem _root_.solution (h : Laws) {K : Type} [Field K] [IsAlgClosed K] (P P' : PolAV (Sp K))
    {q : ℕ} (hq : 2 ≤ q) (hqK : (q : K) ≠ 0) (f f' : P.A ⟶ P'.A)
    (hf : ∀ (k : ℕ) (x : baseOver (Sp K) ⟶ P.A), x ^ q ^ k = 1 → x ≫ f = x ≫ f') : f = f' := by
  rcases Nat.eq_zero_or_pos P.g with hg | hg
  · exact EndOnTorsion.eq_of_dim_zero P P' hg _ _ (hf 0 1 (one_pow _))
  have := polAV_isIntegral_of_isAlgClosed K P
  have := P'.isAb.proper
  have hw : f.left ≫ P'.A.hom = f'.left ≫ P'.A.hom := (Over.w f).trans (Over.w f').symm
  have := isClosedImmersion_equalizer_ι_of_isSeparated P'.A.hom hw
  let U : P.A.left.Opens := ⟨(Set.range (equalizer.ι f.left f'.left))ᶜ,
    (equalizer.ι f.left f'.left).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hU : genericPoint P.A.left ∉ U := fun hU => by
    obtain ⟨m, s, hcov, hs⟩ := veryAmple_lbPow h.ample K P 4 le_rfl
    choose haff r hr hgen using hs
    obtain ⟨d, u, hu, hz⟩ := exists_sec_le P.A.hom P.isLB s hcov haff r hr hgen U hU
    obtain ⟨k, hk⟩ : ∃ k, 4 ^ P.g * P.g.factorial * d < (q ^ k) ^ 2 :=
      ⟨_, (Nat.lt_pow_self hq).trans_le (Nat.le_self_pow two_ne_zero _)⟩
    have hM : ((q ^ k : ℕ) : K) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hqK
    have hM1 : 1 ≤ q ^ k := Nat.one_le_pow _ _ (by omega)
    have hcard := (h.mulN (Sp K) P _ hM1).2.2.2.2 K (𝟙 _) hM
    have h₄ := card_zeros_on_torsion_coset_le h.mulN SectionRing.exists_sectionRing
      (PowSec.exists_basis_sections h.globalSectionsRank) (veryAmple_lbPow h.ample) (exists_mulPull_sec h.mulPull)
      SmoothDim.ringKrullDim_affineOpen polAV_isIntegral_of_isAlgClosed isIntegral_adjoin_of_mul_pow_mem
      graded_bezout_bound K P 4 d (q ^ k) 1 hg le_rfl hM u hu
    have h₅ : ∀ x : baseOver (Sp K) ⟶ P.A, x ^ q ^ k = 1 → ¬ ⊤ ≤ x.left ⁻¹ᵁ nonzeroLocus u :=
      fun x hx hx' => (TorsionZero.top_le_iff x.left _).1 (hz x.left (Over.w x) hx')
        (range_subset_range_equalizer_ι x.left (congrArg (·.left) (hf k x hx)) ⟨_, rfl⟩)
    have e : (q ^ k) ^ (2 * P.g) = (q ^ k) ^ 2 * (q ^ k) ^ (2 * P.g - 2) := by
      rw [← pow_add]; congr 1; omega
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun x => and_iff_left_of_imp (h₅ x)), hcard, e] at h₄
    exact absurd (Nat.le_of_mul_le_mul_right h₄ (pow_pos hM1 _)) (not_le.2 hk)
  have : IsDominant (equalizer.ι f.left f'.left) := ⟨dense_iff_closure_eq.2 (top_unique
    ((genericPoint_spec P.A.left).def.ge.trans (closure_mono (Set.singleton_subset_iff.2 (not_not.1 hU)))))⟩
  exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated P'.A.hom hw _ (equalizer.condition _ _))
end GlobalTheory.FiniteOrderFix
