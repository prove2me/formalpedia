-- Prove2me | solution 2 for GlobalTheory.TorsionAnyChar.existsAut_any
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:25:17.603657+00:00
-- url     : https://prove2.me/submissions/b2a55181-50b8-48cd-8db1-171779eb67f5

import Mathlib
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_3c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicSumSectionsOfFiniteSumsOnThickenings
import Definitions.hex_d1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProductOfSectionsExpandsToConvolution
import Definitions.hex_07.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HeckeOperatorMultiplicativeOnSectionProducts
import Definitions.hex_da.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAutomorphismInducingFrobeniusAllDegrees
import Definitions.hex_72.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqOneOfFiniteOrderOfFixThreeTorsion
import Definitions.hex_32.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_InducedFrobeniusCompUniqueOrigin
import Definitions.hex_57.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsInducedTranslationFrobeniusOnSections
import Definitions.hex_2d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_InducesFrobeniusOnSectionsTranslationIffImage
import Definitions.hex_85.hex_22.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DimEqRankAddDim
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardQuotientKTorsionPairs
import Definitions.hex_7f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairing
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_f8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfFiniteOrderAny
import Theorems.hex_58.hex_34.Thm_GlobalTheory_TorsionAnyChar_phiProj_any
import Theorems.hex_07.hex_fd.Thm_GlobalTheory_TorsionAnyChar_phiMul_any
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_6d.hex_6f.Thm_GlobalTheory_DescentPairing_exists_frame
import Theorems.hex_10.hex_8e.Thm_GlobalTheory_InducingAut_exists_frame
import Theorems.hex_21.hex_c0.Thm_GlobalTheory_InducingAut_exists_frame_pow
import Theorems.hex_b8.hex_96.Thm_GlobalTheory_InducingAut_exists_qk_mul
import Theorems.hex_79.hex_48.Thm_GlobalTheory_InducingAut_exists_transport
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_InducingAut_mul_chart_iff
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_43.hex_8f.Thm_GlobalTheory_PrimeSection_exists_transport
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d4.hex_13.Thm_GlobalTheory_T_exists_automorphism_of_multiplicative_section_family
import Theorems.hex_fd.hex_0e.Thm_GlobalTheory_ThetaLin_sval_of_isTwistPull
import Theorems.hex_4f.hex_9e.Thm_GlobalTheory_TorusExt_qk_ext
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_TwistZero_Triv_mul
import Theorems.hex_86.hex_0d.Thm_GlobalTheory_UT_CoefPhi_exists_frame
import Theorems.hex_59.hex_2d.Thm_GlobalTheory_UT_ProdConv_exists_frame
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_aa.hex_09.Thm_GlobalTheory_UnifUniq_exists_transport
import Theorems.hex_75.hex_07.Thm_GlobalTheory_VeryAmplePow_exists_frame
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_b6.hex_98.Thm_P2M_GlobalTheory_FieldBaseChange_sec_ext__7d36e2669680
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_fd.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_transport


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
noncomputable section
open GlobalTheory GlobalTheory.TorsionAnyChar
open GlobalTheory.FieldBaseChange GlobalTheory.InducingAut
namespace GlobalTheory.TorsionAnyChar
theorem _root_.solution : LL → AnyUF fun {R} _ _ {I} {D} {A} {G} _ _ U F _ _ => ∀ (k : ℕ), 1 ≤ k → ∀ p : QkPt D.toPre F k, ∃ ψ : (TFK (R := R) F ⊗ A.A) ≅ (TFK (R := R) F ⊗ A.A), ∀ (n N : ℕ), 1 ≤ n → N = k * n → ∀ q : QkPt D.toPre F N, q.y = n • p.y → q.g = p.g → IndAt U.toUnifPre F N q ψ.hom := by
  intro hL R _ _ I hI D A G _ _ hS U F _ _ _ k hk p
  have hG := hL.1.globalFns
  have hN : ∀ n, 1 ≤ k * (n + 1) := fun n => Nat.mul_pos hk n.succ_pos
  obtain ⟨w₀, hw₀⟩ := U.ext
  obtain ⟨w, hw⟩ := exists_frame D.toPre F k p.g.b
  choose ω hω vω using fun n => exists_frame_pow w hw (n + 1)
  let q : ∀ n, QkPt D.toPre F (k * (n + 1)) := fun n =>
    ⟨(n + 1) • p.y, p.g, exists_qk_mul D.tau_bimult p (n + 1)⟩
  choose Φ hΦ using fun n => phiProj_any hL R I hI D F (k * (n + 1)) (hN n)
  have hΦ' := fun n => (hΦ n).1 (q n) (ω n) (hω n)
  choose Ψ lin ex un using fun n => exists_transport hG U F (hN n) hw₀ _ (hΦ' n).1
  have mul : ∀ m : Fin 3 → ℕ, m 2 = m 0 + m 1 + 1 → ∀ t : ∀ i, SecA A F (k * (m i + 1)),
      (∀ z J, Good A.L z J → sA (t 2) (𝟙 _) z J = sA (t 0) (𝟙 _) z J * sA (t 1) (𝟙 _) z J) →
      ∀ z J, Good A.L z J → sA (Ψ _ (t 2)) (𝟙 _) z J = sA (Ψ _ (t 0)) (𝟙 _) z J * sA (Ψ _ (t 1)) (𝟙 _) z J := by
    intro m hm t
    choose s hs hs' using fun i => ex (m i) (t i)
    exact phiMul_any hL R I hI D A G hS U F w₀ hw₀ k hk p w hw (fun i => m i + 1) (fun i => k * (m i + 1))
      (fun i => ⟨Nat.succ_pos _, rfl⟩) (by show m 2 + 1 = m 0 + 1 + (m 1 + 1); omega) (fun i => q (m i))
      (fun i => ω (m i)) (fun i => ⟨rfl, rfl, hω _, vω _⟩) t (fun i => Ψ _ (t i)) s _
      (fun i => ⟨hs i, hs' i, ((hΦ' _).2 _ _).2 rfl⟩)
  obtain ⟨ψ, hψ, hα⟩ := GlobalTheory.T.exists_automorphism_of_multiplicative_section_family F _ A (jFK (R := R) F) k hk Ψ lin (fun a b s s' s'' h =>
    (mul_chart_iff A.isLB _ _ _ _).2 (mul ![a, b, a + b + 1] rfl
      (Fin.cons s (Fin.cons s' (Fin.cons s'' finZeroElim))) ((mul_chart_iff A.isLB _ _ _ _).1 h)))
  refine ⟨ψ, fun n N hn hN' q' hy hg => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  subst hN'
  obtain rfl : q' = q n := GlobalTheory.TorusExt.qk_ext hy hg
  obtain ⟨α, hα, tw⟩ := hα n
  refine ⟨hψ, fun w₁ hw₁ => ⟨α, ω n, hα, hω n, fun t t' s s' h h' H => ?_⟩⟩
  obtain rfl : t' = Ψ n t := sec_ext' A.isLB fun y J hJ =>
    (GlobalTheory.ThetaLin.sval_of_isTwistPull A.A H (𝟙 _) y hJ).trans
      (GlobalTheory.ThetaLin.sval_of_isTwistPull A.A (tw t) (𝟙 _) y hJ).symm
  exact ((hΦ' n).2 _ _).2 (un n w₁ hw₁ t s s' h h')
end GlobalTheory.TorsionAnyChar
