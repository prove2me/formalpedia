-- Prove2me | solution 1 for GlobalTheory.pullAl_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:21:43.544246+00:00
-- url     : https://prove2.me/submissions/a27bd7ee-f45c-436c-b015-4c982c7d03f1

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_d4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqZeroOfSval
import Theorems.hex_a7.hex_57.Thm_GlobalTheory_PullComp_sval_of_heq
import Theorems.hex_5d.hex_42.Thm_GlobalTheory_PullComp_sval_eq_zero
import Theorems.hex_32.hex_2d.Thm_GlobalTheory_PullComp_eq_zero_of_sval
import Theorems.hex_73.hex_12.Thm_GlobalTheory_PullComp_aF_comp
import Theorems.hex_a4.hex_30.Thm_GlobalTheory_PullComp_zF_aF
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_3c.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_pow
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open PullComp
namespace GlobalTheory
theorem _root_.solution : Laws → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (D : DegData V (maximalIdeal V)) (F : Type) [Field F] [Algebra (FractionRing V) F] (O : Type) [CommRing O] [StarRing O] [Module O D.toPre.X] (oa : D.toPre.OAct O) (w0 : O), TraceFormTwistIso D.toPre oa w0 → ∀ (a a' : O) (N N' k : ℕ), 1 ≤ N → 1 ≤ N' → 1 ≤ k → a * star a = (N : O) → a' * star a' = (N' : O) → ∀ (s : Fam D.toPre F k) (s₁ : Fam D.toPre F (k * N')) (s₂ : Fam D.toPre F (k * N' * N)) (s₃ : Fam D.toPre F (k * (N' * N))), PullAl D F oa a' k N' s s₁ → PullAl D F oa a (k * N') N s₁ s₂ → HEq s₂ s₃ → PullAl D F oa (a' * a) k (N' * N) s s₃ := by
  intro _ V _ _ _ D F _ _ O _ _ _ oa w0 _ a a' N N' k hN hN' _ _ _ s s₁ s₂ s₃ h₁ h₂ he
  have hL : D.toPre.P.L.IsLB := D.toPre.P.isLB
  have hst : ∀ χ : D.toPre.X, star (a' * a) • χ = star a • star a' • χ := fun χ => by
    rw [star_mul, mul_smul]
  have hcl : (aF D F oa a).left ≫ (aF D F oa a').left = (aF D F oa (a' * a)).left :=
    congrArg (fun q => q.left) (aF_comp D F oa a a')
  have hzl : (DegPre.zF D.toPre F).left ≫ (aF D F oa a).left = (DegPre.zF D.toPre F).left :=
    congrArg (fun q => q.left) (zF_aF D F oa a)
  refine ⟨fun χ => ?_, fun β hβ => ?_⟩
  · obtain ⟨u₁, hu₁, c₁, r₁⟩ := h₁.1 χ
    obtain ⟨u₂, hu₂, c₂, r₂⟩ := h₂.1 (star a' • χ)
    obtain ⟨u, hu, vu⟩ := exists_gen hL (φ' := pullφ D F oa (a' * a) χ) (ε' := pullε k (N' * N)) (fun U _ h => by
        simp only [pullφ, pullε, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, hst, ← hcl, Category.assoc,
          zpow_neg, Finset.prod_inv_distrib, Nat.mul_assoc]
        group)
      (LB.mulGen D.toPre.P.L _ _ _ _ u₂ (LB.pullGen D.toPre.P.L _ _ u₁ (aF D F oa a).left))
      (mulGen_isGen _ _ _ _ _ _ _ hu₂ (pullGen_isGen _ _ _ _ hu₁ _))
    refine ⟨u, hu, corr_of_val hL fun y J hJ => ?_, (secRel_iff hL _ _ _ _ _ _ _ _ _ _).2 fun y J hJ => ?_⟩
    · have e₁ := val_corr hJ c₁ (𝟙 _)
      have e₂ := val_corr hJ c₂ (𝟙 _)
      rw [val_pull hJ, val_pull hJ, val_pow] at e₁ e₂
      rw [val_pull hJ, val_pull hJ, val_pow, vu _ _ y J hJ, val_mul hJ, val_pull hJ, Category.assoc, hzl, e₁, e₂,
        ← pow_add]
      congr 1
      obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      obtain ⟨N', rfl⟩ : ∃ n, N' = n + 1 := ⟨N' - 1, by omega⟩
      have : (N' + 1) * (N + 1) - 1 = (N' + 1) * N + N' := by
        rw [Nat.sub_eq_iff_eq_add (Nat.succ_le_of_lt (by positivity))]; ring
      rw [this, Nat.add_sub_cancel, Nat.add_sub_cancel]
      ring
    · rw [sval_of_heq D F (Nat.mul_assoc k N' N) s₂ s₃ he (hst χ),
        (secRel_iff hL _ _ _ _ _ _ _ _ _ _).1 r₂ _ _ y J hJ, (secRel_iff hL _ _ _ _ _ _ _ _ _ _).1 r₁ _ _ y J hJ,
        vu _ _ y J hJ, val_mul hJ, val_pull hJ, Category.assoc, hcl, Units.val_mul]
      ring
  · refine eq_zero_of_sval hL _ fun y J hJ => ?_
    rw [sval_of_heq D F (Nat.mul_assoc k N' N) s₂ s₃ he rfl]
    by_cases hb : ∃ χ', β = star a • χ'
    · obtain ⟨χ', rfl⟩ := hb
      obtain ⟨u₂, -, -, r₂⟩ := h₂.1 χ'
      rw [(secRel_iff hL _ _ _ _ _ _ _ _ _ _).1 r₂ _ _ y J hJ,
        sval_eq_zero _ (h₁.2 χ' fun χ e => hβ χ (by rw [hst, e])), zero_mul]
    · exact sval_eq_zero _ (h₂.2 β fun χ e => hb ⟨χ, e⟩) _ _ _
end GlobalTheory
