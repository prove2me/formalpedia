-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FormFamilies.span_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:31:42.096205+00:00
-- url     : https://prove2.me/submissions/3582c4f9-0828-4b40-a49c-da364e9dd150

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_fb.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmallPointsCoordRatioBoundStatement
import Definitions.hex_74.hex_2a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MatchStatement
import Definitions.hex_de.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordRelationsHomogeneous
import Theorems.hex_80.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_FormFamilies_ringHom_aevalZ
import Theorems.hex_59.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_FormFamilies_exists_ratio_mem
import Theorems.hex_ff.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_FormFamilies_charZero_residue
import Theorems.hex_d5.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_FormFamilies_ratio_pt_mem
import Theorems.hex_2c.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_FormFamilies_coe_aeval_ratioA
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FormFamilies
open MvPolynomial
variable {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
  (y : (Σ k, J k) → Ω)
namespace GlobalTheory.CompanionTheory.Ar.FormFamilies
theorem _root_.solution [CharZero Ω] (k₀ : K) (hy : ∀ k, ∃ j, y ⟨k, j⟩ ≠ 0)
    (S : Set (MvPolynomial (J k₀) ℤ))
    (H : ∀ (L : Type) [Field L] [CharZero L] (z : (Σ k, J k) → L),
      z ∈ Small.ptsOver L (mCoordIdeal y) → ∃ f ∈ S, aeval (fun i => z ⟨k₀, i⟩) f ≠ 0)
    (i : J k₀) (hi : y ⟨k₀, i⟩ ≠ 0) :
    Ideal.span ((fun f => aeval (ratioA y k₀ i) f) '' S) = ⊤ := by
  by_contra hne
  obtain ⟨W, hAW, hsub⟩ := Ideal.image_subset_nonunits_valuationSubring _ hne
  have hinv : ∀ n : ℕ, n ≠ 0 → ((n : Ω))⁻¹ ∈ W := by
    intro n _
    have h1 : ((n : Ω))⁻¹ ∈ chartSub y k₀ i := by
      have h2 := (Algebra.adjoin ℚ (Set.range (ratio y k₀ i))).algebraMap_mem ((n : ℚ)⁻¹)
      have h3 : ((n : Ω))⁻¹ ∈ Algebra.adjoin ℚ (Set.range (ratio y k₀ i)) := by simpa using h2
      exact h3
    exact hAW h1
  have hblock : ∀ k, ∃ c : J k, y ⟨k, c⟩ ≠ 0 ∧ ∀ j, y ⟨k, j⟩ / y ⟨k, c⟩ ∈ W :=
    fun k => exists_ratio_mem W _ (hy k)
  choose c0 hc0 hcW0 using hblock
  classical
  let c : ∀ k, J k := Function.update c0 k₀ i
  have hck : c k₀ = i := Function.update_self _ _ _
  have hc : ∀ k, y ⟨k, c k⟩ ≠ 0 := by
    intro k
    by_cases h : k = k₀
    · subst h
      rw [hck]
      exact hi
    · rw [show c k = c0 k from Function.update_of_ne h _ _]
      exact hc0 k
  have hcW : ∀ p : Σ k, J k, y p / y ⟨p.1, c p.1⟩ ∈ W := by
    rintro ⟨k, j⟩
    by_cases h : k = k₀
    · subst h
      simp only [hck]
      exact hAW (ratioA y k i j).2
    · simp only [show c k = c0 k from Function.update_of_ne h _ _]
      exact hcW0 k j
  haveI := charZero_residue W hinv
  obtain ⟨f, hfS, hf⟩ := H (IsLocalRing.ResidueField W) _ (ratio_pt_mem y W c hc hcW)
  apply hf
  have hnon : (aeval (ratio y k₀ i) f : Ω) ∈ W.nonunits := by
    have h1 := hsub ⟨aeval (ratioA y k₀ i) f, Ideal.subset_span ⟨f, hfS, rfl⟩, rfl⟩
    rwa [Subring.subtype_apply, coe_aeval_ratioA] at h1
  obtain ⟨hmem, hmax⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp hnon
  let w : J k₀ → W := fun j => ⟨y ⟨k₀, j⟩ / y ⟨k₀, c k₀⟩, hcW ⟨k₀, j⟩⟩
  have e1 : (aeval w f : W) = ⟨aeval (ratio y k₀ i) f, hmem⟩ := by
    apply Subtype.ext
    have h3 := ringHom_aevalZ W.subtype w f
    have h4 : (fun p => W.subtype (w p)) = ratio y k₀ i := by
      funext j
      simp [w, ratio, hck]
    rw [h4] at h3
    exact h3
  have e2 := ringHom_aevalZ (IsLocalRing.residue W) w f
  change aeval (fun i' => IsLocalRing.residue W (w i')) f = 0
  rw [← e2, e1]
  exact (IsLocalRing.residue_eq_zero_iff _).mpr hmax
end GlobalTheory.CompanionTheory.Ar.FormFamilies
