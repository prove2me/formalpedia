-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.RepAt.exists_form_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:01:44.154018+00:00
-- url     : https://prove2.me/submissions/72a6b486-6383-4f84-8a09-0a9a82d12353

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_fa.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumFundCoMulSumIic
import Definitions.hex_50.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentres
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_fe.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCoordField
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicElementHomogRelation
import Definitions.hex_e1.hex_57.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginDegreeCount
import Theorems.hex_3c.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Small_RepAt_valAt_add
import Theorems.hex_ee.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_Small_RepAt_valAt_intCast
import Theorems.hex_da.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_Small_RepAt_valAt_prod
import Theorems.hex_54.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_Small_RepAt_form_C
import Theorems.hex_0d.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Small_RepAt_form_mono
import Theorems.hex_bd.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Small_RepAt_aeval_mono
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_a4.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_form_add
import Theorems.hex_e9.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_form_mul
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Small.Fund
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.RepAt
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar.AlgPoly
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {z : Spec (CommRingCat.of ℂ) ⟶ X} {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
  {y : (Σ k, J k) → Ω} {w : (Σ k, J k) → ℂ}
namespace GlobalTheory.CompanionTheory.Ar.Small.RepAt
theorem _root_.solution (hz : genPt ξ ⤳ centre z) (hw : CoordsAt ξ y z w) (c : ∀ k, J k)
    (hc : ∀ k, IsUnit (w ⟨k, c k⟩)) {b : Ω}
    (hb : b ∈ Algebra.adjoin ℤ (Set.range fun c' : ∀ k, J k => (∏ k, y ⟨k, c' k⟩) / ∏ k, y ⟨k, c k⟩)) :
    ∃ (r : ℂ) (d : ℕ) (F : MRing J), ValAt ξ z b r ∧ IsMultiHomog F (fun _ => d) ∧
      aeval y F = b * (∏ k, y ⟨k, c k⟩) ^ d ∧ aeval w F = r * (∏ k, w ⟨k, c k⟩) ^ d := by
  have hM : ∏ k, y ⟨k, c k⟩ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => (hw.2 k (c k) (hc k)).1
  induction hb using Algebra.adjoin_induction with
  | mem b hb =>
    obtain ⟨c', rfl⟩ := hb
    choose r hr hr' using fun k => (hw.2 k (c k) (hc k)).2 (c' k)
    refine ⟨∏ k, r k, 1, mono c' fun _ => 1, ?_, form_mono c' _, ?_, ?_⟩
    · show ValAt ξ z ((∏ k, y ⟨k, c' k⟩) / ∏ k, y ⟨k, c k⟩) _
      rw [← Finset.prod_div_distrib]
      exact valAt_prod hz _ hr
    · rw [aeval_mono, pow_one]
      simp only [pow_one]
      exact (div_mul_cancel₀ _ hM).symm
    · rw [aeval_mono, pow_one, ← Finset.prod_mul_distrib]
      simp only [pow_one]
      exact Finset.prod_congr rfl fun k _ => hr' k
  | algebraMap n =>
    refine ⟨(n : ℂ), 0, C n, ?_, form_C n, ?_, ?_⟩
    · rw [eq_intCast]
      exact valAt_intCast hz n
    · simp
    · simp
  | add a b _ _ ha hb =>
    obtain ⟨r₁, d₁, F₁, v₁, f₁, y₁, w₁⟩ := ha
    obtain ⟨r₂, d₂, F₂, v₂, f₂, y₂, w₂⟩ := hb
    have e₂ : (fun _ : K => d₂) + (fun _ : K => d₁) = fun _ : K => d₁ + d₂ := by
      funext k
      simp [add_comm]
    refine ⟨r₁ + r₂, d₁ + d₂, F₁ * mono c (fun _ => d₂) + F₂ * mono c (fun _ => d₁), valAt_add v₁ v₂,
      form_add (form_mul f₁ (form_mono c _)) ?_, ?_, ?_⟩
    · rw [← e₂]
      exact form_mul f₂ (form_mono c _)
    · simp only [map_add, map_mul, y₁, y₂, aeval_mono, Finset.prod_pow]
      ring
    · simp only [map_add, map_mul, w₁, w₂, aeval_mono, Finset.prod_pow]
      ring
  | mul a b _ _ ha hb =>
    obtain ⟨r₁, d₁, F₁, v₁, f₁, y₁, w₁⟩ := ha
    obtain ⟨r₂, d₂, F₂, v₂, f₂, y₂, w₂⟩ := hb
    refine ⟨r₁ * r₂, d₁ + d₂, F₁ * F₂, CxVal.mul v₁ v₂, form_mul f₁ f₂, ?_, ?_⟩
    · simp only [map_mul, y₁, y₂]
      ring
    · simp only [map_mul, w₁, w₂]
      ring
end GlobalTheory.CompanionTheory.Ar.Small.RepAt
