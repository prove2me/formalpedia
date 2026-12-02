-- Prove2me | solution 1 for GlobalTheory.SW.DblLin.hD_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:25:50.267239+00:00
-- url     : https://prove2.me/submissions/783d1a8f-0e64-43d0-ac75-648fe4ec6b1d

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_41.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConjKappa
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SummableNormSiegelThetaSeriesTerms
import Definitions.hex_07.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpecStatement
import Definitions.hex_0d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianHeisenbergOperatorLawsStatement
import Definitions.hex_b1.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaSummableAndDeterminesTestFnStatement
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_13.hex_17.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ConjugateConjugate
import Definitions.hex_c0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenberg
import Theorems.hex_4f.hex_c1.Thm_GlobalTheory_SW_DblLin_hD_sub_conj
import Theorems.hex_e8.hex_02.Thm_GlobalTheory_SW_DblLin_lin_eq_zero
import Theorems.hex_b6.hex_74.Thm_GlobalTheory_SW_DblLin_cz_per
import Theorems.hex_7a.hex_f3.Thm_GlobalTheory_SW_DblLin_trace_pair
import Theorems.hex_f2.hex_69.Thm_GlobalTheory_SW_DblLin_trace_bv
import Theorems.hex_95.hex_9a.Thm_GlobalTheory_SW_EF_crd
import Theorems.hex_5e.hex_a5.Thm_GlobalTheory_SW_crd_add
import Theorems.hex_b5.hex_87.Thm_GlobalTheory_SW_crd_smul
import Theorems.hex_e8.hex_04.Thm_GlobalTheory_SW_dblZ_mem_Hn
import Theorems.hex_4a.hex_03.Thm_GlobalTheory_ThFr_im_hermForm_Hm
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblLin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)
namespace GlobalTheory.SW.DblLin
theorem _root_.solution (hs : IsSympl X bas) {x₁ x₂ : Frame X.Ψ r} (h₁ : x₁ ∈ X.dom) (h₂ : x₂ ∈ X.dom)
    (y₁ y₂ : Fin r → E) (p : (Fin g → ℂ) × (Fin g → ℂ)) :
    ∑ τ, hD (imH (dblZ X x₁ x₂ τ))⁻¹ (cz X idx x₁ x₂ τ p) (cz' X idx x₁ x₂ τ p)
      (cz X idx x₁ x₂ τ (per X x₁ y₁ ∘ idx, star (per X x₂ y₂ ∘ idx)))
      (cz' X idx x₁ x₂ τ (per X x₁ y₁ ∘ idx, star (per X x₂ y₂ ∘ idx))) =
    hermForm (Hm X bas idx x₁) p.1 (per X x₁ y₁ ∘ idx) +
      hermForm (Hm X bas idx x₂) (per X x₂ y₂ ∘ idx) (star p.2) := by
  have hZ := (dblZ_mem_Hn E r X x₁ h₁ x₂ h₂).2.1
  let L : ((Fin g → ℂ) × (Fin g → ℂ)) →ₗ[ℂ] ℂ :=
    { toFun := fun p => ∑ τ, hD (imH (dblZ X x₁ x₂ τ))⁻¹ (cz X idx x₁ x₂ τ p) (cz' X idx x₁ x₂ τ p)
        (cz X idx x₁ x₂ τ (per X x₁ y₁ ∘ idx, star (per X x₂ y₂ ∘ idx)))
        (cz' X idx x₁ x₂ τ (per X x₁ y₁ ∘ idx, star (per X x₂ y₂ ∘ idx))) -
        (hermForm (Hm X bas idx x₁) p.1 (per X x₁ y₁ ∘ idx) +
          hermForm (Hm X bas idx x₂) (per X x₂ y₂ ∘ idx) (star p.2))
      map_add' := fun p q => by
        simp only [hD, hermForm, map_add, star_star, Prod.fst_add, Prod.snd_add, mulVec_add,
          dotProduct_add, add_dotProduct, Finset.sum_add_distrib]
        ring
      map_smul' := fun c p => by
        simp only [hD, hermForm, map_smul, star_star, Prod.smul_fst, Prod.smul_snd, mulVec_smul,
          dotProduct_smul, smul_dotProduct, smul_eq_mul, RingHom.id_apply, ← mul_add,
          ← Finset.mul_sum, mul_sub] }
  have hL := lin_eq_zero idx hs h₁ h₂ L fun a₁ a₂ => by
    have e := Finset.sum_congr (s₁ := Finset.univ) rfl fun (τ : X.Ψ) _ =>
      hD_sub_conj _ _ (hZ τ).inv.isHermitian (nonsing_inv_mul _ (hZ τ).det_pos.ne'.isUnit)
        (Data.emb τ.1 (y₁ - y₂)) (Data.emb τ.1 (bv X y₁ y₂))
        (Data.emb τ.1 (a₁ - a₂)) (Data.emb τ.1 (bv X a₁ a₂))
    rw [Finset.sum_sub_distrib, ← map_sum, sub_conj, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← trace_pair, ← trace_pair, trace_bv, trace_bv] at e
    have e2 : -(1 / 2) * EF X (y₁ + y₂) (a₁ - a₂) - -(1 / 2) * EF X (a₁ + a₂) (y₁ - y₂) =
        EF X a₁ y₁ + EF X y₂ a₂ := by
      have hn (v) : crd X bas (-v) = -crd X bas v := by
        simpa using crd_smul hs (-1) v
      simp only [EF_crd hs, sub_eq_add_neg, crd_add hs, hn, Pi.add_apply, Pi.neg_apply,
        ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [← Rat.cast_sub, e2] at e
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, star_star, sub_im, add_im,
      im_hermForm_Hm idx hs h₁, im_hermForm_Hm idx hs h₂, (cz_per idx hs h₁ h₂ _ _ _).1,
      (cz_per idx hs h₁ h₂ _ _ _).2]
    generalize (Finset.sum _ _ : ℂ).im = S at e ⊢
    have e3 := congrArg Complex.im e
    simp at e3
    linarith
  exact sub_eq_zero.1 (LinearMap.congr_fun hL p)
end GlobalTheory.SW.DblLin
