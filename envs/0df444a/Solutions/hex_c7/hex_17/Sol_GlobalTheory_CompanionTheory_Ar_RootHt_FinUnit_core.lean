-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.FinUnit.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:32:34.762305+00:00
-- url     : https://prove2.me/submissions/0a58bc83-dc7d-418c-85b4-7480ce9a36d5

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_da.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValues
import Definitions.hex_54.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordValuationBoundLocal
import Definitions.hex_5d.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundCharZero
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_52.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TensorLatticeCoordDegree
import Theorems.hex_76.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinUnit_local_sizes
import Theorems.hex_10.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinUnit_centre_local
import Theorems.hex_2b.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinUnit_div_mem_of_span_eq
import Theorems.hex_33.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinUnit_detLat_isGenAt
import Theorems.hex_c5.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinUnit_valAt_det
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_a6.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_Flag_tens_gen
import Theorems.hex_02.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_valAt_base
import Theorems.hex_8a.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_valAt_unique
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ad.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinLocal_val_gen_ratio
import Theorems.hex_71.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinLocal_val_mul
import Theorems.hex_7e.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinLocal_val_of_mem
import Theorems.hex_d4.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_bestChart_finite
import Theorems.hex_1f.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_valAt_one
import Theorems.hex_89.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_valAt_prod
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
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
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.FinUnit
namespace GlobalTheory.CompanionTheory.Ar.RootHt.FinUnit
theorem _root_.solution (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X) (K : Type) [Fintype K] (J : K → Type)
    [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (Ψ : Type) [Fintype Ψ] (Ei : Type) [AddCommGroup Ei] [Module Ω Ei]
    (Vl : Ψ → Lat ξ Ei) (m : ℕ) (s : Ψ → Fin m → Ei) (a : K → ℤ) (e₀ : Ω) (hall : ∀ q : X, genPt ξ ⤳ q)
    (hT : CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩)) (hs : ∀ τ, LinearIndependent Ω (s τ))
    (hdeg : (Lat.tens (fun τ => detLat (Vl τ) (s τ)) (fun _ => -1)).IsDegOn Set.univ y a e₀)
    (L : Type) [Field L] [NumberField L] (w : (Σ k, J k) → L) (z : Sp (𝓞 L) ⟶ X) (c₀ : (k : K) → J k) (g : L)
    (v : FinitePlace L) (b' : Ψ → Fin m → Ei) (T' : Ψ → Matrix (Fin m) (Fin m) Ω)
    (T : Ψ → Matrix (Fin m) (Fin m) L)
    (hC : CoordsAt ξ y (spMap (algebraMap (𝓞 L) L) ≫ z) w) (hw0 : ∀ k, w ⟨k, c₀ k⟩ ≠ 0)
    (hg : ValAt ξ (spMap (algebraMap (𝓞 L) L) ≫ z) (e₀ * chartMono y c₀ a)⁻¹ g)
    (hfr : ∀ τ, (Vl τ).IsFrameAt (b' τ) ⟨z (primeOf v), hall _⟩)
    (hb : ∀ τ k, b' τ k = ∑ k', T' τ k' k • s τ k')
    (hval : ∀ τ i j, ValAt ξ (spMap (algebraMap (𝓞 L) L) ≫ z) (T' τ i j) (T τ i j))
    (hdet : ∀ τ, (T τ).det ≠ 0)
    (A : Type) [CommRing A] [IsLocalRing A] [Algebra (𝓞 L) A] [IsLocalization.AtPrime A (primeOf v).asIdeal]
    [Algebra A L] [IsScalarTower (𝓞 L) A L] :
    (∏ τ, v (T τ).det) * GlobalTheory.CompanionTheory.Ar.RootHt.locRatio a w c₀ v = v g := by
  classical
  have hξ := hT.gen
  have he₀ : e₀ ≠ 0 := hdeg.1
  obtain ⟨hA₁, hA₂⟩ := local_sizes v A
  set zL : Sp L ⟶ X := spMap (algebraMap (𝓞 L) L) ≫ z with hzLdef
  set zA : Sp A ⟶ X := spMap (algebraMap (𝓞 L) A) ≫ z with hzA
  have hzL : zL = spMap (algebraMap A L) ≫ zA := by
    rw [hzLdef, hzA, ← Category.assoc, IsScalarTower.algebraMap_eq (𝓞 L) A L]
    simp only [spMap, CommRingCat.ofHom_comp, Spec.map_comp]
  obtain ⟨ch, h, hcne, hmax, hin⟩ := GlobalTheory.CompanionTheory.Ar.RootHt.bestChart_finite X Ω ξ K J y L w v A zA hall hT hA₁ hA₂
    (hzL ▸ hC)
  have hL : genPt ξ ⤳ centre zL := hall _
  have hP : (⟨z (primeOf v), hall _⟩ : Cpt ξ) = ⟨centre zA, h⟩ := Subtype.ext (centre_local v z A).symm
  have hfr' : ∀ τ, (Vl τ).IsFrameAt (b' τ) ⟨centre zA, h⟩ := fun τ => hP ▸ hfr τ

  have hdv : ∀ τ, ValAt ξ zL (T' τ).det (T τ).det := fun τ => valAt_det hL (hval τ)
  have hdet' : ∀ τ, (T' τ).det ≠ 0 := fun τ h0 => hdet τ <| by
    have h1 := hdv τ
    rw [h0] at h1
    exact LieTangent.valAt_unique hξ h1 ⟨hL, 0, map_zero _, map_zero _⟩
  have hgen : ∀ τ, (detLat (Vl τ) (s τ)).IsGenAt ⟨centre zA, h⟩ (T' τ).det := fun τ =>
    detLat_isGenAt (Vl τ) (hs τ) (hfr' τ) (hb τ) (hdet' τ)
  have htg := Flag.tens_gen (fun τ => detLat (Vl τ) (s τ)) (fun _ => -1) ⟨centre zA, h⟩ _ hgen

  have hdg := hdeg.2 ⟨centre zA, h⟩ trivial ch hin
  rw [htg.2] at hdg
  set D : Ω := ∏ τ, (T' τ).det with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ => hdet' τ
  have ht : (∏ τ, (T' τ).det ^ (-1 : ℤ)) = D⁻¹ := by
    simp only [_root_.zpow_neg, zpow_one, hD, Finset.prod_inv_distrib]
  have hy : ∀ k, y ⟨k, ch k⟩ ≠ 0 := fun k => (hC.2 k (ch k) (isUnit_iff_ne_zero.2 (hcne k))).1
  have hy₀ : ∀ k, y ⟨k, c₀ k⟩ ≠ 0 := fun k => (hC.2 k (c₀ k) (isUnit_iff_ne_zero.2 (hw0 k))).1
  set G : Ω := GlobalTheory.CompanionTheory.Ar.RootHt.gen y a e₀ ch with hG
  have hG0 : G ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hy k)) he₀
  have hsp : Submodule.span (regAt ξ ⟨centre zA, h⟩) {D⁻¹} = Submodule.span (regAt ξ ⟨centre zA, h⟩) {G} := by
    rw [← ht]
    exact hdg
  obtain ⟨hε, hε'⟩ := div_mem_of_span_eq _ (inv_ne_zero hD0) hG0 hsp

  obtain ⟨r, hr⟩ := GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal.val_of_mem h hε
  obtain ⟨r', hr'⟩ := GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal.val_of_mem h hε'
  have hrr : r * r' = 1 := by
    have h1 := GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal.val_mul hr hr'
    have e : G / D⁻¹ * (D⁻¹ / G) = 1 := by field_simp
    rw [e] at h1
    exact LieTangent.valAt_unique hξ h1 (GlobalTheory.CompanionTheory.Ar.RootHt.valAt_one h)
  have hvr : v (algebraMap A L r) = 1 := by
    have h1 : v (algebraMap A L r) * v (algebraMap A L r') = 1 := by
      rw [← map_mul, ← map_mul, hrr, map_one, map_one]
    have h2 := hA₁ r
    have h3 := hA₁ r'
    nlinarith [apply_nonneg v (algebraMap A L r), apply_nonneg v (algebraMap A L r')]
  have hrL : ValAt ξ zL (G / D⁻¹) (algebraMap A L r) := by
    rw [hzL]; exact LieTangent.valAt_base hξ (algebraMap A L) hr

  have hτ := GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal.val_gen_ratio hC hL a he₀ ch c₀ hcne hw0
  have hm₀ : chartMono y c₀ a ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hy₀ k)
  have hgen₀ : GlobalTheory.CompanionTheory.Ar.RootHt.gen y a e₀ c₀ = e₀ * chartMono y c₀ a := _root_.mul_comm _ _
  have hid : G / D⁻¹ * (e₀ * chartMono y c₀ a)⁻¹ = D * (G / GlobalTheory.CompanionTheory.Ar.RootHt.gen y a e₀ c₀) := by
    rw [hgen₀]
    field_simp
  have hl := GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal.val_mul hrL hg
  have hr₂ := GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal.val_mul
    (GlobalTheory.CompanionTheory.Ar.RootHt.valAt_prod hL Finset.univ _ _ hdv) hτ
  rw [hid] at hl
  have hv := LieTangent.valAt_unique hξ hl hr₂
  have hn := congrArg v hv
  rw [map_mul, hvr, _root_.one_mul, map_mul, map_prod] at hn
  rw [hn]
  congr 1
  rw [map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hsup : (⨆ i, v (w ⟨k, i⟩)) = v (w ⟨k, ch k⟩) :=
    le_antisymm (by haveI : Nonempty (J k) := ⟨ch k⟩; exact ciSup_le (hmax k))
      (le_ciSup (f := fun i => v (w ⟨k, i⟩)) (Set.finite_range _).bddAbove (ch k))
  rw [map_zpow₀, map_div₀, hsup]
end GlobalTheory.CompanionTheory.Ar.RootHt.FinUnit
