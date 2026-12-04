-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HodgeFr.frame_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:05:02.408069+00:00
-- url     : https://prove2.me/submissions/cf81280d-c840-4d3f-9d0a-a3c88262fcae

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_1f.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeLatticeComparisonStatement
import Definitions.hex_0f.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentPointCmEigenFrameStatement
import Definitions.hex_fb.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramLinearCombinationStatement
import Definitions.hex_6d.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeFormOfIsHodgeGram
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramPullbackIff
import Definitions.hex_48.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLatticeGenerator
import Definitions.hex_db.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GagaLineGeneratorEmbedding
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_43.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HolomorphicUniformizationTangentUnimodularRiemann
import Definitions.hex_04.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolUnifCompareIsogenyStatement
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_62.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeExteriorLatticeComparison
import Theorems.hex_ad.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeFr_val_of_comb
import Theorems.hex_bc.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeFr_tie_val
import Theorems.hex_b2.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeFr_exists_gram
import Theorems.hex_12.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeFr_gram_eq
import Theorems.hex_81.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeFr_frame_change
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_d5.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_HasDeg_unique
import Theorems.hex_81.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaC_ValAt_unique
import Theorems.hex_58.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_unique
import Theorems.hex_20.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Flat_SameVec_unique
import Theorems.hex_d1.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Flat_hodgeGram_iff_of_sabMap
import Theorems.hex_19.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isLB
import Theorems.hex_d2.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_unique
import Theorems.hex_ae.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_isTanAt
import Theorems.hex_96.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_unique
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_c8.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_ValAt_unique
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_CompanionTheory_Relay_hodge_gram_linear_combination
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_59.hex_62.Thm_GlobalTheory_T_hodge_gram_linear_combination
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_ce.hex_f0.Thm_GlobalTheory_alternating_map_sum_smul_eq_det_smul
import Theorems.hex_4e.hex_a7.Thm_PositivityTheory_HtPt_Mb_centre
import Theorems.hex_44.hex_51.Thm_PositivityTheory_Xgf_hodge_gram_linear_combination
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open MonoidalCategory CartesianMonoidalCategory MonObj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.HodgeFr
namespace GlobalTheory.CompanionTheory.Ar.Flat.HodgeFr
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
    {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {U : Set (Xo.XF c)}
    {Z : CptOver Y U} {S : Finset ℕ} {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type}
    {y : (Σ k, J k) → Ω} {𝔐 : HodgeCpt Y S y} {i : Z.Ω →+* Ω} {j : Z.V →+ 𝔐.Li} (ht : CptIn.IsTie Z 𝔐 i j)
    {z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X} (hc : genPt 𝔐.ξ ⤳ centre z) {y₀ : Sp ℂ ⟶ Xo.XF c}
    (hz : z ≫ 𝔐.f = y₀ ≫ Y.j) (h : genPt (Z.ξ₀ ≫ Y.j) ⤳ 𝔐.f (centre z)) {L : Lat (Z.ξ₀ ≫ Y.j) Z.V} {V : Lat 𝔐.ξ 𝔐.Li} {n : ℕ}
    {b : Fin n → Z.V} (hb : L.IsFrameAt b ⟨𝔐.f (centre z), h⟩)
    (hV : V ⟨centre z, hc⟩ = L.pull 𝔐.ξ 𝔐.f j ⟨centre z, hc⟩) {v : Vecs y₀ n} (hv : Rep.IsValFam Z y₀ b v)
    (htan : ∀ k, IsTanAt Xo.univ.t.G (under y₀) (v k)) {bp : Fin n → 𝔐.Li} (hbp : V.IsFrameAt bp ⟨centre z, hc⟩)
    {Γ : Matrix (Fin n) (Fin n) ℂ} (hΓ : 𝔐.M.GramAt 𝔐.t.PP.L z bp Γ) :
    ∃ (d : Ω) (r : ℂ) (Γ₀ : Matrix (Fin n) (Fin n) ℂ), r ≠ 0 ∧ ValAt 𝔐.ξ z d r ∧
      exteriorPower.ιMulti Ω n (fun k => j (b k)) = d • exteriorPower.ιMulti Ω n bp ∧
      IsHodgeGram Xo.univ.t.G Xo.univ.t.PP.L (under y₀) v Γ₀ ∧ ‖Γ₀.det‖ = ‖r‖ ^ 2 * ‖Γ.det‖ := by
  have hξ := 𝔐.tie.gen
  obtain ⟨T, T', hTT, hT, hT'⟩ := frame_change _ _ _ _ _ _ 𝔐.f i _ _ j L V ⟨centre z, hc⟩ h n b bp ht.1 hξ ht.2.2.1 hb hV hbp
  set gm := genMap 𝔐.ξ ⟨centre z, hc⟩ with hgm
  let ρ : 𝔐.X.presheaf.stalk (centre z) →+* ℂ := (Scheme.stalkClosedPointTo z).hom
  obtain ⟨vb, hvb, hIP⟩ := hΓ

  have hw : ∀ a, ∃ w, 𝔐.M.ValAt z (j (b a)) w := fun a => by
    obtain ⟨w, h1, -⟩ := val_of_comb 𝔐.M hc bp vb hvb (T a)
    exact ⟨w, (hT a).symm ▸ h1⟩
  choose w hw using hw
  have hcomb : ∀ k, IsComb (fun a => ρ (T' k a)) w (vb k) := fun k => by
    obtain ⟨w', h1, h2⟩ := val_of_comb 𝔐.M hc (fun a => j (b a)) w hw (T' k)
    rw [← hT' k] at h1
    rwa [LieModel.ValAt.unique hξ (hvb k) h1]
  have htan' : ∀ k, IsTanAt 𝔐.t.G z (vb k) := fun k => (hvb k).isTanAt

  obtain ⟨Γ₀, hΓ₀⟩ := exists_gram E H _ Xo.univ.t Xo.univ.proper Xo.univ.ample Xo.univ.ktriv (under y₀) n v htan
  have hfam : ∀ a, ∃ (u : epsAt y₀ ⟶ Y.oF.t.G) (v' : epsAt (y₀ ≫ Y.j) ⟶ Y.t.G),
      (u.left ≫ Y.m0.toSABMap.φ = (v a).left) ∧ u.left ≫ Y.m.φ = v'.left ∧ (w a).left ≫ 𝔐.m.φ = v'.left := by
    intro a
    obtain ⟨v', h1, u, hu1, hu2, hu3⟩ := hv a
    exact ⟨Over.homMk u hu1, v', hu2, hu3, tie_val ht hz.symm h1 (hw a)⟩
  choose u v' hu1 hu2 hu3 using hfam
  have hG1 : IsHodgeGram Y.oF.t.G Y.oF.t.PP.L y₀ u Γ₀ :=
    (hodgeGram_iff_of_sabMap E H _ _ _ _ _ Y.m0.toSABMap y₀ (under y₀) n u v Γ₀ rfl hu1).2 hΓ₀
  have hG2 : IsHodgeGram Y.t.G Y.t.PP.L (y₀ ≫ Y.j) v' Γ₀ :=
    (hodgeGram_iff_of_sabMap E H _ _ _ _ _ Y.m y₀ (y₀ ≫ Y.j) n u v' Γ₀ rfl hu2).1 hG1
  have hG3 : IsHodgeGram 𝔐.t.G 𝔐.t.PP.L z w Γ₀ :=
    (hodgeGram_iff_of_sabMap E H _ _ _ _ _ 𝔐.m z (y₀ ≫ Y.j) n w v' Γ₀ hz.symm hu3).2 hG2
  let A : Matrix (Fin n) (Fin n) ℂ := ρ.mapMatrix T'
  have hG4 : IsHodgeGram 𝔐.t.G 𝔐.t.PP.L z vb (A * Γ₀ * A.conjTranspose) :=
    GlobalTheory.T.hodge_gram_linear_combination _ _ _ z n n w vb Γ₀ A (fun k => (hw k).isTanAt) hG3 hcomb
  have hEq : Γ = (A * Γ₀ * A.conjTranspose).transpose :=
    gram_eq _ _ _ z n vb _ Γ 𝔐.t.PP.isLB htan' hG4 hIP
  have hdet : T.det * T'.det = 1 := by rw [← Matrix.det_mul, hTT, Matrix.det_one]
  have hAd : A.det = ρ T'.det := (RingHom.map_det ρ T').symm
  have hr1 : ρ T.det * A.det = 1 := by rw [hAd, ← map_mul, hdet, map_one]
  have hr0 : ρ T.det ≠ 0 := left_ne_zero_of_mul_eq_one hr1
  refine ⟨gm T.det, ρ T.det, Γ₀, hr0, ⟨hc, T.det, rfl, rfl⟩, ?_, hΓ₀, ?_⟩
  · have e := GlobalTheory.alternating_map_sum_smul_eq_det_smul (exteriorPower.ιMulti Ω n (M := 𝔐.Li)) (gm.mapMatrix T) bp
    have e2 : (fun k => j (b k)) = fun a => ∑ k, (gm.mapMatrix T) a k • bp k := funext hT
    rw [e2, e, RingHom.map_det]
  · have hn : ‖Γ.det‖ = ‖A.det‖ ^ 2 * ‖Γ₀.det‖ := by
      rw [hEq, Matrix.det_transpose, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_mul, norm_star]
      ring
    have hn1 : ‖ρ T.det‖ * ‖A.det‖ = 1 := by rw [← norm_mul, hr1, norm_one]
    rw [hn, ← _root_.mul_assoc, ← mul_pow, hn1, one_pow, _root_.one_mul]
end GlobalTheory.CompanionTheory.Ar.Flat.HodgeFr
