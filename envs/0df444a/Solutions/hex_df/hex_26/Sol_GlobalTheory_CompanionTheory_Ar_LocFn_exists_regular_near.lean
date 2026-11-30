-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFn.exists_regular_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:06:27.844133+00:00
-- url     : https://prove2.me/submissions/0a7ee137-4b5e-421d-95a8-d7bba1ff2db5

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_d4.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointVectors
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_bc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStableEigenTangentsStatement
import Definitions.hex_6e.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExteriorCoeffRatioRegularStatement
import Definitions.hex_17.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenTangentsPullbackStatement
import Definitions.hex_9a.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFramesInvertibleChangeStatement
import Definitions.hex_87.hex_28.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentVectorsSpreadFromStalkStatement
import Definitions.hex_36.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenAtComponentStalkStatement
import Definitions.hex_66.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointMultiplicityCompatStatement
import Definitions.hex_07.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalPointSpecializesComponentStatement
import Definitions.hex_8d.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameFunctionExteriorValueStatement
import Definitions.hex_e1.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatModelTorusRing
import Theorems.hex_74.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_exists_localData
import Theorems.hex_63.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_spMap_field_pt
import Theorems.hex_e7.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_spMap_local_pt
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_f0.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FlatOnModel_exists_gen
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_75.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Transfer_tanEquiv_apply
import Theorems.hex_dd.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_eq_zPt
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_da.hex_b3.Thm_GlobalTheory_FreeQuotient_coe_toInvariantsTensor
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_31.hex_9c.Thm_GlobalTheory_T_frame_function_exterior_value
import Theorems.hex_85.hex_7b.Thm_GlobalTheory_T_frame_point_multiplicity_compat
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_47.hex_a1.Thm_PositivityTheory_HtPt_Ml_spMap_field_pt
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.Ar.LocFn.Transfer.tanEquiv_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FreeQuotient.coe_toInvariantsTensor
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
namespace GlobalTheory.CompanionTheory.Ar.LocFn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (U : Set (Xo.XF c)) (τ : E →+* ℂ) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (Z : CptOver Y U) (φ : FrameFn Xo c), τ (H.rt : E) = H.rt0 → IsClopen U → IsLineFn U τ φ → FlatOnModel Z τ φ → ∀ (p : Formalism.L2.Pj.TRing c.F) (z : Formalism.L2.Pj.FrPt Xo c p.R) (k : Type) [Field k] (ψ₀ : p.R →+* k) (y₀ : Sp k ⟶ Xo.XF c), under y₀ = spMap ψ₀ ≫ z.x → y₀ ≫ pullback.snd _ _ = spMap (ψ₀.comp (algebraMap c.F p.R)) → Set.range y₀ ⊆ U → ∃ g a : p.R, ψ₀ g ≠ 0 ∧ ∀ (F : Type) [Field F] (ψ : p.R →+* F) (y : Sp F ⟶ Xo.XF c), under y = spMap ψ ≫ z.x → y ≫ pullback.snd _ _ = spMap (ψ.comp (algebraMap c.F p.R)) → ψ g ≠ 0 → Set.range y ⊆ U ∧ ∀ (v : Vecs y D.p) (w : Vecs y D.q) (hp : D.mult τ = D.p) (hq : D.mult (ComplexEmbedding.conjugate τ) = D.q), (∀ i, (v i).left = spMap (Formalism.L2.Pj.dualMap ψ) ≫ z.u τ (i.cast hp.symm)) → (∀ j, (w j).left = spMap (Formalism.L2.Pj.dualMap ψ) ≫ z.u (ComplexEmbedding.conjugate τ) (j.cast hq.symm)) → ψ a = ψ g * φ F y v w := by
  intro E _ _ _ H D l Xo c U τ O _ β Y Z φ hτ hU hL hF p z k _ ψ₀ y₀ hy₁ hy₂ hy₃
  classical
  let q : Ideal p.R := RingHom.ker ψ₀
  haveI hqp : q.IsPrime := RingHom.ker_isPrime ψ₀
  have hy₀ : y₀ = spMap ψ₀ ≫ zPt z := eq_zPt z ψ₀ y₀ hy₁ hy₂
  have hmemU : zPt z (⟨q, hqp⟩ : PrimeSpectrum p.R) ∈ U := by
    obtain ⟨t⟩ : Nonempty (Sp k) := ⟨IsLocalRing.closedPoint k⟩
    have h := hy₃ ⟨t, rfl⟩
    rw [hy₀, Scheme.Hom.comp_apply, spMap_field_pt] at h
    exact h
  have hcen : centre (spMap (algebraMap p.R (Localization.AtPrime q)) ≫ zPt z) ∈ U := by
    have key : ∀ t : Sp (Localization.AtPrime q), (spMap (algebraMap p.R (Localization.AtPrime q)) ≫ zPt z) t =
        zPt z ((spMap (algebraMap p.R (Localization.AtPrime q))) t) := fun t => by rw [Scheme.Hom.comp_apply]
    have e : centre (spMap (algebraMap p.R (Localization.AtPrime q)) ≫ zPt z) = zPt z (⟨q, hqp⟩ : PrimeSpectrum p.R) :=
      (key _).trans (congrArg (zPt z) (spMap_local_pt q))
    rw [e]
    exact hmemU
  have hWo : IsOpen ((zPt z) ⁻¹' U : Set (PrimeSpectrum p.R)) := hU.isOpen.preimage (zPt z).continuous
  obtain ⟨_, ⟨gU, rfl⟩, hgU, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show (⟨q, hqp⟩ : PrimeSpectrum p.R) ∈ ((zPt z) ⁻¹' U : Set (PrimeSpectrum p.R)) from hmemU) hWo
  have hgU0 : ψ₀ gU ≠ 0 := hgU
  have hrange : ∀ (F : Type) [Field F] (ψ : p.R →+* F) (y : Sp F ⟶ Xo.XF c), under y = spMap ψ ≫ z.x →
      y ≫ pullback.snd _ _ = spMap (ψ.comp (algebraMap c.F p.R)) → ψ gU ≠ 0 → Set.range y ⊆ U := by
    rintro F _ ψ y h1 h2 hg _ ⟨t, rfl⟩
    rw [eq_zPt z ψ y h1 h2, Scheme.Hom.comp_apply, spMap_field_pt]
    exact hsub (show (⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩ : PrimeSpectrum p.R) ∈ PrimeSpectrum.basicOpen gU from hg)
  by_cases hpq : D.mult τ = D.p ∧ D.mult (ComplexEmbedding.conjugate τ) = D.q
  swap
  · exact ⟨gU, 0, hgU0, fun F _ ψ y h1 h2 hg => ⟨hrange F ψ y h1 h2 hg, fun v w hp hq => (hpq ⟨hp, hq⟩).elim⟩⟩
  obtain ⟨hp, hq⟩ := hpq
  obtain ⟨a, b, hgen, hrep⟩ := hF.exists_gen
  obtain ⟨R, _, x, _, θ, φ₂, e₁, e₂, f, b₁, b₂, α, κ, C₁, C₂, hθ, hφ₂, ha, hb, hf, ht₁, ht₂, hb₁, hb₂, hu₁, hu₂,
    hc₁, hc₂⟩ := exists_localData E H D l Xo c U τ O β Y Z a b p.R z q hp hq hgen hcen
  obtain ⟨g, θ', C₁', C₂', hgq, hθ', hu₁', hu₂', hc₁', hc₂'⟩ := GlobalTheory.T.frame_point_multiplicity_compat E H D l Xo c O β Y p.R z q R x θ τ _ _ _
    hp hq e₁ e₂ C₁ C₂ hθ ht₁ ht₂ hu₁ hu₂ hc₁ hc₂
  have FS := GlobalTheory.T.frame_function_exterior_value E H D l Xo c U τ O β Y Z φ a b p.R z hp hq R x φ₂ e₁ e₂ f b₁ b₂ α κ
    (Localization.Away g) θ' C₁' C₂' hL hrep hφ₂ ha hb hf ht₁ ht₂ hb₁ hb₂ hθ' hu₁' hu₂' hc₁' hc₂'
  obtain ⟨m, a₀, hm⟩ := IsLocalization.Away.surj g (θ' f * C₁'.det * ((hu₂'.unit⁻¹ : (Localization.Away g)ˣ) : Localization.Away g))
  have hg0 : ψ₀ g ≠ 0 := hgq
  refine ⟨g ^ (m + 1) * gU, a₀ * g * gU, ?_, ?_⟩
  · rw [map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ hg0) hgU0
  intro F _ ψ y h1 h2 hg
  rw [map_mul, map_pow] at hg
  have hg1 : ψ g ≠ 0 := fun h => hg (by rw [h]; simp)
  have hg2 : ψ gU ≠ 0 := right_ne_zero_of_mul hg
  have hr := hrange F ψ y h1 h2 hg2
  refine ⟨hr, fun v w hp' hq' hv hw => ?_⟩
  let ψ' : Localization.Away g →+* F := IsLocalization.Away.lift g (isUnit_iff_ne_zero.2 hg1)
  have hψ : ψ'.comp (algebraMap p.R (Localization.Away g)) = ψ := IsLocalization.Away.lift_comp g _
  have hy : y = spMap ψ' ≫ spMap (algebraMap p.R (Localization.Away g)) ≫ zPt z := by
    rw [eq_zPt z ψ y h1 h2, ← Category.assoc]
    congr 1
    conv_lhs => rw [← hψ]
    simp only [spMap, ← Spec.map_comp]
    rfl
  have X := FS F ψ' y hy hr v w (by rw [hψ]; exact hv) (by rw [hψ]; exact hw)
  have hψa : ∀ s, ψ' (algebraMap p.R (Localization.Away g) s) = ψ s := fun s => RingHom.congr_fun hψ s
  have hinv : ψ' C₂'.det * ψ' ((hu₂'.unit⁻¹ : (Localization.Away g)ˣ) : Localization.Away g) = 1 := by
    rw [← map_mul, IsUnit.mul_val_inv, map_one]
  have h3 := congrArg ψ' hm
  simp only [map_mul, map_pow, hψa] at h3
  have hφ : φ F y v w = ψ' (θ' f) * ψ' C₁'.det * ψ' ((hu₂'.unit⁻¹ : (Localization.Away g)ˣ) : Localization.Away g) := by
    calc φ F y v w = φ F y v w * (ψ' C₂'.det * ψ' ((hu₂'.unit⁻¹ : (Localization.Away g)ˣ) : Localization.Away g)) := by
          rw [hinv, mul_one]
      _ = _ := by rw [← mul_assoc, X]
  rw [hφ, map_mul, map_mul, map_mul, map_pow, ← h3]
  ring
end GlobalTheory.CompanionTheory.Ar.LocFn
