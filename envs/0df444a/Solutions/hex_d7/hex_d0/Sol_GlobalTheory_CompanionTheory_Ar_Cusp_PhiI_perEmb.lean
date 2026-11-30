-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.PhiI.perEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:17:45.356235+00:00
-- url     : https://prove2.me/submissions/4948bc13-b7df-4807-a943-59deedcb4d90

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_ad.hex_19.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicFamilySmoothEntriesStatement
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_cb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlurisubharmonicLocal
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
import Definitions.hex_b9.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenComponentPolynomialInActionStatement
import Definitions.hex_8c.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicQuotientStructureStatement
import Definitions.hex_14.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicLocalQuotientMapStatement
import Definitions.hex_88.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_QuotientFamilyEigenFrameStatement
import Definitions.hex_42.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicSpanCoefficientsStatement
import Definitions.hex_53.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsExtendLinearIndependentOfSpanStatement
import Definitions.hex_69.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramDetPosIffLinearIndependentStatement
import Definitions.hex_e3.hex_50.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetCuspFramePlurisubharmonic
import Theorems.hex_e9.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PhiI_hol_apply
import Theorems.hex_23.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PhiI_hol_eig
import Theorems.hex_97.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PhiI_isHolFam_mono
import Theorems.hex_8c.hex_40.Thm_GlobalTheory_CompanionTheory_Relay_holomorphic_family_smooth_entries
import Theorems.hex_8f.hex_87.Thm_GlobalTheory_CompanionTheory_Relay_isotropic_eigencomponent_conjugate_form
import Theorems.hex_ea.hex_dd.Thm_GlobalTheory_CompanionTheory_Relay_riemann_lattice_eigen_projection
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ae.hex_4e.Thm_GlobalTheory_T_exists_extend_linearIndependent_of_span
import Theorems.hex_8a.hex_c5.Thm_GlobalTheory_T_gram_det_pos_iff_linearIndependent
import Theorems.hex_b5.hex_f1.Thm_GlobalTheory_T_holomorphic_family_smooth_entries
import Theorems.hex_23.hex_04.Thm_GlobalTheory_T_holomorphic_span_coefficients
import Theorems.hex_58.hex_57.Thm_GlobalTheory_T_isotropic_eigencomponent_conjugate_form
import Theorems.hex_1a.hex_3c.Thm_GlobalTheory_T_quotient_family_eigen_frame
import Theorems.hex_9b.hex_07.Thm_GlobalTheory_T_riemann_lattice_eigen_projection
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_28.Thm_LevelTowerAlt_Sg_MS_mono
import Theorems.hex_02.hex_18.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_isPsh_add_re_add_const_0a5634d4ff25
import Theorems.hex_5e.hex_34.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_isPsh_congr__d6607dc0811a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PhiI
open ReciprocityTheory.AnForm.A (IsPsh)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.PhiI
theorem _root_.solution {U W : Set (Fin n → ℂ)} {R : (Fin n → ℂ) → RiemLat E g Λ} (hHol : IsHolFam U R)
    {g' : ℕ} {Λ' : Type} [AddCommGroup Λ'] [Module (𝓞 E) Λ'] (hW : IsOpen W) (hWU : W ⊆ U) {t₀ : Fin n → ℂ} (ht₀ : t₀ ∈ W)
    {R' : (Fin n → ℂ) → RiemLat E g' Λ'} (hR' : IsHolFam W R')
    {q : (Fin n → ℂ) → (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)} (hq : ∀ x, DifferentiableOn ℂ (fun t => q t x) W)
    {I : Submodule (𝓞 E) Λ} (hker : ∀ t ∈ W, LinearMap.ker (q t) = Submodule.span ℂ ((R t).P '' I))
    (hcomp : ∀ t ∈ W, ∀ y z, (∀ u ∈ I, (R t).ip ((R t).P u) y = 0) → (R' t).ip (q t y) (q t z) = (R t).ip y z)
    (hiso : ∀ t ∈ U, IsIsoSub (R t).form I) (s : 𝓞 E →+* ℂ) {r : ℕ} {v : Fin r → Λ} (hv : IsNzFamily I r v)
    {m : ℕ} {b : Fin m → (Fin n → ℂ) → Fin g → ℂ} (hb : ∀ i, DifferentiableOn ℂ (b i) U)
    (hbl : ∀ t ∈ U, LinearIndependent ℂ fun i => b i t)
    (hbs : ∀ t ∈ U, Submodule.span ℂ (Set.range fun i => b i t) = eigSp (R t).B s) :
    ∃ V : Set (Fin n → ℂ), IsOpen V ∧ t₀ ∈ V ∧ V ⊆ W ∧
      IsPsh V (fun t => Real.log ((R t).gram fun i => b i t).det.re -
        Real.log ((R t).gram fun a => eigComp (R t).B s ((R t).P (v a))).det.re) := by
  obtain ⟨hr1, hvI, hvli, hvidx⟩ := hv
  have hv : IsNzFamily I r v := ⟨hr1, hvI, hvli, hvidx⟩
  set w : Fin r → (Fin n → ℂ) → Fin g → ℂ := fun a t => eigComp (R t).B s ((R t).P (v a)) with hw
  have hwh : ∀ a, DifferentiableOn ℂ (w a) U := fun a => hol_eig hHol.2 s (v a)
  have hwl : ∀ t ∈ U, LinearIndependent ℂ fun a => w a t := fun t ht =>
    (GlobalTheory.T.isotropic_eigencomponent_conjugate_form E g Λ Unit (R t) I (hiso t ht) s).2 r v hvI hvli
  have hwe : ∀ t, ∀ a, w a t ∈ eigSp (R t).B s := fun t a =>
    ((GlobalTheory.T.riemann_lattice_eigen_projection E g Λ Unit (R t)).2.2.1 s).1 _
  have ht₀U := hWU ht₀
  obtain ⟨k, J, rfl, hli⟩ := GlobalTheory.T.exists_extend_linearIndependent_of_span g m r (fun a => w a t₀) (fun i => b i t₀) (hwl _ ht₀U) (hbl _ ht₀U)
    (fun a => by rw [hbs _ ht₀U]; exact hwe _ a)
  set c : Fin (r + k) → (Fin n → ℂ) → Fin g → ℂ := fun i t => Fin.append (fun a => w a t) (fun j => b (J j) t) i with hc
  have hch : ∀ i, DifferentiableOn ℂ (c i) W := by
    intro i
    refine Fin.addCases (fun a => ?_) (fun j => ?_) i
    · simp only [hc, Fin.append_left]; exact (hwh a).mono hWU
    · simp only [hc, Fin.append_right]; exact (hb _).mono hWU
  have hcs : ∀ t ∈ W, ∀ i, c i t ∈ Submodule.span ℂ (Set.range fun j => b j t) := by
    intro t ht i
    refine Fin.addCases (fun a => ?_) (fun j => ?_) i
    · simp only [hc, Fin.append_left]; rw [hbs t (hWU ht)]; exact hwe t a
    · simp only [hc, Fin.append_right]; exact Submodule.subset_span ⟨_, rfl⟩
  obtain ⟨V, hVo, ht₀V, hVW, G, hG, hGl⟩ := GlobalTheory.T.holomorphic_span_coefficients E g Λ n (r + k) W R b c t₀ hW ht₀
    (fun i => (hb i).mono hWU) hch (fun t ht => hbl t (hWU ht)) hcs hli
  have hSc : ∀ t ∈ V, ((R t).gram fun i => c i t).det =
      ((R t).gram fun a => w a t).det * ((R' t).gram fun j => q t (b (J j) t)).det := by
    intro t ht
    have htW := hVW ht
    exact GlobalTheory.T.quotient_family_eigen_frame E g g' Λ Λ' (R t) (R' t) (q t) I s r k v (fun j => b (J j) t) (hiso t (hWU htW)) hv
      (hker t htW) (hcomp t htW) (fun j => by rw [← hbs t (hWU htW)]; exact Submodule.subset_span ⟨_, rfl⟩)
  have hcpos : ∀ t ∈ V, 0 < ((R t).gram fun i => c i t).det.re ∧ ((R t).gram fun i => c i t).det.im = 0 :=
    fun t ht => (GlobalTheory.T.gram_det_pos_iff_linearIndependent E g Λ (R t) _ _).1 (hGl t ht).1
  have hwpos : ∀ t ∈ V, 0 < ((R t).gram fun a => w a t).det.re ∧ ((R t).gram fun a => w a t).det.im = 0 :=
    fun t ht => (GlobalTheory.T.gram_det_pos_iff_linearIndependent E g Λ (R t) _ _).1 (hwl t (hWU (hVW ht)))
  have hul : ∀ t ∈ V, LinearIndependent ℂ fun j => q t (b (J j) t) := by
    intro t ht
    refine (GlobalTheory.T.gram_det_pos_iff_linearIndependent E g' Λ' (R' t) _ _).2 fun h0 => ?_
    have := hSc t ht
    rw [h0, mul_zero] at this
    have h1 := (hcpos t ht).1
    rw [this] at h1
    simp at h1
  have hup : IsPsh V (fun t => Real.log ((R' t).gram fun j => q t (b (J j) t)).det.re) :=
    (GlobalTheory.T.holomorphic_family_smooth_entries E g' Λ' Unit n V R' hVo (isHolFam_mono hR' hVW)).2.2 k (fun j t => q t (b (J j) t))
      (fun j => hol_apply (fun x => (hq x).mono hVW) (((hb _).mono hWU).mono hVW)) hul
  have hneg : DifferentiableOn ℂ (fun t => - G t) V := hG.neg
  have hfin := GroundTheory.Heights₂.Heights.NineStatements.isPsh_add_re_add_const hVo hup hneg 0
  refine ⟨V, hVo, ht₀V, hVW, GroundTheory.Heights₂.Heights.NineStatements.isPsh_congr' (fun t ht => ?_) hfin⟩
  have e1 := (hGl t ht).2
  have e2 := hSc t ht
  have hc1 := hcpos t ht
  have hw1 := hwpos t ht
  have hre : ((R t).gram fun i => c i t).det.re =
      ((R t).gram fun a => w a t).det.re * ((R' t).gram fun j => q t (b (J j) t)).det.re := by
    rw [e2, Complex.mul_re, hw1.2]; ring
  have hupos : ((R' t).gram fun j => q t (b (J j) t)).det.re ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hre
    rw [hre] at hc1
    exact lt_irrefl _ hc1.1
  rw [hre, Real.log_mul hw1.1.ne' hupos] at e1
  simp only [Complex.neg_re, add_zero]
  linarith
end GlobalTheory.CompanionTheory.Ar.Cusp.PhiI
