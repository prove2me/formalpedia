-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin.cuspData_of_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T17:27:42.499624+00:00
-- url     : https://prove2.me/submissions/d22af2e4-e524-4e74-8ecc-a1158a3775f1

import Mathlib
import Definitions.hex_17.hex_bd.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUniqueLeftBasisCoordsAdicCompletion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_96.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsOver
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_27.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspDataOfFamily
import Theorems.hex_2c.hex_40.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_Lin_mem_eigSp_iff__e17fb6d0414d
import Theorems.hex_4a.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_Lin_extEmb_comp
import Theorems.hex_8a.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_Lin_ip_eig
import Theorems.hex_11.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_Lin_lieOf_gram
import Theorems.hex_d5.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_Lin_lieOf_linInd
import Theorems.hex_4b.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_Lin_gram_unit
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_Lin_normFam_of_mem
import Theorems.hex_6a.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_Lin_lieFam_of_mem
import Theorems.hex_7b.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_Lin_lieFam_add
import Theorems.hex_90.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_Lin_lieFam_smul
import Theorems.hex_01.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_Lin_form_sq_le
import Theorems.hex_0d.hex_30.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_Lin_normSq_pos__b2d3c6de1567
import Theorems.hex_ed.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_Lin_sum_lie_le
import Theorems.hex_ca.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_CuspTieAt_normSq_pos
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_8f.hex_87.Thm_GlobalTheory_CompanionTheory_Relay_isotropic_eigencomponent_conjugate_form
import Theorems.hex_ea.hex_dd.Thm_GlobalTheory_CompanionTheory_Relay_riemann_lattice_eigen_projection
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_58.hex_57.Thm_GlobalTheory_T_isotropic_eigencomponent_conjugate_form
import Theorems.hex_9b.hex_07.Thm_GlobalTheory_T_riemann_lattice_eigen_projection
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
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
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
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.NineStatements GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FamEx
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FamEx GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (V : Ψ → Type) [∀ τ, AddCommGroup (V τ)] [∀ τ, Module Ω (V τ)] (Dc : ComponentData II Ψ K J Ω V) (T : Set ((Σ k, J k) → ℂ)) (g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (F₀ : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (emb : Ψ → (𝓞 E →+* ℂ)) (R : ((Σ k, J k) → ℂ) → RiemLat E g Λ), T.Nonempty → Function.Injective emb → (∀ w ∈ T, (R w).form = F₀) → (∀ w ∈ T, ∀ τ, Module.finrank ℂ (eigSp (R w).B (emb τ)) = Dc.N - Dc.j) → (∀ w ∈ T, ∀ c : K → ℂ, (∀ k, c k ≠ 0) → torusSmul c w ∈ T ∧ R (torusSmul c w) = R w) → ∃ C : CuspDataOn Dc T (𝓞 E) Λ, C.emb = emb ∧ ∀ w ∈ T, Origin.IsPeriodAt C w (R w).P (R w).Hm (fun a => LinearMap.toMatrix' ((R w).B a)) := by
  intro E _ _ _ II Ψ _ K _ J _ Ω _ _ V _ _ Dc T g Λ _ _ F₀ emb R hT hemb hform hrk htor
  obtain ⟨w₀, hw₀⟩ := hT
  haveI := (R w₀).free
  haveI := (R w₀).fin
  have hbij : Function.Bijective F₀ := hform w₀ hw₀ ▸ (R w₀).unimod
  have halt : ∀ v, F₀ v v = 0 := hform w₀ hw₀ ▸ (R w₀).alt
  refine ⟨{
    rank := Module.finrank ℤ Λ
    basis := Module.finBasis ℤ Λ
    form := F₀
    alt := halt
    unimod := gram_unit hbij _
    emb := emb
    normSq := normFam T R
    normSq_pos := fun z hz v hv => by
      rw [normFam_of_mem hz]
      exact normSq_pos' _ hv
    form_le := fun z hz v v' => by
      rw [normFam_of_mem hz, ← hform z hz]
      exact form_sq_le _ v v'
    lie := lieFam T R emb (Dc.N - Dc.j)
    lie_add := fun z τ v v' => lieFam_add emb _ z τ v v'
    lie_smul := fun z τ a v => lieFam_smul emb _ z τ a v
    lie_le := fun z hz v => by
      rw [normFam_of_mem hz]
      simp only [lieFam_of_mem emb _ hz]
      exact sum_lie_le _ emb hemb (hrk z hz) v
    inj := fun z hz τ I hI ρ v hv hli => by
      simp only [lieFam_of_mem emb _ hz]
      have hI' : IsIsoSub (R z).form I := by rw [hform z hz]; exact hI
      exact lieOf_linInd _ (hrk z hz τ) v ((GlobalTheory.T.isotropic_eigencomponent_conjugate_form E g Λ Unit (R z) I hI' (emb τ)).2 ρ v hv hli)
    torus := fun z hz c hc => by
      obtain ⟨h1, h2⟩ := htor z hz c hc
      refine ⟨?_, ?_⟩
      · rw [normFam_of_mem h1, normFam_of_mem hz, h2]
      · funext τ
        rw [lieFam_of_mem emb _ h1, lieFam_of_mem emb _ hz, h2] }, rfl, fun w hw => ?_⟩
  obtain ⟨-, -, h3, -, -⟩ := GlobalTheory.T.riemann_lattice_eigen_projection E g Λ Unit (R w)
  refine ⟨fun a v => ?_, fun v => ?_, fun v v' => ?_, fun τ => eigComp (R w).B (emb τ),
    fun τ x => ⟨fun a => ?_, fun x' hx' => ?_⟩, fun τ v v' => ?_⟩
  · rw [(R w).act, LinearMap.toMatrix'_mulVec]
  · show normFam T R w v = _
    rw [normFam_of_mem hw]
    rfl
  · show ((F₀ v v' : ℤ) : ℝ) = _
    rw [← hform w hw]
    exact ((R w).im v v').symm
  · rw [LinearMap.toMatrix'_mulVec]
    exact (mem_eigSp_iff' (R w)).1 ((h3 _).1 x) a
  · have hx'' : x' ∈ eigSp (R w).B (emb τ) := (mem_eigSp_iff' (R w)).2 fun a => by
      have := hx' a
      rwa [LinearMap.toMatrix'_mulVec] at this
    rw [← extEmb_comp (emb τ)] at hx''
    have key := ip_eig (R w) (extEmb (emb τ)) hx'' x
    rw [extEmb_comp] at key
    show ipL (R w) x' (x - eigComp (R w).B (emb τ) x) = 0
    rw [map_sub, sub_eq_zero]
    exact key
  · show star (lieFam T R emb (Dc.N - Dc.j) w τ v) ⬝ᵥ lieFam T R emb (Dc.N - Dc.j) w τ v' = _
    rw [lieFam_of_mem emb _ hw]
    exact lieOf_gram (R w) (hrk w hw τ) v v'
end GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin
