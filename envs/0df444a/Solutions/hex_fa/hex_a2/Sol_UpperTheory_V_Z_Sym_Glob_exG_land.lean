-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.exG_land
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:31:48.658293+00:00
-- url     : https://prove2.me/submissions/c79ff461-b19a-40f9-8572-bb35f4686301

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_72.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LandherrAndLandherrSt
import Definitions.hex_4d.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_ExGLand
import Theorems.hex_d0.hex_f6.Thm_UpperTheory_V_Z_Sym_Glob_exG_nonsq
import Theorems.hex_73.hex_5f.Thm_UpperTheory_V_Z_Sym_Glob_exG_ne
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_16.hex_d1.Thm_GlobalTheory_QNorm_IsQuad_finrank_eq_two
import Theorems.hex_19.hex_84.Thm_GlobalTheory_QNorm_landherr_and_landherrSt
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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


section
open NumberField Matrix
namespace UpperTheory.V.Z.Sym.Glob
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
private theorem ex_real (φ : F →+* ℂ) : ∃ σ : F →+* ℝ, ∀ x, φ x = (σ x : ℂ) := by
  have h := InfinitePlace.isReal_of_mk_isReal (IsTotallyReal.isReal (InfinitePlace.mk φ))
  exact ⟨h.embedding, fun x => (h.coe_embedding_apply x).symm⟩
private theorem emb_star {Δ : F} (hΔ : ∀ σ : F →+* ℝ, σ Δ < 0) (φ : Lsq F Δ →+* ℂ) :
    (∀ x, φ (star x) = starRingEnd ℂ (φ x)) ∧ (φ QuadraticAlgebra.omega).im ≠ 0 := by
  obtain ⟨σ, hσ⟩ := ex_real (φ.comp (algebraMap F (Lsq F Δ)))
  have hσ' : ∀ t : F, φ (algebraMap F _ t) = (σ t : ℂ) := hσ
  set w := φ QuadraticAlgebra.omega with hwdef
  have hw : w * w = (σ Δ : ℂ) := by
    rw [hwdef, ← map_mul, ← hσ']
    congr 1
    ext <;> simp
  have hre := congrArg Complex.re hw
  have him := congrArg Complex.im hw
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
  have hneg := hΔ σ
  have hwi : w.im ≠ 0 := by
    intro h0
    rw [h0] at hre
    nlinarith [sq_nonneg w.re]
  have hwr : w.re = 0 := by
    have : 2 * w.re * w.im = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hwi
  have hd : ∀ x : Lsq F Δ, φ x = (σ x.re : ℂ) + (σ x.im : ℂ) * w := by
    intro x
    conv_lhs => rw [show x = algebraMap F _ x.re + algebraMap F _ x.im * QuadraticAlgebra.omega by ext <;> simp]
    rw [map_add, map_mul, hσ', hσ']
  refine ⟨fun x => ?_, hwi⟩
  rw [hd, hd]
  apply Complex.ext <;> simp [hwr]
end UpperTheory.V.Z.Sym.Glob
end

set_option autoImplicit false
open NumberField Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution {Δ : F} (hΔ : ∀ σ : F →+* ℝ, σ Δ < 0) (g : Fin 3 → F) (hg : ∀ i, TPos (g i)) (y : Lsq F Δ)
    (hy : algebraMap F (Lsq F Δ) (∏ i, g i) = y * star y) :
    ∃ P : Matrix (Fin 3) (Fin 3) (Lsq F Δ), IsUnit P.det ∧
      diagonal (fun i => algebraMap F (Lsq F Δ) (g i)) = Pᵀ * P.map star := by
  haveI : Fact (∀ r : F, r ^ 2 ≠ Δ + 0 * r) := ⟨exG_nonsq hΔ⟩
  haveI : Module.Finite ℚ (Lsq F Δ) := Module.Finite.trans F (Lsq F Δ)
  haveI : NumberField (Lsq F Δ) := ⟨⟩
  haveI : IsTotallyComplex (Lsq F Δ) := by
    refine ⟨fun w => ?_⟩
    rw [InfinitePlace.isComplex_iff]
    intro hr
    apply (emb_star hΔ w.embedding).2
    rw [← hr.coe_embedding_apply]
    exact Complex.ofReal_im _
  haveI : Algebra.IsQuadraticExtension F (Lsq F Δ) :=
    { finrank_eq_two' := QuadraticAlgebra.finrank_eq_two Δ 0 }
  haveI : IsCMField (Lsq F Δ) := IsCMField.ofCMExtension F (Lsq F Δ)
  have hcc : ∀ x : Lsq F Δ, ReciprocityTheory.ChartRestriction.G.FD.cc x = star x := by
    intro x
    obtain φ := (Classical.arbitrary (InfinitePlace (Lsq F Δ))).embedding
    apply φ.injective
    simp only [ReciprocityTheory.ChartRestriction.G.FD.cc, IsCMField.complexEmbedding_complexConj, (emb_star hΔ φ).1]
  have hstar : ∀ t : F, star (algebraMap F (Lsq F Δ) t) = algebraMap F (Lsq F Δ) t := by
    intro t
    ext <;> simp
  set G' : Matrix (Fin 3) (Fin 3) (Lsq F Δ) := diagonal (fun i => algebraMap F (Lsq F Δ) (g i)) with hG'
  have hdet : G'.det = algebraMap F (Lsq F Δ) (∏ i, g i) := by
    rw [hG', det_diagonal, map_prod]
  have hprod : (∏ i, g i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => exG_ne (hg i))
  obtain ⟨P, hP, hPe⟩ := GlobalTheory.QNorm.landherr_and_landherrSt.1 (Lsq F Δ) 3 1 G'
    (by
      intro a b
      rw [hcc]
      by_cases h : a = b
      · subst h
        simp
      · simp [Matrix.one_apply, h, Ne.symm h])
    (by
      intro a b
      rw [hcc]
      by_cases h : a = b
      · subst h
        simp [hG', hstar]
      · simp [hG', Matrix.diagonal_apply, h, Ne.symm h])
    (by simp)
    (by
      rw [hdet]
      exact (map_ne_zero_iff _ (algebraMap F (Lsq F Δ)).injective).mpr hprod)
    (by
      intro τ
      obtain ⟨σ, hσ⟩ := ex_real (τ.comp (algebraMap F (Lsq F Δ)))
      have hσ' : ∀ t : F, τ (algebraMap F _ t) = (σ t : ℂ) := hσ
      refine ⟨diagonal (fun i => ((Real.sqrt (σ (g i)) : ℝ) : ℂ)), ?_, ?_⟩
      · rw [det_diagonal]
        refine Finset.prod_ne_zero_iff.mpr (fun i _ => ?_)
        rw [Complex.ofReal_ne_zero]
        exact (Real.sqrt_pos.mpr (hg i σ)).ne'
      · ext a b
        by_cases h : a = b
        · subst h
          simp only [hG', Matrix.map_apply, Matrix.diagonal_apply_eq, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.diagonal_apply, Matrix.one_apply]
          simp [hσ']
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hg a σ).le]
        · simp [hG', Matrix.diagonal_apply, h, Ne.symm h, Matrix.mul_apply, Matrix.one_apply])
    (by
      refine ⟨y⁻¹, ?_⟩
      rw [hcc, det_one, hdet, hy, star_inv₀, one_div, mul_inv])
  have hm : P.map ReciprocityTheory.ChartRestriction.G.FD.cc = P.map star := Matrix.ext fun a b => hcc (P a b)
  refine ⟨P, isUnit_iff_ne_zero.mpr hP, ?_⟩
  rw [hPe, Matrix.mul_one, hm]
end UpperTheory.V.Z.Sym.Glob
