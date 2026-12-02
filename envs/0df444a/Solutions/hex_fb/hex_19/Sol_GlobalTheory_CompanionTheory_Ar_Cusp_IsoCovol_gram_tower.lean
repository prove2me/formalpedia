-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.IsoCovol.gram_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T17:30:01.128671+00:00
-- url     : https://prove2.me/submissions/1f275ccb-7bab-4f11-97f4-0e22a4d49b69

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_7f.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CardZBasisEqMulFinrank
import Definitions.hex_27.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspDataOfFamily
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_2f.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeGramDeterminant
import Theorems.hex_ef.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoCovol_ip_act_act
import Theorems.hex_31.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoCovol_ip_im_eq_zero
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_24.hex_09.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
import Theorems.hex_f0.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_towerZBasis_apply_51d1a749996f
import Theorems.hex_64.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_basisMatrix_apply__0938c75f59f5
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open NumberField.ComplexEmbedding GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin
open scoped Kronecker ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.IsoCovol
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.IsoCovol
theorem _root_.solution (R : RiemLat E g Λ) {I : Submodule (𝓞 E) Λ} (hI : IsIsoSub R.form I) {ρ : ℕ} {v : Fin ρ → Λ}
    (hv : ∀ a, v a ∈ I) (hli : LinearIndependent (𝓞 E) v) [DecidableEq (E →+* ℂ)] :
    Complex.ofRealHom.mapMatrix (Matrix.of fun p q =>
        (R.ip (R.P (towerZBasis hli p : Λ)) (R.P (towerZBasis hli q : Λ))).re) =
      ((1 : Matrix (Fin ρ) (Fin ρ) ℂ) ⊗ₖ (basisMatrix E)ᵀ)ᴴ *
        blockDiagonal (fun s : E →+* ℂ => R.gram fun a => eigComp R.B (s.comp (algebraMap (𝓞 E) E)) (R.P (v a))) *
        ((1 : Matrix (Fin ρ) (Fin ρ) ℂ) ⊗ₖ (basisMatrix E)ᵀ) := by
  have hJI : Submodule.span (𝓞 E) (Set.range v) ≤ I :=
    Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hv a)
  ext ⟨a, τ⟩ ⟨b, τ'⟩
  have hre : ((R.ip (R.P (towerZBasis hli (a, τ) : Λ)) (R.P (towerZBasis hli (b, τ') : Λ))).re : ℂ) =
      R.ip (R.P (towerZBasis hli (a, τ) : Λ)) (R.P (towerZBasis hli (b, τ') : Λ)) := by
    apply Complex.ext
    · simp
    · simpa using (ip_im_eq_zero R hI (hJI (towerZBasis hli (a, τ)).2) (hJI (towerZBasis hli (b, τ')).2)).symm
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Complex.ofRealHom_eq_coe, hre]
  simp only [towerZBasis_apply, R.act]
  rw [ip_act_act]
  simp only [mul_apply, conjTranspose_apply, kroneckerMap_apply, one_apply, transpose_apply,
    blockDiagonal_apply, Fintype.sum_prod_type, basisMatrix_apply']
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, star_zero, apply_ite star,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Fintype.sum_eq_single b fun x hx ↦ by simp [hx]]
  simp only [if_true]
  rfl
end GlobalTheory.CompanionTheory.Ar.Cusp.IsoCovol
