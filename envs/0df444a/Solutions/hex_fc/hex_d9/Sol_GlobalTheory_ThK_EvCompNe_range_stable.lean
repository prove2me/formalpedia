-- Prove2me | solution 1 for GlobalTheory.ThK.EvCompNe.range_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:29:27.474711+00:00
-- url     : https://prove2.me/submissions/81fa6c7c-26d8-498b-a38e-25868ae1ae0d

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e1.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerExtension
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_f3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsRhoOfAtInf
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_2d.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerInvariantFunctionalZeroStatement
import Definitions.hex_d5.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBIntermediateModelEvaluation
import Theorems.hex_e6.hex_2d.Thm_GlobalTheory_ThK_EvCompNe_eq_of_pure_eq
import Theorems.hex_ea.hex_9d.Thm_GlobalTheory_ThK_EvCompNe_exists_schrF
import Theorems.hex_19.hex_5a.Thm_GlobalTheory_ThK_EvCompNe_lift_at
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_be.hex_a4.Thm_GlobalTheory_ArchUniq_Coord_loc_lift
import Theorems.hex_d1.hex_f8.Thm_GlobalTheory_ArchUniq_acts_rho_of_at_inf
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_5a.hex_c4.Thm_GlobalTheory_ThK_EvUniqInf_rest_pure
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix SchwartzMap
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvCompNe
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.EvCompNe
theorem _root_.solution {B : Base F E} (hB : B.IsGood σ) {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d}
    {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {M : Model σ X W} {M₁ : Model σ X₁ W₁} (hM : M.IsGood B.ψ)
    (hM₁ : M₁.IsGood B.ψ) {ι : Matrix (Fin n) (Fin n₁) E} {ι' : Matrix (Fin d) (Fin d₁) E}
    {I : Set (Matrix (Fin n) (Fin d) (AE F E))} {e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁} (he : IsEv B M M₁ ι ι' I e)
    (ei : SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n₁ × Fin d₁))
    (ev : ∀ v : Pl F, ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] (Fin n₁ × Fin d₁ → Fv F v) → ℂ)
    (hv : ∀ v, ev v (M.vac v) = M₁.vac v ∧ (SB _).map (ev v) = SB _)
    (hl : ∀ f φ, (∀ v, φ v ∈ SB _) → (∀ᶠ v in cofinite, φ v = M.vac v) →
      e (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure (ei f) fun v => ev v (φ v))
    (f : SInf F (Fin n × Fin d))
    (w : (Fin n₁ × Fin d₁ → mixedEmbedding.mixedSpace F) × (Fin n₁ × Fin d₁ → mixedEmbedding.mixedSpace F))
    (g₁ : SInf F (Fin n₁ × Fin d₁)) (hg₁ : ⇑g₁ = GlobalTheory.ArchUniq.schrF (GlobalTheory.ArchUniq.trP F _) w ⇑(ei f)) :
    ∃ f₁, ei f₁ = g₁ := by
  set z := M₁.co.e.symm (GlobalTheory.ArchUniq.liftV w.1, GlobalTheory.ArchUniq.liftV w.2) with hz
  have hze : M₁.co.e z = (GlobalTheory.ArchUniq.liftV w.1, GlobalTheory.ArchUniq.liftV w.2) := by
    rw [hz, LinearEquiv.apply_symm_apply]
  have hzat : At (evI F) z := by
    intro u hu
    rw [hz, ← LinearEquiv.map_smul, Prod.smul_mk, lift_at _ u hu, lift_at _ u hu]
    exact map_zero _
  set z' := incM F ι * z * (incM F ι')ᵀ with hz'
  have hz'at : At (evI F) z' := by
    intro u hu
    rw [hz', ← Matrix.smul_mul, ← Matrix.mul_smul, hzat u hu, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨f₁, hf₁⟩ := exists_schrF (GlobalTheory.ArchUniq.locV (M.co.e z').1, GlobalTheory.ArchUniq.locV (M.co.e z').2) f
  refine ⟨f₁, ?_⟩
  have hA := GlobalTheory.ArchUniq.acts_rho_of_at_inf B.ψ hB.std M.co z' hz'at f f₁ hf₁
  have hA₁ := GlobalTheory.ArchUniq.acts_rho_of_at_inf B.ψ hB.std M₁.co z hzat (ei f) g₁ (by
    rw [hg₁, hze, GlobalTheory.ArchUniq.Coord.loc_lift, GlobalTheory.ArchUniq.Coord.loc_lift])
  have hR := GlobalTheory.ThK.EvUniqInf.rest_pure f M.vac (fun v => (hM.vac v).1) hM.std
  have hR₁ := GlobalTheory.ThK.EvUniqInf.rest_pure (ei f) M₁.vac (fun v => (hM₁.vac v).1) hM₁.std
  have hvac : (fun v => ev v (M.vac v)) = M₁.vac := funext fun v => (hv v).1
  have h1 := he.Heisenberg₂ z (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f M.vac) hR.2
  have e1 : M.co.rho B.ψ z' (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f M.vac) = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f₁ M.vac := hA _ hR
  have e2 : M₁.co.rho B.ψ z (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure (ei f) M₁.vac) = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure g₁ M₁.vac := hA₁ _ hR₁
  rw [← hz', e1, hl f₁ M.vac (fun v => (hM.vac v).1) (Eventually.of_forall fun _ => rfl),
    hl f M.vac (fun v => (hM.vac v).1) (Eventually.of_forall fun _ => rfl), hvac, e2] at h1
  exact eq_of_pure_eq (fun v => (hM₁.vac v).2.1) hM₁.std h1
end GlobalTheory.ThK.EvCompNe
