-- Prove2me | solution 1 for MassDataIdxK.spanTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:13:54.445529+00:00
-- url     : https://prove2.me/submissions/507d25ff-e869-49bc-b58c-e4b2eb69da06

import Mathlib
import Definitions.hex_2a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_TensTopRing
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_53.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_T2SpaceScalarTensorExt
import Theorems.hex_8e.hex_d7.Thm_MassDataIdxK_ratV_zero
import Theorems.hex_01.hex_53.Thm_MassDataIdxK_ratV_add
import Theorems.hex_4d.hex_97.Thm_MassDataIdxK_mulE_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MassDataIdxK
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain Topology
open scoped Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
namespace MassDataIdxK
theorem _root_.solution (L : Submodule (𝓞 E) (Fin n → E)) (hL : Submodule.span E (L : Set (Fin n → E)) = ⊤) :
    Submodule.span (Fv F v) (ratV (F := F) (Fv F v) '' (L : Set (Fin n → E))) = ⊤ := by
  set W := Submodule.span (Fv F v) (ratV (F := F) (Fv F v) '' (L : Set (Fin n → E))) with hW
  have h1 : ∀ a : 𝓞 E, ∀ w ∈ W, mulE v (algebraMap (𝓞 E) E a) w ∈ W := by
    intro a w hw
    have : W.map (mulE v (algebraMap (𝓞 E) E a)) ≤ W := by
      rw [hW, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      apply Submodule.subset_span
      refine ⟨a • x, L.smul_mem a hx, ?_⟩
      funext i
      show inclR (F := F) (Fv F v) ((a • x) i) = inclR (F := F) (Fv F v) (algebraMap (𝓞 E) E a) * inclR _ (x i)
      rw [Pi.smul_apply, Algebra.smul_def, map_mul]
    exact this ⟨w, hw, rfl⟩
  have h2 : ∀ e : E, ∀ w ∈ W, mulE v e w ∈ W := by
    intro e w hw
    obtain ⟨y, hy0, hyi⟩ := IsAlgebraic.exists_integral_multiple (R := ℤ) (z := e) ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr (Algebra.IsAlgebraic.isAlgebraic e))
    let a : 𝓞 E := IsIntegralClosure.mk' (𝓞 E) (y • e) hyi
    have ha : algebraMap (𝓞 E) E a = y • e := IsIntegralClosure.algebraMap_mk' _ _ _
    have hyF : ((y : Fv F v)) ≠ 0 := by
      rw [← map_intCast (algebraMap F (Fv F v))]
      exact (map_ne_zero _).2 (Int.cast_ne_zero.2 hy0)
    have key : algebraMap (Fv F v) (Fv F v ⊗[F] E) ((y : Fv F v))⁻¹ * (y : Fv F v ⊗[F] E) = 1 := by
      rw [← map_intCast (algebraMap (Fv F v) (Fv F v ⊗[F] E)), ← map_mul, inv_mul_cancel₀ hyF, map_one]
    have : mulE v e w = ((y : Fv F v))⁻¹ • mulE v (algebraMap (𝓞 E) E a) w := by
      funext i
      rw [Pi.smul_apply, mulE_apply, mulE_apply, ha, zsmul_eq_mul, map_mul, map_intCast, Algebra.smul_def,
        ← mul_assoc, ← mul_assoc, key, one_mul]
    rw [this]; exact W.smul_mem _ (h1 a w hw)
  have h3 : ∀ x : Fin n → E, ratV (F := F) (Fv F v) x ∈ W := by
    intro x
    have hx : x ∈ Submodule.span E (L : Set (Fin n → E)) := by rw [hL]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [ratV_zero]; exact W.zero_mem
    | add x y _ _ hx hy => rw [ratV_add]; exact W.add_mem hx hy
    | smul e x _ hx =>
        have : ratV (F := F) (Fv F v) (e • x) = mulE v e (ratV (F := F) (Fv F v) x) := by
          funext i; exact map_mul _ _ _
        rw [this]; exact h2 e _ hx
  rw [eq_top_iff]
  intro w _
  rw [← Finset.univ_sum_single w]
  refine W.sum_mem fun i _ => ?_
  generalize w i = t
  induction t using TensorProduct.induction_on with
  | zero => rw [Pi.single_zero]; exact W.zero_mem
  | tmul r e =>
      have : (Pi.single i (r ⊗ₜ[F] e) : Fin n → Fv F v ⊗[F] E) =
          r • ratV (F := F) (Fv F v) (Pi.single i e) := by
        funext j
        by_cases h : j = i
        · subst h
          simp [ratV, inclR, TensorProduct.smul_tmul']
        · simp [ratV, h]
      rw [this]; exact W.smul_mem r (h3 _)
  | add s t hs ht => rw [Pi.single_add]; exact W.add_mem hs ht
end MassDataIdxK
