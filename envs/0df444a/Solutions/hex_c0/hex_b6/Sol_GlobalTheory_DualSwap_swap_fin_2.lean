-- Prove2me | solution 2 for GlobalTheory.DualSwap.swap_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:26:36.740482+00:00
-- url     : https://prove2.me/submissions/0d472100-a306-440f-a246-457d175037d1

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_fa.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualGOfGQ
import Definitions.hex_bf.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionInvariantRationalTargetStatement
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
import Theorems.hex_8d.hex_37.Thm_GlobalTheory_DualSwap_trF_trF
import Theorems.hex_a7.hex_d3.Thm_GlobalTheory_DualSwap_trF_heis
import Theorems.hex_e7.hex_aa.Thm_P2M_GlobalTheory_DualSwap_trF_heis__e541a9313c3f
import Theorems.hex_52.hex_f2.Thm_GlobalTheory_DualSwap_theta_trF
import Theorems.hex_13.hex_e4.Thm_P2M_GlobalTheory_DualSwap_theta_trF__0648167e3b52
import Theorems.hex_54.hex_05.Thm_GlobalTheory_DualSwap_actO_tr
import Theorems.hex_e1.hex_0d.Thm_GlobalTheory_DualSwap_swapOm_apply
import Theorems.hex_da.hex_41.Thm_GlobalTheory_DualSwap_swap_unitary
import Theorems.hex_ee.hex_93.Thm_GlobalTheory_DualSwap_supp_inv
import Theorems.hex_98.hex_f3.Thm_GlobalTheory_DualSwap_det_inv_at
import Theorems.hex_34.hex_5c.Thm_GlobalTheory_DualSwap_mem_latO_tr
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_91.hex_3f.Thm_GlobalTheory_DualSwap_dualG_mem_GfC
import Theorems.hex_38.hex_80.Thm_GlobalTheory_DualSwap_dualG_mem_GinfC
import Theorems.hex_55.hex_67.Thm_GlobalTheory_FinWeilO_IsLatRep_inert
import Theorems.hex_f2.hex_60.Thm_GlobalTheory_FinWeilO_IsLatRep_split
import Theorems.hex_96.hex_ae.Thm_P2M_GlobalTheory_FinWeilO_IsLatRep_Heisenberg__2f799c0405e1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DualSwap
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
namespace GlobalTheory.DualSwap
theorem _root_.solution {χS χT : (AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
    (h : IsFinWeil ψ S T ΛS ΛT χS χT om) :
    IsFinWeil ψ (dualSp T ΛT hT) (dualSp S ΛS hS) (formLat T.gram ΛT) (formLat S.gram ΛS) χT χS
      (swapOm S T ΛS ΛT hS hT om) where
  toIsUnitaryOnTheta := swap_unitary ψ S T ΛS ΛT hS hT h.toIsUnitaryOnTheta
  triv g hg k hk f hf := by
    rw [swapOm_apply, h.triv _ (dualG_mem_GinfC S ΛS hS hk) _ (dualG_mem_GinfC T ΛT hT hg) _
      (theta_trF ψ S T ΛS ΛT hS hT hf), trF_trF]
  Heisenberg₂ g hg k hk w f hf := by
    rw [swapOm_apply, swapOm_apply, trF_heis, h.Heisenberg₂ _ (dualG_mem_GfC S ΛS hS hk) _ (dualG_mem_GfC T ΛT hT hg) _ _
      (theta_trF ψ S T ΛS ΛT hS hT hf), trF_heis' ψ S T ΛS ΛT hS hT, actO_tr, Matrix.transpose_transpose]
  split e he g k hg hk x y hx hy := by
    obtain ⟨r, hr, H⟩ := h.split e he (dualG S ΛS hS k) (dualG T ΛT hT g)
      (supp_inv _ (matHom (dualSp S ΛS hS) k) hk) (supp_inv _ (matHom (dualSp T ΛT hT) g) hg) y⁻¹ x⁻¹
      (det_inv_at he.1 (matHom (dualSp S ΛS hS) k) y hy) (det_inv_at he.1 (matHom (dualSp T ΛT hT) g) x hx)
    refine ⟨r, hr, fun ℓ hℓ f hf => ?_⟩
    have := H (ℓ ∘ₗ (trF : (WO S T → ℂ) ≃ₗ[ℂ] _).toLinearMap) (fun u hu f hf => by
      change ℓ (trF (heisO ψ S T u f)) = ℓ (trF f)
      rw [trF_heis' ψ S T ΛS ΛT hS hT]
      exact hℓ _ (fun i j => hu j i) _ (theta_trF' ψ S T ΛS ΛT hS hT hf)) _ (theta_trF ψ S T ΛS ΛT hS hT hf)
    have e1 : splitFacO χS χT y⁻¹ x⁻¹ = splitFacO χT χS x y := by
      rw [splitFacO, splitFacO, map_inv, map_inv, inv_inv, mul_comm]
    rw [e1] at this
    exact this
  inert v ε hv g k hg hk hL f hf hfix := by
    have := h.inert v ε hv (dualG S ΛS hS k) (dualG T ΛT hT g)
      (supp_inv _ (matHom (dualSp S ΛS hS) k) hk) (supp_inv _ (matHom (dualSp T ΛT hT) g) hg)
      (fun u => by
        have h1 := hL uᵀ
        rw [mem_latO_tr, mem_latO_tr, ← actO_tr] at h1
        exact h1)
      _ (theta_trF ψ S T ΛS ΛT hS hT hf) (fun u hu => by
        have h1 := congrArg trF (hfix uᵀ ((mem_latO_tr S T ΛS ΛT hS hT _ _).2 hu))
        rw [trF_heis] at h1
        exact h1)
    rw [swapOm_apply, this, trF_trF]
end GlobalTheory.DualSwap
