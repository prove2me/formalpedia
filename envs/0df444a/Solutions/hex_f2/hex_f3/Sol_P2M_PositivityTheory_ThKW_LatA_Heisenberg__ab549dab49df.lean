-- Prove2me | solution 1 for P2M_PositivityTheory_ThKW_LatA_Heisenberg__ab549dab49df
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:03:04.254295+00:00
-- url     : https://prove2.me/submissions/5b46262e-b2ec-4b73-a54d-82e9ea20beaf

import Mathlib
import Definitions.hex_20.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAFSmulMemLatOF
import Definitions.hex_b1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSelfOfTrivial
import Definitions.hex_1b.hex_ba.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SumFourEqTrace
import Theorems.hex_c6.hex_96.Thm_PositivityTheory_ThKW_LatA_dec
import Theorems.hex_2a.hex_38.Thm_PositivityTheory_ThKW_LatA_real_eq
import Theorems.hex_cf.hex_6c.Thm_PositivityTheory_ThKW_LatA_fin_smul_fin
import Theorems.hex_48.hex_ba.Thm_PositivityTheory_ThKW_LatA_actOF_smulA
import Theorems.hex_ec.hex_42.Thm_PositivityTheory_ThKW_LatA_map_act_inf
import Theorems.hex_b4.hex_29.Thm_PositivityTheory_ThKW_LatA_sympl_real_fin
import Theorems.hex_be.hex_a4.Thm_PositivityTheory_ThKW_LatA_sympl_fin_real
import Theorems.hex_ea.hex_9b.Thm_PositivityTheory_ThKW_LatA_sys
import Theorems.hex_36.hex_0a.Thm_PositivityTheory_ThKW_LatA_rep
import Theorems.hex_d1.hex_e0.Thm_PositivityTheory_ThKW_LatA_heis_fin
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_c5.hex_86.Thm_GlobalTheory_FinLatF_XFF_coe_mk
import Theorems.hex_cb.hex_fa.Thm_GlobalTheory_FinLatF_coe_opFF
import Theorems.hex_16.hex_14.Thm_GlobalTheory_FinWeilO_IsLatRep_comm
import Theorems.hex_0b.hex_cd.Thm_GlobalTheory_FinWeilO_IsLatRep_heis_fin
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_FinWeilO_XF_coe_mk
import Theorems.hex_12.hex_89.Thm_GlobalTheory_FinWeilO_fin_smul_fin
import Theorems.hex_26.hex_08.Thm_GlobalTheory_FinWeil_IsHeis_comm
import Theorems.hex_6f.hex_89.Thm_GlobalTheory_LatticeRep_IsLatRep_comm
import Theorems.hex_5e.hex_27.Thm_P2M_GlobalTheory_FinLatF_heisOF_heisOF__3210982785b9
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil
open GlobalTheory.FinLatF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.LatA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
  {ξ₀ : E} {ψ : AddChar (AF F) ℂ}
variable {hc : HeisClosedF σ JS JT ξ₀ ψ} {Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)} {w : 𝓞 E}
  {lam : ℕ →* ℂ} {Om : GAF σ JS × GAF σ JT →* Module.End ℂ (GlobalTheory.WeilPartsF.thetaSubF σ JS JT ξ₀ ψ)}
namespace PositivityTheory.ThKW.LatA
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) (hS : IsHermND σ JS) (hT : IsHermND σ JT) (hξ : σ ξ₀ = -ξ₀)
    (h : IsLatRepF σ JS JT ξ₀ ψ hc Λ w lam Om) {g : GAF σ JS} {k : GAF σ JT} (hg : g ∈ GlobalTheory.WeilPartsF.GfCF σ JS)
    (hk : k ∈ GlobalTheory.WeilPartsF.GfCF σ JT) (u : WOF F E nS nT) (f f' : GlobalTheory.WeilPartsF.thetaSubF σ JS JT ξ₀ ψ)
    (hf : (f' : WOF F E nS nT → ℂ) = heisOF σ JS JT ξ₀ ψ u f) :
    (Om (g, k) f' : WOF F E nS nT → ℂ) = heisOF σ JS JT ξ₀ ψ (actOF σ JS JT g k u) (Om (g, k) f) := by
  let L : GlobalTheory.WeilPartsF.thetaSubF σ JS JT ξ₀ ψ →ₗ[ℂ] GlobalTheory.WeilPartsF.thetaSubF σ JS JT ξ₀ ψ :=
    (heisLF σ JS JT ξ₀ ψ (pairA F 1 0 • u)).restrict fun f hf => hc _ f hf
  have hL : ∀ m, (L m : WOF F E nS nT → ℂ) = heisOF σ JS JT ξ₀ ψ (pairA F 1 0 • u) m := fun _ => rfl
  let f₁ : GlobalTheory.WeilPartsF.thetaSubF σ JS JT ξ₀ ψ := ⟨_, hc (pairA F 0 1 • u) f f.2⟩
  have e : f' = L f₁ := by
    apply Subtype.ext
    rw [hf, hL]
    show _ = heisOF σ JS JT ξ₀ ψ (pairA F 1 0 • u) (heisOF σ JS JT ξ₀ ψ (pairA F 0 1 • u) f)
    rw [heisOF_heisOF', sympl_real_fin u (fin_smul_fin u), AddChar.map_zero_eq_one, one_smul, ← dec]
  rw [e, (rep h).comm (sys hσ hS hT hξ h) L (fun x v => Subtype.ext (by
        rw [hL, coe_opFF, coe_opFF, hL, GlobalTheory.WeilPartsF.heisOF_smul, heisOF_heisOF', heisOF_heisOF',
          sympl_real_fin u x.fin, sympl_fin_real u x.fin, add_comm])), hL,
      heis_fin hS h (g, k) (XFF.mk _ (fin_smul_fin u)) f f₁ rfl, XFF.coe_mk, actOF_smulA, heisOF_heisOF',
      sympl_real_fin u (fin_smul_fin _), AddChar.map_zero_eq_one, one_smul, ← real_eq (map_act_inf hg hk u), ← dec]
end PositivityTheory.ThKW.LatA
