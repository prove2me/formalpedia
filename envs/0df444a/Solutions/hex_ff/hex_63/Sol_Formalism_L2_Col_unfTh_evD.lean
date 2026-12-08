-- Prove2me | solution 1 for Formalism.L2.Col.unfTh_evD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:53:13.893484+00:00
-- url     : https://prove2.me/submissions/3c17a5b9-075c-42a3-8e94-df1637d99c83

import Mathlib
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_08.hex_6a.Def_Formalism_LocalToGlobal_Columns_RecChainUnfOne
import Definitions.hex_21.hex_a5.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThHypDeg
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_0c.hex_ef.Thm_Formalism_L2_Col_evFr_apply
import Theorems.hex_3a.hex_2d.Thm_Formalism_L2_Ker_jetMap_shift
import Theorems.hex_4e.hex_3a.Thm_Formalism_L2_Ker_jetOp_coe
import Theorems.hex_dc.hex_5d.Thm_Formalism_L2_Ker_jet_local_rationality
import Theorems.hex_0f.hex_dc.Thm_Formalism_L2_Ker_map_jetMap
import Theorems.hex_98.hex_fa.Thm_Formalism_L2_Ker_map_mem_VV
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker MvPolynomial Matrix Module
variable {X : Fields} {a b : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (σ₀ : X.K →+* ℂ) (cD : X.Tau → ℂ) (Θ : VCx X.Tau a b → ℂ) (lam : X.Tau → DomWeight a) (lam' : X.Tau → DomWeight b)
    (n : X.Tau → ℕ) (s' s : X.Tau → ℤ) (hn : ∀ τ, s' τ + (lam τ).detShift = (n τ : ℤ)) (hs : ∀ τ, (lam' τ).detShift = -s τ)
    (hV : JetInVV X.K lam lam' n) (J : (DVar X.Tau a b →₀ ℕ) → X.K) (c : ℂ) (hJ : ∀ m, (∀ τ, degAt m τ = opDeg lam n τ) → σ₀ (J m) = c * jetC cD Θ m) (P : VV X.K lam) :
    evV X.emb 1 lam' σ₀ (jetOp lam lam' J n P) =
      c • mulFun (fun y' => (dePow σ₀ b s y')⁻¹) (unfTh σ₀ cD Θ (mulFun (dePow σ₀ a s') (evV X.emb 1 lam σ₀ P))) := by
  have hloc : jetMap (fun m => σ₀ (J m)) n (MvPolynomial.map σ₀ (P : Pol X.K X.Tau a)) = jetMap (fun m => c * jetC cD Θ m) n (MvPolynomial.map σ₀ (P : Pol X.K X.Tau a)) :=
    jet_local_rationality ℂ X.Tau a b lam n _ _ hJ _ (map_mem_VV σ₀ lam (P : Pol X.K X.Tau a) P.2)
  rw [sharp_evV σ₀ lam n s' hn P, unfTh_polFn, jetMap_shift]
  funext y'
  show evFr _ (shiftOf lam') σ₀ (jetOp lam lam' J n P).1 y' = c * ((dePow σ₀ b s y')⁻¹ * polFn σ₀ b _ y')
  rw [evFr_apply, jetOp_coe lam lam' n hV, ← eval_map, map_jetMap, hloc, jetMap_smul, smul_eval, polFn_apply]
  have hd : (∏ τ, (y'.1 τ).det ^ shiftOf lam' τ) = (dePow σ₀ b s y')⁻¹ := by
    unfold dePow
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    show (y'.1 τ).det ^ (lam' τ).detShift = ((y'.1 τ).det ^ s τ)⁻¹
    rw [hs, _root_.zpow_neg]
  rw [hd]
  ring
end Formalism.L2.Col
