-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.hsD_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:05:59.509596+00:00
-- url     : https://prove2.me/submissions/24b68c83-e016-47ee-9157-c799409700ba

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Theorems.hex_fa.hex_b6.Thm_GroundTheory_Automorphic_Sobolev_contDiff_pd
import Theorems.hex_29.hex_33.Thm_GroundTheory_Automorphic_Sobolev_pdT_snoc
import Theorems.hex_db.hex_56.Thm_GroundTheory_Automorphic_Sobolev_hsD_succ_sq
import Theorems.hex_57.hex_27.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_zero
import Theorems.hex_92.hex_a3.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_zero
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_2e.hex_a0.Thm_GroundTheory_Automorphic_Sobolev_pdT_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (m k : ℕ) (x : 𝔼) :
    hsD (m + k) f x ^ 2 = ∑ I : Fin k → Fin n, hsD m (pdT I f) x ^ 2 := by
  induction k generalizing f with
  | zero => simp [pdT_zero]
  | succ k ih =>
    rw [show m + (k + 1) = (m + k) + 1 from rfl, hsD_succ_sq hf]
    simp_rw [ih (contDiff_pd hf _)]
    rw [← (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Fin n)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
    simp [Fin.snocEquiv, pdT_snoc hf]
end GroundTheory.Automorphic.Sobolev
