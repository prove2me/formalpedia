-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.CKC.iterated_derivative_corner_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:38:53.043723+00:00
-- url     : https://prove2.me/submissions/e560f647-653f-4942-86a5-2836d40f991d

import Mathlib
import Definitions.hex_f1.hex_83.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_CayleyK
import Definitions.hex_05.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CruxSt
import Definitions.hex_05.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_FderivDeterminantPowerColumnNeg
import Theorems.hex_f1.hex_90.Thm_PositivityTheory_Rg_Sw_HSt_CKC_analyticAt_determinant_power_zero
import Theorems.hex_9c.hex_f3.Thm_PositivityTheory_Rg_Sw_HSt_CKC_fderiv_determinant_power_corner
import Theorems.hex_ed.hex_25.Thm_PositivityTheory_Rg_Sw_HSt_CKC_ev_piFc
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_62.hex_33.Thm_PositivityTheory_Rg_Sw_LVs_CK_analyticAt_fderiv_apply
import Theorems.hex_ea.hex_47.Thm_PositivityTheory_Rg_Sw_LVs_CK_analyticAt_piF
import Theorems.hex_6e.hex_c3.Thm_PositivityTheory_Rg_Sw_LVs_CK_icompL
import Theorems.hex_4e.hex_c7.Thm_PositivityTheory_Rg_Sw_LVs_CK_iconst_mul
import Theorems.hex_9a.hex_13.Thm_PositivityTheory_Rg_Sw_LVs_CK_phiF_add
import Theorems.hex_69.hex_d4.Thm_PositivityTheory_Rg_Sw_LVs_CK_phiF_single
import Theorems.hex_b6.hex_75.Thm_PositivityTheory_Rg_Sw_LVs_CK_phiF_smul
import Theorems.hex_44.hex_14.Thm_PositivityTheory_Rg_Sw_LVs_CK_phiF_zero
import Theorems.hex_0a.hex_27.Thm_PositivityTheory_Rg_Sw_LVs_CK_piF_add
import Theorems.hex_a2.hex_f2.Thm_PositivityTheory_Rg_Sw_LVs_CK_piF_single_succ
import Theorems.hex_27.hex_79.Thm_PositivityTheory_Rg_Sw_LVs_CK_piF_smul
import Theorems.hex_9b.hex_0d.Thm_PositivityTheory_Rg_Sw_LVs_CK_piF_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.CKC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.LVs.CK
variable {N : ℕ}
namespace PositivityTheory.Rg.Sw.HSt.CKC
theorem _root_.solution (t : ℂ) (e : Equiv.Perm (Fin N)) :
    iteratedFDeriv ℂ N (fun y => fderiv ℂ (Hc (N + 1) t) y (Matrix.single 0 0 1)) 0
        (fun k => Matrix.single k.succ (e k).succ 1) =
      t * iteratedFDeriv ℂ N (Hc N t) 0 (fun k => Matrix.single k (e k) 1) := by
  set G : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ → ℂ :=
    fun y => fderiv ℂ (Hc (N + 1) t) y (Matrix.single 0 0 1) with hG
  have hGa : AnalyticAt ℂ G 0 := analyticAt_fderiv_apply (Hc (N + 1) t) 0 _ (analyticAt_determinant_power_zero (N + 1) t)
  have e1 := icompL G phiF phiF_add phiF_smul 0 0 phiF_zero hGa N
    (fun k => Matrix.single k (e k).succ 1) (fun k => Matrix.single k.succ (e k).succ 1)
    (fun i => phiF_single _ _)
  rw [← e1]
  have hev : (G ∘ phiF) =ᶠ[𝓝 0] (fun X : Matrix (Fin N) (Fin (N + 1)) ℂ => t * Hc N t (piF X)) := by
    filter_upwards [ev_piFc N] with X hX
    exact fderiv_determinant_power_corner t X hX
  rw [(hev.iteratedFDeriv ℂ N).eq_of_nhds]
  have hHa : AnalyticAt ℂ (fun X : Matrix (Fin N) (Fin (N + 1)) ℂ => Hc N t (piF X)) 0 := by
    have h0 : AnalyticAt ℂ (Hc N t) (piF (0 : Matrix (Fin N) (Fin (N + 1)) ℂ)) := by
      rw [piF_zero]
      exact analyticAt_determinant_power_zero N t
    exact h0.comp (analyticAt_piF 0)
  rw [iconst_mul _ 0 t hHa N]
  congr 1
  exact icompL (Hc N t) piF piF_add piF_smul 0 0 piF_zero (analyticAt_determinant_power_zero N t) N
    (fun k => Matrix.single k (e k).succ 1) (fun k => Matrix.single k (e k) 1)
    (fun i => piF_single_succ _ _)
end PositivityTheory.Rg.Sw.HSt.CKC
