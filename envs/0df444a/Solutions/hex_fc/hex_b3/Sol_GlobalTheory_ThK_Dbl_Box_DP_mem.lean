-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Box.DP_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:04:33.108734+00:00
-- url     : https://prove2.me/submissions/dc09cc12-abd9-49e2-b8b5-45a921eabde5

import Mathlib
import Definitions.hex_93.hex_b2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinA
import Definitions.hex_17.hex_fa.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinB
import Theorems.hex_bd.hex_7e.Thm_GlobalTheory_ThK_Dbl_Box_DP_add
import Theorems.hex_b1.hex_c1.Thm_GlobalTheory_ThK_Dbl_Box_DP_smul
import Theorems.hex_c9.hex_e3.Thm_GlobalTheory_ThK_Dbl_Box_DP_zero
import Theorems.hex_51.hex_fd.Thm_GlobalTheory_ThK_Dbl_Box_DP_pure
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Box
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dense
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}
namespace GlobalTheory.ThK.Dbl.Box
theorem _root_.solution {Φ : (κ → AF F) → ℂ} (h : Φ ∈ schA F κ) (a L) : DP a L Φ ∈ schA F κ := by
  induction h using Submodule.span_induction with
  | mem Φ h => obtain ⟨f, g, hg, rfl⟩ := h; rw [DP_pure]; exact Submodule.subset_span ⟨_, g, hg, rfl⟩
  | zero => rw [DP_zero]; exact zero_mem _
  | add _ _ h1 h2 h h' => rw [DP_add h1 h2]; exact add_mem h h'
  | smul c _ h1 h => rw [DP_smul h1]; exact Submodule.smul_mem _ _ h
end GlobalTheory.ThK.Dbl.Box
