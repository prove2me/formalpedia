-- Prove2me | solution 1 for GlobalTheory.PhiGam.Window.nab_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:16:24.665849+00:00
-- url     : https://prove2.me/submissions/46073e40-6179-4fe8-8843-d9d094911b29

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Theorems.hex_69.hex_25.Thm_GlobalTheory_PhiGam_Window_vv_ne_zero
import Theorems.hex_e5.hex_cb.Thm_GlobalTheory_PhiGam_Window_mem_sh_iff
import Theorems.hex_65.hex_19.Thm_GlobalTheory_PhiGam_Window_nab_eq
import Theorems.hex_da.hex_a2.Thm_GlobalTheory_PhiGam_vv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Window
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]
namespace GlobalTheory.PhiGam.Window
theorem _root_.solution {g : V →ₗ[k] V} {N : Submodule k⟦X⟧ V} (hC : CondC g N) {n : V} (hn : n ∈ N) :
    nab g n ∈ N := by
  obtain ⟨n', hn', h⟩ := mem_sh_iff.mp (hC n hn)
  rw [nab_eq, ← h, smul_smul, zpow_one, inv_mul_cancel₀ vv_ne_zero, one_smul]; exact hn'
end GlobalTheory.PhiGam.Window
