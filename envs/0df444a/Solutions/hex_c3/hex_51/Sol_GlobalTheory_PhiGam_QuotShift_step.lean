-- Prove2me | solution 1 for GlobalTheory.PhiGam.QuotShift.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:04:46.908046+00:00
-- url     : https://prove2.me/submissions/ffdeade5-fd69-4f92-9dbf-497776357da8

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_a7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityQuotientAdditiveChain
import Definitions.hex_00.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CloseVectorNeZero
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Definitions.hex_67.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientMultiplicityShiftLatticeQuotient
import Theorems.hex_ed.hex_a4.Thm_GlobalTheory_PhiGam_QuotShift_gmult_transport
import Theorems.hex_fa.hex_f9.Thm_GlobalTheory_PhiGam_Window_nab_mem
import Theorems.hex_43.hex_de.Thm_GlobalTheory_PhiGam_Window_nab_mem_sh
import Theorems.hex_9f.hex_4d.Thm_GlobalTheory_PhiGam_Window_nab_shift
import Theorems.hex_69.hex_25.Thm_GlobalTheory_PhiGam_Window_vv_ne_zero
import Theorems.hex_b9.hex_51.Thm_GlobalTheory_PhiGam_mem_sh_iff_exists
import Theorems.hex_d5.hex_8a.Thm_GlobalTheory_PhiGam_mem_sh_iff_smul_mem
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
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.QuotShift
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]
namespace GlobalTheory.PhiGam.QuotShift
theorem _root_.solution {l : ℕ} (R : RingPG k l) {g : V →ₗ[k] V} (hg : Semi R.γ g) {P Q : Submodule k⟦X⟧ V}
    (hP : CondC g P) (hQ : CondC g Q) (h : sh 1 P ≤ Q) (x : k) :
    qmult g (sh 1 P) (sh 1 Q) x = qmult g P Q (x + 1) := by
  have hv := vv_ne_zero k
  let e : V ≃ₗ[k] V := (LinearEquiv.smulOfNeZero k⸨X⸩ V (vv k) hv).restrictScalars k
  have he : ∀ p, e p = vv k • p := fun p => rfl
  have hN : ∀ (N : Submodule k⟦X⟧ V) p, e p ∈ (sh 1 N).restrictScalars k ↔ p ∈ N.restrictScalars k := by
    intro N p
    rw [Submodule.restrictScalars_mem, Submodule.restrictScalars_mem, mem_sh_iff_smul_mem, he, smul_smul,
      zpow_neg_one, inv_mul_cancel₀ hv, one_smul]
  refine gmult_transport _ _ e _ _ _ _ (hN P) (hN Q) (fun p hp => Window.nab_mem hP hp)
    (fun p hp => Window.nab_mem hQ hp) (fun p hp => Window.nab_mem_sh R hg hQ 1 hp) _ _ fun p hp => ?_
  obtain ⟨n', hn', hs⟩ := Window.nab_shift R hg hP 1 hp
  rw [zpow_one, ← he, ← he] at hs
  rw [hs, ← map_smul, ← map_sub, ← map_sub, hN]
  have : nab g p - ((1 : ℤ) : k) • p + vv k • n' - x • p - (nab g p - (x + 1) • p) = vv k • n' := by
    rw [Int.cast_one, add_smul]; abel
  rw [this]
  exact h (mem_sh_iff_exists.2 ⟨n', hn', by rw [zpow_one]⟩)
end GlobalTheory.PhiGam.QuotShift
