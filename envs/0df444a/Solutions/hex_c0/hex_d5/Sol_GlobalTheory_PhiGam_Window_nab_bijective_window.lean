-- Prove2me | solution 1 for GlobalTheory.PhiGam.Window.nab_bijective_window
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:18:59.6657+00:00
-- url     : https://prove2.me/submissions/c064abe2-62f7-453f-929a-486b55e0faec

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Theorems.hex_89.hex_d1.Thm_GlobalTheory_PhiGam_Window_sh_succ_le
import Theorems.hex_35.hex_f3.Thm_GlobalTheory_PhiGam_Window_sh_add_le
import Theorems.hex_71.hex_da.Thm_GlobalTheory_PhiGam_Window_graded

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
theorem _root_.solution : ∀ {k : Type} [Field k] {l : ℕ} [Fact l.Prime] [CharP k l] (R : RingPG k l) {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V] [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V] [FiniteDimensional k⸨X⸩ V] (g : V →ₗ[k] V), Semi R.γ g → ∀ N : Submodule k⟦X⟧ V, IsLat N → CondC g N → ∀ (a : ℤ) (m : ℕ), (∀ j : ℕ, j < m → sen g N ((a + j : ℤ) : k) = 0) → (∀ x ∈ sh a N, nab g x ∈ sh (a + m) N → x ∈ sh (a + m) N) ∧ ∀ y ∈ sh a N, ∃ x ∈ sh a N, y - nab g x ∈ sh (a + m) N := by
  intro k _ l _ _ R V _ _ _ _ _ _ _ _ g hg N hN hC a m
  induction m with
  | zero =>
    intro _
    refine ⟨fun x hx _ => by simpa using hx, fun y hy => ⟨0, Submodule.zero_mem _, by simpa using hy⟩⟩
  | succ m ih =>
    intro h
    obtain ⟨i1, i2⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    obtain ⟨g1, g2⟩ := graded R hg hN.1 hC (a + m) (h m (Nat.lt_succ_self m))
    rw [Nat.cast_succ, ← add_assoc]
    refine ⟨fun x hx hx' => g1 x (i1 x hx (sh_succ_le _ _ hx')) hx', fun y hy => ?_⟩
    obtain ⟨x, hx, hx'⟩ := i2 y hy
    obtain ⟨z, hz, hz'⟩ := g2 _ hx'
    refine ⟨x + z, Submodule.add_mem _ hx (sh_add_le a m N hz), ?_⟩
    rw [map_add, ← sub_sub]; exact hz'
end GlobalTheory.PhiGam.Window
