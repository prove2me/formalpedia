-- Prove2me | solution 1 for GlobalTheory.HeckeIso.stable_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:38:36.03101+00:00
-- url     : https://prove2.me/submissions/3a6c662a-a717-4630-88c6-0a600d98d07c

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph
import Theorems.hex_40.hex_82.Thm_GlobalTheory_HeckeIso_exists_avg
import Theorems.hex_99.hex_4e.Thm_GlobalTheory_HeckeIso_IsAvg_avg_avg
import Theorems.hex_9b.hex_dc.Thm_GlobalTheory_HeckeIso_rho_mul
import Theorems.hex_e6.hex_9e.Thm_GlobalTheory_HeckeIso_rho_mem_locAlg
import Theorems.hex_72.hex_72.Thm_GlobalTheory_HeckeIso_avg_mem_locAlg
import Theorems.hex_37.hex_95.Thm_GlobalTheory_HeckeIso_avg_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeIso
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {ρ : G →* Module.End ℂ V}
variable {ι : Type} (ρ : G →* Module.End ℂ V) (Gv Gc : ι → Subgroup G) (J : Subgroup G)
variable {ρ Gv Gc J}
namespace GlobalTheory.HeckeIso
theorem _root_.solution (H : PlaceSys Gv Gc J) (horb : ∀ x, ((fun k => ρ k x) '' (J : Set G)).Finite)
    {P : Module.End ℂ V} (hP : IsAvg ρ J P) (X : Submodule ℂ (V × V))
    (hXf : ∀ z ∈ X, (∀ k ∈ J, ρ k z.1 = z.1) ∧ ∀ k ∈ J, ρ k z.2 = z.2)
    (hX : ∀ v, ∀ c ∈ locAlg ρ (Gv v) (Gc v) ⊓ fixAlg ρ J, ∀ z ∈ X, (c z.1, c z.2) ∈ X) (g : G) :
    ∀ z ∈ X, (P (ρ g z.1), P (ρ g z.2)) ∈ X := by
  refine H.ind (fun g => ∀ z ∈ X, (P (ρ g z.1), P (ρ g z.2)) ∈ X) (fun k hk z hz => ?_)
    (fun v x hx y hy ih z hz => ?_) g
  · rw [(hXf z hz).1 k hk, (hXf z hz).2 k hk, hP.self _ (hXf z hz).1, hP.self _ (hXf z hz).2]
    exact hz
  · obtain ⟨Pv, hPv⟩ := exists_avg ρ (Gv v ⊓ J) fun x => (horb x).subset (Set.image_mono fun k hk => hk.2)
    obtain ⟨Q, hQ⟩ := exists_avg ρ (Gc v ⊓ J) fun x => (horb x).subset (Set.image_mono fun k hk => hk.2)
    have hc' : ∀ x ∈ Gc v, ∀ y ∈ Gv v, x * y = y * x := fun x hx y hy => (H.comm v y hy x hx).symm
    have hJ' : ∀ k ∈ J, ∃ x ∈ Gc v ⊓ J, ∃ y ∈ Gv v ⊓ J, k = x * y := fun k hk => by
      obtain ⟨a, ha, b, hb, e⟩ := H.decJ v k hk
      exact ⟨b, hb, a, ha, e.trans (H.comm v a ha.1 b hb.1)⟩
    have hfx : ∀ f, (∀ k ∈ J, ρ k f = f) → ∀ k ∈ J, ρ k (Pv (ρ x f)) = Pv (ρ x f) := fun f hf =>
      avg_fixed (H.comm v) (H.decJ v) hPv fun b hb => by
        rw [← rho_mul, ← H.comm v x hx b hb.1, rho_mul, hf b hb.2]
    have hmem : Pv * ρ x ∈ locAlg ρ (Gv v) (Gc v) ⊓ fixAlg ρ J :=
      ⟨mul_mem (avg_mem_locAlg (H.comm v) inf_le_left hPv) (rho_mem_locAlg (H.comm v) hx), hfx⟩
    have key : ∀ f, (∀ k ∈ J, ρ k f = f) → P (ρ (x * y) f) = (Pv * ρ x) (P (ρ y f)) := by
      intro f hf
      have e1 : ∀ k ∈ J, ρ k (Q (ρ y f)) = Q (ρ y f) := avg_fixed hc' hJ' hQ fun a ha => by
        rw [← rho_mul, H.comm v a ha.1 y hy, rho_mul, hf a ha.2]
      have e2 : P (ρ y f) = Q (ρ y f) := by rw [← hP.avg_avg hQ inf_le_right, hP.self _ e1]
      rw [rho_mul, ← hP.avg_avg hQ inf_le_right, (avg_mem_locAlg hc' inf_le_left hQ).1 x hx, e2,
        Module.End.mul_apply, ← hP.avg_avg hPv inf_le_right, hP.self _ (hfx _ e1)]
    rw [key _ (hXf z hz).1, key _ (hXf z hz).2]
    exact hX v _ hmem _ (ih z hz)
end GlobalTheory.HeckeIso
