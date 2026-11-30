-- Prove2me | solution 1 for GlobalTheory.HeckeIso.graph_of_fixed_graph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:07:54.759986+00:00
-- url     : https://prove2.me/submissions/d0a29278-4aac-44b8-a729-49843d50dc29

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph
import Theorems.hex_40.hex_82.Thm_GlobalTheory_HeckeIso_exists_avg
import Theorems.hex_9b.hex_dc.Thm_GlobalTheory_HeckeIso_rho_mul
import Theorems.hex_d1.hex_e0.Thm_GlobalTheory_HeckeIso_stable_all
import Theorems.hex_49.hex_4b.Thm_GlobalTheory_HeckeIso_eq_zero_of_avg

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
    {S₁ S₂ : Submodule ℂ V} (h₁ : Irr ρ S₁) (h₂ : Irr ρ S₂) (n₁ : fixIn ρ J S₁ ≠ ⊥) (n₂ : fixIn ρ J S₂ ≠ ⊥)
    (X : Submodule ℂ (V × V)) (hX0 : X ≠ ⊥) (hXm : ∀ z ∈ X, z.1 ∈ fixIn ρ J S₁ ∧ z.2 ∈ fixIn ρ J S₂)
    (hX : ∀ v, ∀ c ∈ locAlg ρ (Gv v) (Gc v) ⊓ fixAlg ρ J, ∀ z ∈ X, (c z.1, c z.2) ∈ X)
    (i₁ : ∀ u, ((0 : V), u) ∈ X → u = 0) (i₂ : ∀ u, (u, (0 : V)) ∈ X → u = 0) :
    ∃ W, IsGraph ρ ⊤ S₁ S₂ W := by
  obtain ⟨P, hP⟩ := exists_avg ρ J horb
  have hall := stable_all H horb hP X (fun z hz => ⟨(hXm z hz).1.2, (hXm z hz).2.2⟩) hX
  let W : Submodule ℂ (V × V) :=
    { carrier := {z | (z.1 ∈ S₁ ∧ z.2 ∈ S₂) ∧ ∀ g, (P (ρ g z.1), P (ρ g z.2)) ∈ X}
      zero_mem' := ⟨⟨S₁.zero_mem, S₂.zero_mem⟩, fun x => by
        simp only [Prod.fst_zero, Prod.snd_zero, map_zero]; exact X.zero_mem⟩
      add_mem' := fun ha hb => ⟨⟨S₁.add_mem ha.1.1 hb.1.1, S₂.add_mem ha.1.2 hb.1.2⟩, fun x => by
        simpa using X.add_mem (ha.2 x) (hb.2 x)⟩
      smul_mem' := fun c a ha => ⟨⟨S₁.smul_mem c ha.1.1, S₂.smul_mem c ha.1.2⟩, fun x => by
        simpa using X.smul_mem c (ha.2 x)⟩ }
  have hXW : X ≤ W := fun z hz => ⟨⟨(hXm z hz).1.1, (hXm z hz).2.1⟩, fun g => hall g z hz⟩
  refine ⟨W, fun h => hX0 (le_bot_iff.1 (h ▸ hXW)), fun z hz => hz.1, fun g _ z hz =>
    ⟨⟨h₁.stab g _ hz.1.1, h₂.stab g _ hz.1.2⟩, fun x => by
      simp only [← rho_mul]; exact hz.2 _⟩, fun u hu => ?_, fun u hu => ?_⟩
  · exact eq_zero_of_avg hP h₂ n₂ hu.1.2 fun g => i₁ _ (by simpa using hu.2 g)
  · exact eq_zero_of_avg hP h₁ n₁ hu.1.1 fun g => i₂ _ (by simpa using hu.2 g)
end GlobalTheory.HeckeIso
