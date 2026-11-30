-- Prove2me | solution 1 for GlobalTheory.HeckeIso.IsGraph.of_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:58:39.323086+00:00
-- url     : https://prove2.me/submissions/24ed0ea4-d3c5-487b-b3b7-63ddafac5cd9

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph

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
variable {C : Submodule ℂ V} {hC : ∀ h, ∀ x ∈ C, ρ h x ∈ C}
namespace GlobalTheory.HeckeIso
namespace IsGraph
theorem _root_.solution {H : Subgroup G} {S₁ S₂ : Submodule ℂ V} {X : Submodule ℂ (C × C)}
    (h : IsGraph (HeckeIso.res ρ C hC) H (S₁.comap C.subtype) (S₂.comap C.subtype) X) :
    IsGraph ρ H S₁ S₂ (X.map (C.subtype.prodMap C.subtype)) where
  ne := by
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.ne
    refine (Submodule.ne_bot_iff _).2 ⟨_, ⟨z, hz, rfl⟩, fun e => hz0 ?_⟩
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  mem := by rintro _ ⟨z, hz, rfl⟩; exact h.mem z hz
  stab := by rintro x hx _ ⟨z, hz, rfl⟩; exact ⟨_, h.stab x hx z hz, rfl⟩
  inj₁ := by
    rintro u ⟨z, hz, e⟩
    have e1 : z.1 = 0 := Subtype.ext (congrArg Prod.fst e)
    have e2 : z.2 = 0 := h.inj₁ _ (by rw [← e1]; exact hz)
    rw [← show (z.2 : V) = u from congrArg Prod.snd e, e2]; rfl
  inj₂ := by
    rintro u ⟨z, hz, e⟩
    have e1 : z.2 = 0 := Subtype.ext (congrArg Prod.snd e)
    have e2 : z.1 = 0 := h.inj₂ _ (by rw [← e1]; exact hz)
    rw [← show (z.1 : V) = u from congrArg Prod.fst e, e2]; rfl
end IsGraph
end GlobalTheory.HeckeIso
