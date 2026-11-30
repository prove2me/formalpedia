-- Prove2me | solution 1 for GlobalTheory.CommDet.kills_drop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:07:11.355163+00:00
-- url     : https://prove2.me/submissions/017f10e7-7ed5-41ac-9381-0d1e161c18d2

import Mathlib
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsStableGraphOfEqualAnnihilators
import Theorems.hex_aa.hex_76.Thm_GlobalTheory_CommDet_kills_scalar
import Theorems.hex_13.hex_0a.Thm_GlobalTheory_CommDet_drop_ne
import Theorems.hex_fa.hex_21.Thm_GlobalTheory_CommDet_drop_self
import Theorems.hex_44.hex_fb.Thm_GlobalTheory_CommDet_map_le_self
import Theorems.hex_9e.hex_57.Thm_GlobalTheory_CommDet_stab_drop
import Theorems.hex_fa.hex_3d.Thm_GlobalTheory_CommDet_orbSpan_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.CommDet
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type}
namespace GlobalTheory.CommDet
theorem _root_.solution {C : ι → Subalgebra ℂ (Module.End ℂ V)} {v : ι} {U : Submodule ℂ V}
    {c₀ : Module.End ℂ V} (hS : Stab C U) (hC : Comm C U) (hI : Irr C U) (hc₀ : c₀ ∈ C v)
    (hne : U.map c₀ ≠ ⊥) (w : ι) (d : Module.End ℂ V) (hd : d ∈ drop C v w) :
    Kills d (U.map c₀) ↔ Kills d U := by
  have hU : U ≠ ⊥ := by
    rintro rfl
    exact hne (Submodule.map_bot _)
  by_cases h : w = v
  · rw [h] at hd
    obtain ⟨r, rfl⟩ := drop_self C v hd
    rw [kills_scalar hne, kills_scalar hU]
  · rw [drop_ne C v h] at hd
    constructor
    · intro hk
      have hsp := orbSpan_eq hS hC hI (map_le_self hS hc₀) (stab_drop hS hC hc₀) hne
      have key : orbSpan C v (U.map c₀) ≤ LinearMap.ker d := by
        rw [orbSpan, Submodule.span_le]
        rintro _ ⟨a, ha, y, hy, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        rw [hC w v h d hd a ha y (map_le_self hS hc₀ hy), hk y hy, map_zero]
      intro x hx
      rw [← hsp] at hx
      exact key hx
    · intro hk x hx
      exact hk x (map_le_self hS hc₀ hx)
end GlobalTheory.CommDet
