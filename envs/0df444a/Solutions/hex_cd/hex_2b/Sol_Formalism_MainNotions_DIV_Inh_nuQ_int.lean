-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nuQ_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:06:48.841507+00:00
-- url     : https://prove2.me/submissions/7de32f82-d365-40c5-bee4-aeae84aad1a6

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
import Theorems.hex_66.hex_93.Thm_Formalism_MainNotions_DIV_Inh_nuE_int
import Theorems.hex_a8.hex_5d.Thm_Formalism_MainNotions_DIV_Inh_nuQ_lt
import Theorems.hex_af.hex_55.Thm_Formalism_MainNotions_DIV_Inh_nuQ_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau)
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (i r : ℕ) (hi : i < D.R.m) (h : r < D.R.N i) : ∃ z : ℤ, nuQ D u τ i r = z := by
  obtain ⟨zi, hzi⟩ := nuE_int D τ i
  by_cases hk : D.R.k ≤ r
  · rw [nuQ_ge D u τ i r hi hk h]
    generalize (r - D.R.k) / (D.R.t + 1) = a
    obtain ⟨za, hza⟩ := nuE_int D τ a
    refine ⟨zi - za - ((i : ℤ) - (a : ℤ)) * ((D.R.t : ℤ) + 1), ?_⟩
    rw [hzi, hza]
    push_cast
    ring
  · have hr : r < D.R.k := not_le.1 hk
    rw [nuQ_lt D u τ i r hr]
    obtain ⟨z, hz⟩ := (D.hcW u τ).u_half ⟨r, hr⟩
    obtain ⟨c, hc⟩ := D.R.t_odd
    have hcq : (D.R.t : ℚ) = 2 * (c : ℚ) + 1 := by exact_mod_cast hc
    refine ⟨z + zi - (D.R.k : ℤ) - (2 * (i : ℤ) + 1) * ((c : ℤ) + 1) + 1 + (r : ℤ), ?_⟩
    rw [hz, hzi, hcq]
    push_cast
    ring
end Formalism.MainNotions.DIV.Inh
