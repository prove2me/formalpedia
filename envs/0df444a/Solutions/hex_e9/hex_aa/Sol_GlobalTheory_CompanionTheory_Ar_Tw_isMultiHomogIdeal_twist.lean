-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Tw.isMultiHomogIdeal_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:56:09.495003+00:00
-- url     : https://prove2.me/submissions/f705d83c-18ab-4ce6-8341-d5503fbdabe9

import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_c1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistIsMultiHomogIdeal
import Theorems.hex_55.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_Tw_isMultiHomog_inc
import Theorems.hex_9d.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_Tw_isMultiHomog_quad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
namespace GlobalTheory.CompanionTheory.Ar.Tw
theorem _root_.solution (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (p : ℕ)
    (W : Ideal (MRing ι)) (hW : IsMultiHomogIdeal W) : IsMultiHomogIdeal (twist p W) := by
  obtain ⟨S, hS, rfl⟩ := hW
  refine ⟨(inc '' S) ∪ {quad p}, ?_, ?_⟩
  · rintro f (⟨g, hg, rfl⟩ | hf)
    · obtain ⟨a, ha⟩ := hS g hg
      exact ⟨_, isMultiHomog_inc ha⟩
    · rw [Set.mem_singleton_iff] at hf
      subst hf
      exact ⟨_, isMultiHomog_quad p⟩
  · rw [twist, Ideal.map_span, Ideal.span_union]
end GlobalTheory.CompanionTheory.Ar.Tw
