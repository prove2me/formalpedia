-- Prove2me | solution 1 for Formalism.ExponentWindows.E.JumpSetWindowBounds.kappa_of_kappa_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:28:19.24814+00:00
-- url     : https://prove2.me/submissions/7345f31b-4585-4d90-9b64-a838e5bf5b77

import Mathlib
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_cb.hex_8b.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Rounding
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Definitions.hex_a7.hex_bb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFinal
import Theorems.hex_ce.hex_4b.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_inWindows3
import Theorems.hex_d4.hex_8a.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_exponent_window_subset_long
import Theorems.hex_1d.hex_06.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_fourth_window_abs_le
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.JumpSetWindowBounds
open PowerSeries
namespace Formalism.ExponentWindows.E.JumpSetWindowBounds
theorem _root_.solution {ell g G₀ Sz η hh : ℕ} {kind : ℕ → Kind} {b : ℕ → ℕ} (hG : G₀ ≤ g)
    (hS : Sz ≤ g) (hη : η ≤ g) (hg : g ≤ hh)
    (hb : ∀ s < ell, kind s ≠ Kind.thin → b s + Sz ≤ hh) {t₀ t₁ : ℕ}
    (ht : ∀ s < ell, s ≠ t₀ → s ≠ t₁ → kind s = Kind.thin) :
    InWindows (wideWindows ell g G₀ Sz η kind b) 3
      ![-(2 * (g : ℤ)), st4 (kind t₀) g Sz (b t₀), st4 (kind t₁) g Sz (b t₁)]
      ![3 * g, 2 * g, 2 * g] (2 * hh) := by
  apply inWindows3
  intro i hi
  obtain ⟨s, hs, his⟩ := Finset.mem_biUnion.1 hi
  rw [Finset.mem_range] at hs
  refine ⟨?_, fourth_window_abs_le hG hη hg (hb s hs) his⟩
  have hw := exponent_window_subset_long (by exact_mod_cast hG) (by exact_mod_cast hS) (by exact_mod_cast hη) his
  push_cast
  rcases hw with h | h
  · exact Or.inl h
  · by_cases h0 : s = t₀
    · subst h0
      exact Or.inr (Or.inl h)
    · by_cases h1 : s = t₁
      · subst h1
        exact Or.inr (Or.inr h)
      · rw [ht s hs h0 h1] at h
        refine Or.inl ⟨h.1, ?_⟩
        have := h.2
        simp only [st4] at this
        omega
end Formalism.ExponentWindows.E.JumpSetWindowBounds
