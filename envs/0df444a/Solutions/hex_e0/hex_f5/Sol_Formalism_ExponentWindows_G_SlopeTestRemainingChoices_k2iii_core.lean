-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.k2iii_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:44:03.151169+00:00
-- url     : https://prove2.me/submissions/a32ca2ec-233f-46d6-a977-9909ed1a78c6

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_c7.hex_25.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_sub
import Theorems.hex_56.hex_d3.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_grd
import Theorems.hex_d4.hex_1b.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_cst_zero
import Theorems.hex_5c.hex_a2.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_cst_ne
import Theorems.hex_00.hex_f6.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_mem_Xi
import Theorems.hex_3c.hex_66.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_gam
import Theorems.hex_59.hex_88.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_Ti_zero
import Theorems.hex_ec.hex_21.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_k2iii_ne
import Theorems.hex_01.hex_4c.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_k2iii_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.SlopeTestRemainingChoices
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (Lev : Level LL Ks Δ) (ℓ s : ℕ) (hℓ : 0 < ℓ) (h1 : Lev.FiniteOrderFixed ℓ s) (hV : Lev.FactV)
    (X' : ℤ → Submodule LL D) (f : Amb LL Ks D) (hinv : ∀ j, Lev.δ j f - f ∈ Xi Ks X')
    (h : Lev.γ f - f ∈ Xi Ks X') : ∃ d : D, f - cstD Ks d ∈ Xi Ks X' := by
  have hγi : ∀ i, Ti Lev D i (cf f i) - cf f i ∈ (X' i).baseChange Ks := by
    intro i
    have := (mem_Xi.mp h) i
    rwa [cf_sub, cf_gam] at this
  have hδ0 : ∀ j, tD D (Lev.τ j) (cf f 0) - cf f 0 ∈ (X' 0).baseChange Ks := by
    intro j
    have := (mem_Xi.mp (hinv j)) 0
    rw [cf_sub, show Lev.δ j f = grd (Lev.τ j) (Lev.a j) f from rfl, cf_grd] at this
    simpa using this
  have hσ0 : tD D Lev.σ (cf f 0) - cf f 0 ∈ (X' 0).baseChange Ks := by
    have := hγi 0
    rwa [Ti_zero] at this
  obtain ⟨d, hd⟩ := k2iii_zero Lev ℓ s h1 (X' 0) (cf f 0) hδ0 hσ0
  refine ⟨d, mem_Xi.mpr fun i => ?_⟩
  rw [cf_sub]
  by_cases hi : i = 0
  · subst hi
    rw [cf_cst_zero]
    exact hd
  · rw [cf_cst_ne d hi, sub_zero]
    exact k2iii_ne Lev ℓ s hℓ h1 hV (X' i) i hi (cf f i) (hγi i)
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
