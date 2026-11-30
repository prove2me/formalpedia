-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.trace_sum_descends_to_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:09:06.034864+00:00
-- url     : https://prove2.me/submissions/7b57e4e0-7e93-4a67-8db1-170a3f942ae7

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_3a.hex_9b.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_tD_pow
import Theorems.hex_f6.hex_5e.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_tD_comm
import Theorems.hex_c4.hex_be.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_sum_pow_fix
import Theorems.hex_3f.hex_4d.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_iter_of_le
import Theorems.hex_6c.hex_12.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_exists_const_mem
import Theorems.hex_0f.hex_13.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_fixed_all
import Theorems.hex_de.hex_b1.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_sum_mem_bc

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
theorem _root_.solution (Lev : Level LL Ks Δ) (ℓ s E : ℕ) (h1 : Lev.FiniteOrderFixed ℓ s) (hd : Lev.PhiGammaCommute) (hE : s ≤ E)
    (X : Submodule LL D) (v : Ks ⊗[LL] D) (hv : v ∈ X.baseChange Ks)
    (hτ : ∀ j, tD D (Lev.τ j) v = v) :
    ∃ d ∈ X, (∑ k ∈ Finset.range (ℓ ^ E), (tD D Lev.σ ^ k) v) = (1 : Ks) ⊗ₜ[LL] d := by
  have hN : tD D Lev.σ ^ (ℓ ^ E) = 1 := tD_pow Lev.σ (ℓ ^ E) (iter_of_le Lev.σ ℓ s E h1.1 hE)
  have hσS : tD D Lev.σ (∑ k ∈ Finset.range (ℓ ^ E), (tD D Lev.σ ^ k) v) =
      ∑ k ∈ Finset.range (ℓ ^ E), (tD D Lev.σ ^ k) v := sum_pow_fix (tD D Lev.σ) (ℓ ^ E) hN v
  have hcomm : ∀ j (k : ℕ) (w : Ks ⊗[LL] D),
      tD D (Lev.τ j) ((tD D Lev.σ ^ k) w) = (tD D Lev.σ ^ k) (tD D (Lev.τ j) w) := by
    intro j k
    induction k with
    | zero => intro w; rw [pow_zero]; rfl
    | succ k ih =>
      intro w
      rw [pow_succ']
      show tD D (Lev.τ j) (tD D Lev.σ ((tD D Lev.σ ^ k) w)) =
        tD D Lev.σ ((tD D Lev.σ ^ k) (tD D (Lev.τ j) w))
      rw [← ih, tD_comm (Lev.τ j) Lev.σ (fun x => (hd j x).symm)]
  have hτS : ∀ j, tD D (Lev.τ j) (∑ k ∈ Finset.range (ℓ ^ E), (tD D Lev.σ ^ k) v) =
      ∑ k ∈ Finset.range (ℓ ^ E), (tD D Lev.σ ^ k) v := by
    intro j
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcomm, hτ j]
  obtain ⟨w, hw⟩ := fixed_all Lev ℓ s h1 _ hσS hτS
  have hmem : (1 : Ks) ⊗ₜ[LL] w ∈ X.baseChange Ks := by
    rw [← hw]
    exact sum_mem_bc Lev.σ _ X hv
  obtain ⟨d, hdX, hdeq⟩ := exists_const_mem X w hmem
  exact ⟨d, hdX, hw.trans hdeq⟩
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
