-- Prove2me | solution 1 for Formalism.ExponentWindows.prod_dvd_of_coprimeRat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:49:39.893808+00:00
-- url     : https://prove2.me/submissions/c16d92e3-7c7e-4e16-9b65-992463a8e6a8

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Theorems.hex_59.hex_ee.Thm_P2M_Formalism_ExponentWindows_coprimeRat__prod_right_af274c2cf01c
import Theorems.hex_f7.hex_d2.Thm_Formalism_ExponentWindows_dvd_of_dvd_mul_coprimeRat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O]
namespace Formalism.ExponentWindows
theorem _root_.solution (ϖ : O) (S : Finset ℕ) (P : ℕ → PowerSeries O)
    (hs : ∀ s ∈ S, IsSat ϖ (P s)) (hc : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → CoprimeRat ϖ (P s) (P t))
    (Y : PowerSeries O) (hY : ∀ s ∈ S, P s ∣ Y) : (∏ s ∈ S, P s) ∣ Y := by
  classical
  revert hs hc hY
  refine Finset.induction_on S ?_ ?_
  · intro _ _ _; simp
  · intro a S ha ih hs hc hY
    rw [Finset.prod_insert ha]
    have hS : (∏ s ∈ S, P s) ∣ Y := ih (fun s hs' => hs s (Finset.mem_insert_of_mem hs'))
      (fun s hs' t ht' hst => hc s (Finset.mem_insert_of_mem hs') t (Finset.mem_insert_of_mem ht') hst)
      (fun s hs' => hY s (Finset.mem_insert_of_mem hs'))
    obtain ⟨w, hw⟩ := hS
    have hcop : CoprimeRat ϖ (P a) (∏ s ∈ S, P s) :=
      coprimeRat₂_prod_right ϖ (P a) S P (fun t ht => hc a (Finset.mem_insert_self a S) t
        (Finset.mem_insert_of_mem ht) (fun hat => ha (by rw [hat]; exact ht)))
    have hdiv : P a ∣ (∏ s ∈ S, P s) * (C (ϖ ^ 0) * w) := by
      have := hY a (Finset.mem_insert_self a S)
      rw [hw] at this
      simpa using this
    obtain ⟨w', hw'⟩ := dvd_of_dvd_mul_coprimeRat ϖ (P a) _ w (hs a (Finset.mem_insert_self a S)) hcop 0 hdiv
    exact ⟨w', by rw [hw, hw']; ring⟩
end Formalism.ExponentWindows
