-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContD.pow_dvd_of_dvd_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:46:43.148015+00:00
-- url     : https://prove2.me/submissions/d306c053-f382-4338-ba9f-3e1f92819ebe

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Theorems.hex_cc.hex_8d.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContD_C_ne_zero
import Theorems.hex_98.hex_a6.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContD_prime_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace ContD
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {g : O⟦X⟧} (hg : ¬ C ϖ ∣ g) (s : ℕ) :
    ∀ G : O⟦X⟧, C ϖ ^ s ∣ g * G → C ϖ ^ s ∣ G := by
  induction s with
  | zero => intro G _; simp
  | succ s ih =>
    intro G hG
    have hp := ContD.prime_C hϖ
    have h1 : C ϖ ∣ G :=
      (hp.dvd_or_dvd (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero s)) hG)).resolve_left hg
    obtain ⟨G', rfl⟩ := h1
    have h2 : C ϖ ^ s ∣ g * G' := by
      obtain ⟨Q, hQ⟩ := hG
      refine ⟨Q, mul_left_cancel₀ (ContD.C_ne_zero hϖ) ?_⟩
      rw [pow_succ] at hQ
      linear_combination hQ
    obtain ⟨R, hR⟩ := ih G' h2
    exact ⟨R, by rw [hR, pow_succ]; ring⟩
end ContD
end Formalism.MainNotions.N.FrobeniusPowerSeries
