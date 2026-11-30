-- Prove2me | solution 1 for GlobalTheory.Published.SiegelKlingenDeligneRibet.exists_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:18:09.273267+00:00
-- url     : https://prove2.me/submissions/b82a6c5d-9f57-40f1-b693-e82a0b8acd79

import Mathlib
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Theorems.hex_ef.hex_78.Thm_GlobalTheory_RayZeta_powMod_ne_bot
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes
open GlobalTheory GlobalTheory.Published
open GlobalTheory.RayZeta
namespace GlobalTheory.Published
namespace SiegelKlingenDeligneRibet
theorem _root_.solution (h : SiegelKlingenDeligneRibet) (F : Type) [Field F] [NumberField F]
    [IsTotallyReal F] (l : ℕ) [hl : Fact l.Prime] {n : ℕ} (hn : 1 ≤ n) {ε : Ideal (𝓞 F) → ℚ} (hε : IsRayFun (powMod F l n) ε)
    (hZ : ∀ I, CoprimeTo F (powMod F l n) I → InZl l (ε I)) {𝔠 : Ideal (𝓞 F)} (hc : CoprimeTo F (powMod F l n) 𝔠) {k : ℕ}
    (hk : 1 ≤ k) : ∃ r r' : ℚ, IsRayValue (powMod F l n) ε k r ∧ IsRayValue (powMod F l n) (translate 𝔠 ε) k r' ∧
      InZl l (r - (Ideal.absNorm 𝔠 : ℚ) ^ k * r') := by
  obtain ⟨L, hL, e⟩ := h.1 F _ (powMod_ne_bot hl.out.ne_zero n) ε hε
  obtain ⟨L', hL', e'⟩ := h.1 F _ (powMod_ne_bot hl.out.ne_zero n) _ (hε.translate hc)
  obtain ⟨r, hr⟩ := e k hk
  obtain ⟨r', hr'⟩ := e' k hk
  exact ⟨r, r', ⟨L, hL, hr⟩, ⟨L', hL', hr'⟩, h.2 F l n hn ε hε hZ 𝔠 hc k hk r r' ⟨L, hL, hr⟩ ⟨L', hL', hr'⟩⟩
end SiegelKlingenDeligneRibet
end GlobalTheory.Published
