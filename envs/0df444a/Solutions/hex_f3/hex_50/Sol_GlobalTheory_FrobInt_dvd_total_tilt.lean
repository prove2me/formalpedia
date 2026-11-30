-- Prove2me | solution 1 for GlobalTheory.FrobInt.dvd_total_tilt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:07:41.680647+00:00
-- url     : https://prove2.me/submissions/d7bce659-6cd1-4430-96b3-9ef591fae6aa

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityWittTiltAinf
import Theorems.hex_90.hex_24.Thm_GlobalTheory_FrobInt_sharpRoot_pow_succ
import Theorems.hex_04.hex_c2.Thm_GlobalTheory_FrobInt_dvd_of_sharpRoot_dvd
import Theorems.hex_e4.hex_4b.Thm_GlobalTheory_FrobInt_sharpRoot_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
open GlobalTheory GlobalTheory.FrobInt
open Ideal
variable {p : ℕ} [hp : Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
namespace GlobalTheory.FrobInt
theorem _root_.solution [IsDomain O] [ValuationRing O] (a b : PreTilt O p) : a ∣ b ∨ b ∣ a := by
  by_cases ha : a = 0
  · right; rw [ha]; exact dvd_zero _
  by_cases hb : b = 0
  · left; rw [hb]; exact dvd_zero _
  have key : ∀ a b : PreTilt O p, sharpRoot a 0 ∣ sharpRoot b 0 →
      ∀ n, sharpRoot a n ∣ sharpRoot b n := by
    intro a b h n
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [← sharpRoot_pow_succ a, ← sharpRoot_pow_succ b] at ih
      exact (IsIntegrallyClosed.pow_dvd_pow_iff hp.out.ne_zero).1 ih
  rcases ValuationRing.dvd_total (sharpRoot a 0) (sharpRoot b 0) with h | h
  · exact Or.inl (dvd_of_sharpRoot_dvd a b (sharpRoot_ne_zero a ha) (key a b h))
  · exact Or.inr (dvd_of_sharpRoot_dvd b a (sharpRoot_ne_zero b hb) (key b a h))
end GlobalTheory.FrobInt
