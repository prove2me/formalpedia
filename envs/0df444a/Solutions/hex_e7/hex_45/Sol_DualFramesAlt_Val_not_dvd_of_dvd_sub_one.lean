-- Prove2me | solution 1 for DualFramesAlt.Val.not_dvd_of_dvd_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:10:36.03557+00:00
-- url     : https://prove2.me/submissions/35d5b195-585c-4123-9464-7519571ece67

import Mathlib
import Definitions.hex_bc.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SumIocPadicValNatAddFactorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace DualFramesAlt.Val
open scoped BigOperators
section SlopeTestRemainingChoices
variable {p : ℕ} [hp : Fact p.Prime]
private theorem prime_prime_padicInt : Prime (p : ℤ_[p]) := PadicInt.irreducible_p.prime
end SlopeTestRemainingChoices
end DualFramesAlt.Val
end

set_option autoImplicit false
open DualFramesAlt DualFramesAlt.Val
open scoped BigOperators
variable {p : ℕ} [hp : Fact p.Prime]
namespace DualFramesAlt.Val
theorem _root_.solution {u : ℤ_[p]} (h : (p : ℤ_[p]) ∣ u - 1) : ¬ (p : ℤ_[p]) ∣ u := by
  intro hu
  have h1 : (p : ℤ_[p]) ∣ 1 := by simpa using dvd_sub hu h
  exact prime_prime_padicInt.not_unit (isUnit_of_dvd_one h1)
end DualFramesAlt.Val
