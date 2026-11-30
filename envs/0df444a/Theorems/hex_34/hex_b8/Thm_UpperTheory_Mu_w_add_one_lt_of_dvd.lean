-- Prove2me | Theorems.hex_34.hex_b8.Thm_UpperTheory_Mu_w_add_one_lt_of_dvd
-- name    : UpperTheory.Mu.w_add_one_lt_of_dvd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:35:38.479069+00:00
-- url     : https://prove2.me/theorems/34b887ae-fe0d-5551-ae6a-3488bbef1099
-- title:
--   Mu: w add one lt of dvd
-- statement:
--   The Mu construction uses the w add one lt of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RootsOfUnity/WAddOneLtOfDvd.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RootsOfUnity/WAddOneLtOfDvd.lean#L9-L19

import Definitions.hex_66.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_NuRecord
import Definitions.hex_8c.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_WAddOneLtOfDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions
open UpperTheory UpperTheory.Mu
variable {R : Ranks} (H : Host R)

theorem UpperTheory.Mu.w_add_one_lt_of_dvd {p : ℕ} (hp : 1 < p) (h : H.QS * H.q * H.d ∣ p - 1) : Units.torsionOrder H.E + 1 < p := by sorry
