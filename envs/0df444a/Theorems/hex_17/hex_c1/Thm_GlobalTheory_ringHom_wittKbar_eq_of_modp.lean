-- Prove2me | Theorems.hex_17.hex_c1.Thm_GlobalTheory_ringHom_wittKbar_eq_of_modp
-- name    : GlobalTheory.ringHom_wittKbar_eq_of_modp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:48.835178+00:00
-- url     : https://prove2.me/theorems/17c1d92b-f7ab-5c58-8d62-b264ff79c948
-- title:
--   Global Theory: ring Hom witt Kbar eq of modp
-- statement:
--   The Global Theory construction uses the ring Hom witt Kbar eq of modp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RingHomWittAlgClosureEqOfCongrModPrime.lean#L31-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RingHomWittAlgClosureEqOfCongrModPrime.lean#L31-L59

import Mathlib
import Definitions.hex_9a.hex_b8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceIffAdditiveMapsExist
import Definitions.hex_35.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingHomWittAlgClosureEqOfCongrModPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.ringHom_wittKbar_eq_of_modp (p : ℕ) [Fact p.Prime] (n : ℕ) (W : Type) [CommRing W] (hn : 0 < n)
    (h : ∀ x : W, (p : W) ∣ x ^ (p ^ n) - x) (f g : W →+* Formalism.L2.G.Pend.WW p)
    (hfg : ∀ x, (p : Formalism.L2.G.Pend.WW p) ∣ f x - g x) : f = g := by sorry
