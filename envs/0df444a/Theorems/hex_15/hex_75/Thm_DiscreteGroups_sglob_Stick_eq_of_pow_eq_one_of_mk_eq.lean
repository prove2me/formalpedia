-- Prove2me | Theorems.hex_15.hex_75.Thm_DiscreteGroups_sglob_Stick_eq_of_pow_eq_one_of_mk_eq
-- name    : DiscreteGroups.sglob.Stick.eq_of_pow_eq_one_of_mk_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:36:25.923494+00:00
-- url     : https://prove2.me/theorems/157536ee-ac25-5b2c-afd7-a518d4f894b7
-- title:
--   Stick: eq of pow eq one of mk eq
-- statement:
--   The Stick construction uses the eq of pow eq one of mk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickTeich.lean#L11-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickTeich.lean#L11-L42

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_ac.hex_2c.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickTeich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
open NumberField IsDedekindDomain nonZeroDivisors
universe u

theorem DiscreteGroups.sglob.Stick.eq_of_pow_eq_one_of_mk_eq {A : Type*} [CommRing A] [IsDomain A] (P : Ideal A) {n : ℕ}
    (hn : (n : A) ∉ P) {a b : A} (ha : a ^ n = 1) (hb : b ^ n = 1)
    (h : Ideal.Quotient.mk P a = Ideal.Quotient.mk P b) : a = b := by sorry
