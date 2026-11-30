-- Prove2me | Theorems.hex_16.hex_e2.Thm_DiscreteGroups_sglob_Stick_isPrimitiveRoot_mk
-- name    : DiscreteGroups.sglob.Stick.isPrimitiveRoot_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:36:25.286396+00:00
-- url     : https://prove2.me/theorems/16e2bfbe-0724-5b33-9e2b-412d06554746
-- title:
--   Stick: is Primitive Root mk
-- statement:
--   The Stick construction uses the is Primitive Root mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickTeich.lean#L62-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickTeich.lean#L62-L68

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

theorem DiscreteGroups.sglob.Stick.isPrimitiveRoot_mk {A : Type*} [CommRing A] [IsDomain A] (P : Ideal A) {n : ℕ}
    (hn : (n : A) ∉ P) {μ : A} (hμ : IsPrimitiveRoot μ n) :
    IsPrimitiveRoot (Ideal.Quotient.mk P μ) n := by sorry
