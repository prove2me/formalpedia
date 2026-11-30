-- Prove2me | Theorems.hex_1a.hex_bd.Thm_DiscreteGroups_sglob_Stick_natCast_not_mem_of_dvd
-- name    : DiscreteGroups.sglob.Stick.natCast_not_mem_of_dvd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:36:44.087745+00:00
-- url     : https://prove2.me/theorems/1abd9907-8cb3-5cf0-94e4-0c3b1b5462ca
-- title:
--   Stick: nat Cast not mem of dvd
-- statement:
--   The Stick construction uses the nat Cast not mem of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickTeich.lean#L44-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickTeich.lean#L44-L60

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

theorem DiscreteGroups.sglob.Stick.natCast_not_mem_of_dvd {A : Type*} [CommRing A] (P : Ideal A) [P.IsPrime] {k : Type*}
    [Field k] [Fintype k] (ι : k →+* A ⧸ P) {n : ℕ} (hn : n ∣ Fintype.card k - 1) :
    (n : A) ∉ P := by sorry
