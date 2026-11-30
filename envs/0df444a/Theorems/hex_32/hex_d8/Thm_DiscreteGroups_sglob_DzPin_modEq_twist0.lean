-- Prove2me | Theorems.hex_32.hex_d8.Thm_DiscreteGroups_sglob_DzPin_modEq_twist0
-- name    : DiscreteGroups.sglob.DzPin.modEq_twist0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:13:54.836202+00:00
-- url     : https://prove2.me/theorems/32d8e460-e014-5073-993b-5dc2baf94887
-- title:
--   Dz Pin: mod Eq twist0
-- statement:
--   The Dz Pin construction uses the mod Eq twist0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzPinA.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzPinA.lean#L28-L30

import Mathlib
import Definitions.hex_f9.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValMain
import Definitions.hex_2c.hex_ef.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzPin

theorem DiscreteGroups.sglob.DzPin.modEq_twist0 {N t u k : ℕ} (htu : t * u ≡ 1 [MOD N]) : t * (u * k % N) ≡ k [MOD N] := by sorry
