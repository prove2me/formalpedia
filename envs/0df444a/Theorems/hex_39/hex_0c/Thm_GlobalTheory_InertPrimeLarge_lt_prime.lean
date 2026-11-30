-- Prove2me | Theorems.hex_39.hex_0c.Thm_GlobalTheory_InertPrimeLarge_lt_prime
-- name    : GlobalTheory.InertPrimeLarge.lt_prime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:04:15.616938+00:00
-- url     : https://prove2.me/theorems/390c3343-4c92-54cb-a3d9-713071b85c3b
-- title:
--   Inert Prime Large: lt prime
-- statement:
--   The Inert Prime Large construction uses the lt prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LtPrime.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LtPrime.lean#L8-L14

import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_8e.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LtPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.InertPrimeLarge

theorem GlobalTheory.InertPrimeLarge.lt_prime : ∀ {D : D7} (L : SizeData₂ D) (l : ℕ), l.Prime → l ≠ 2 →
    jacobiSym (-(D.host.d : ℤ)) l ≠ 1 → L.sc.x ^ (L.sc.ez / 5) < l := by sorry
