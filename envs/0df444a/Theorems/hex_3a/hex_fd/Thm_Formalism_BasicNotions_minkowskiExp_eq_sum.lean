-- Prove2me | Theorems.hex_3a.hex_fd.Thm_Formalism_BasicNotions_minkowskiExp_eq_sum
-- name    : Formalism.BasicNotions.minkowskiExp_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:24:12.796368+00:00
-- url     : https://prove2.me/theorems/3afd386f-0d7b-50ae-b0af-d2a07b0c5635
-- title:
--   Basic Notions: minkowski Exp eq sum
-- statement:
--   The Basic Notions construction uses the minkowski Exp eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/MinkMEqMinkowskiNumber.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/MinkMEqMinkowskiNumber.lean#L39-L47

import Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_0d.hex_76.Def_Formalism_FlagUnipotentLattices_CardSubmodulesAndLinearEquivBounds
import Definitions.hex_57.hex_ac.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_MinkowskiNumberDvdFactorial
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions
open Formalism.HermitianLatticeCounting.S6 (minkowskiM minkowskiExp)

theorem Formalism.BasicNotions.minkowskiExp_eq_sum {n p K : ℕ} (hp : 2 ≤ p) (hK : n + 1 ≤ K) :
    minkowskiExp n p = ∑ i ∈ Finset.range K, n / (p ^ i * (p - 1)) := by sorry
