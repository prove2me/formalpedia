-- Prove2me | Theorems.hex_35.hex_62.Thm_P2M_Formalism_BasicNotions_padicValNat_minkM__649f826588d3
-- name    : P2M_Formalism_BasicNotions_padicValNat_minkM__649f826588d3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:55:40.943526+00:00
-- url     : https://prove2.me/theorems/3562dca5-4a2b-5788-bdfc-54f685c9dca2
-- title:
--   P2 M Formalism Basic Notions padic Val Nat mink M  649f826588d3: P2 M Formalism Basic Notions padic Val Nat mink M  649f826588d3
-- statement:
--   The P2 M Formalism Basic Notions padic Val Nat mink M  649f826588d3 construction uses the P2 M Formalism Basic Notions padic Val Nat mink M  649f826588d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/MinkMEqMinkowskiNumber.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/MinkMEqMinkowskiNumber.lean#L63-L65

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

theorem P2M_Formalism_BasicNotions_padicValNat_minkM__649f826588d3 (n p K : ℕ) (hp : p.Prime) (hK : n + 1 ≤ K) :
    padicValNat p (minkM n) = ∑ i ∈ Finset.range K, n / (p ^ i * (p - 1)) := by sorry

alias «Formalism».«BasicNotions».«padicValNat_minkM'» := P2M_Formalism_BasicNotions_padicValNat_minkM__649f826588d3
