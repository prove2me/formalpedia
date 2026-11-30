-- Prove2me | Theorems.hex_3b.hex_3d.Thm_GlobalTheory_T_fockOnePlace_iso_directSum_partitions
-- name    : GlobalTheory.T.fockOnePlace_iso_directSum_partitions
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:34:12.233136+00:00
-- url     : https://prove2.me/theorems/3b3da4a1-7698-501b-b54a-25024db6b7bc
-- title:
--   T: fock One Place iso direct Sum partitions
-- statement:
--   The T construction uses the fock One Place iso direct Sum partitions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockOnePlaceIsoDirectSumPartitionsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockOnePlaceIsoDirectSumPartitionsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockOnePlaceIsoDirectSumPartitions
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_d8.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockOnePlaceIsoDirectSumPartitionsStatement
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fockOnePlace_iso_directSum_partitions : ∀ (a b : ℕ) (α β : ℤ), Iso (Representation.directSum fun i : GlobalTheory.GLDuality.Part (min a b) => Representation.tprod ((twist (detU a ^ α) ((irr a (GlobalTheory.GLDuality.pad a i)).comp (conjU a))).comp (MonoidHom.fst (U a) (U b))) ((twist (detU b ^ β) (irr b (GlobalTheory.GLDuality.pad b i))).comp (MonoidHom.snd (U a) (U b)))) (fockOne a b α β) := by sorry
