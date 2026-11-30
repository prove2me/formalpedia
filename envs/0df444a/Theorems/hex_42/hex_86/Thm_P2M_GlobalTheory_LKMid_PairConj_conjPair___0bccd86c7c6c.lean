-- Prove2me | Theorems.hex_42.hex_86.Thm_P2M_GlobalTheory_LKMid_PairConj_conjPair___0bccd86c7c6c
-- name    : P2M_GlobalTheory_LKMid_PairConj_conjPair___0bccd86c7c6c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:46:23.245031+00:00
-- url     : https://prove2.me/theorems/4286c590-1599-55e7-b5f2-36aa3319a787
-- title:
--   P2 M Global Theory LKMid Pair Conj conj Pair   0bccd86c7c6c: P2 M Global Theory LKMid Pair Conj conj Pair   0bccd86c7c6c
-- statement:
--   The P2 M Global Theory LKMid Pair Conj conj Pair   0bccd86c7c6c construction uses the P2 M Global Theory LKMid Pair Conj conj Pair   0bccd86c7c6c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugatePairRelated.lean#L115-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugatePairRelated.lean#L115-L116

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePairRelated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKMid GlobalTheory.LKMid.PairConj
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p)
variable {G}

theorem P2M_GlobalTheory_LKMid_PairConj_conjPair___0bccd86c7c6c (P : Pair G) (y : G.Cˣ) :
    (((conjPair P y).β : G.Cˣ) : G.C) = (y : G.C) * P.β * sh G y := by sorry

alias «GlobalTheory».«LKMid».«PairConj».«conjPair_β» := P2M_GlobalTheory_LKMid_PairConj_conjPair___0bccd86c7c6c
