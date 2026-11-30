-- Prove2me | Theorems.hex_29.hex_9a.Thm_GlobalTheory_IdemConstRank_rank_eq_rootMultiplicity
-- name    : GlobalTheory.IdemConstRank.rank_eq_rootMultiplicity
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:05:23.851667+00:00
-- url     : https://prove2.me/theorems/299a0ac9-40c1-57c5-bb8a-bd1dfb81c01b
-- title:
--   Idem Const Rank: rank eq root Multiplicity
-- statement:
--   The Idem Const Rank construction uses the rank eq root Multiplicity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IdempotentRankConstOfCharpolyInLocalFunctions.lean#L67-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IdempotentRankConstOfCharpolyInLocalFunctions.lean#L67-L80

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Definitions.hex_75.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentRankConstOfCharpolyInLocalFunctions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.SpanRing Polynomial
open GlobalTheory GlobalTheory.IdemConstRank

theorem GlobalTheory.IdemConstRank.rank_eq_rootMultiplicity {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) O) (h : M * M = M) :
    (M.map (toFr O)).rank = rootMultiplicity 1 (M.charpoly.map (IsLocalRing.residue O)) := by sorry
