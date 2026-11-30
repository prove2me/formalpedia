-- Prove2me | Theorems.hex_05.hex_96.Thm_GlobalTheory_IdemConstRank_rootMultiplicity_one
-- name    : GlobalTheory.IdemConstRank.rootMultiplicity_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:05:26.940486+00:00
-- url     : https://prove2.me/theorems/05969a5c-0a4a-58c9-84b8-6966f5689c16
-- title:
--   Idem Const Rank: root Multiplicity one
-- statement:
--   The Idem Const Rank construction uses the root Multiplicity one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IdempotentRankConstOfCharpolyInLocalFunctions.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IdempotentRankConstOfCharpolyInLocalFunctions.lean#L58-L65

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

theorem GlobalTheory.IdemConstRank.rootMultiplicity_one {k : Type} [Field k] (a b : ℕ) :
    rootMultiplicity (1 : k) ((X - 1) ^ a * X ^ b) = a := by sorry
