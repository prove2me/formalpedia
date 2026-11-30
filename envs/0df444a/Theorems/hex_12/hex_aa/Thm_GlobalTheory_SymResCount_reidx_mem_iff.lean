-- Prove2me | Theorems.hex_12.hex_aa.Thm_GlobalTheory_SymResCount_reidx_mem_iff
-- name    : GlobalTheory.SymResCount.reidx_mem_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:21:53.558241+00:00
-- url     : https://prove2.me/theorems/12aa41e5-db1f-5474-85a3-ef46b0b205b0
-- title:
--   Sym Res Count: reidx mem iff
-- statement:
--   The Sym Res Count construction uses the reidx mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ConjugateSymmetricUnipotentPattern.lean#L55-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ConjugateSymmetricUnipotentPattern.lean#L55-L72

import Mathlib
import Definitions.hex_96.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPatOne
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_f5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjugateSymmetricUnipotentPattern
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SymResCount
open Formalism.L2.DIV

theorem GlobalTheory.SymResCount.reidx_mem_iff {K : Type} [CommRing K] {r ρ κ : ℕ} (hr : κ + ρ ≤ r) (g : GL (Fin r) K) :
    reidx r ρ κ hr g ∈ unipSym K r ρ κ ↔ GlobalTheory.SymRes.IsPat ρ κ g := by sorry
