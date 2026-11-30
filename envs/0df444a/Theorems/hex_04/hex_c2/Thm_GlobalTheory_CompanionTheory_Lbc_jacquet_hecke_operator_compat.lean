-- Prove2me | Theorems.hex_04.hex_c2.Thm_GlobalTheory_CompanionTheory_Lbc_jacquet_hecke_operator_compat
-- name    : GlobalTheory.CompanionTheory.Lbc.jacquet_hecke_operator_compat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:55:06.656989+00:00
-- url     : https://prove2.me/theorems/04c2815b-70e0-5352-b373-2c93e45a7f1e
-- title:
--   Lbc: jacquet hecke operator compat
-- statement:
--   The Lbc construction uses the jacquet hecke operator compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetHeckeCompatHolds.lean#L9-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetHeckeCompatHolds.lean#L9-L34

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_e3.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantIwahoriCosetRepsStatement
import Definitions.hex_fd.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorCosetSumStatement
import Definitions.hex_37.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetHeckeCompatHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Lbc

theorem GlobalTheory.CompanionTheory.Lbc.jacquet_hecke_operator_compat : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k], PositivityTheory.Lbc.C2 k := by sorry
