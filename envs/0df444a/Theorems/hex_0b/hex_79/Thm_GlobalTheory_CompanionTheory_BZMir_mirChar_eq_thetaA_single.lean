-- Prove2me | Theorems.hex_0b.hex_79.Thm_GlobalTheory_CompanionTheory_BZMir_mirChar_eq_thetaA_single
-- name    : GlobalTheory.CompanionTheory.BZMir.mirChar_eq_thetaA_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:03:07.636057+00:00
-- url     : https://prove2.me/theorems/0b796e2b-c63f-5d33-88fa-33691ea8d9c5
-- title:
--   BZMir: mir Char eq theta A single
-- statement:
--   The BZMir construction uses the mir Char eq theta A single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicCharacterEq.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicCharacterEq.lean#L8-L14

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_21.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCharacterEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMir

theorem GlobalTheory.CompanionTheory.BZMir.mirChar_eq_thetaA_single (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] : GlobalTheory.BZMir.Fun.MirCharEq k := by sorry
