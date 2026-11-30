-- Prove2me | Theorems.hex_46.hex_aa.Thm_GlobalTheory_CompanionTheory_DerExhaust_isCompact_intGL
-- name    : GlobalTheory.CompanionTheory.DerExhaust.isCompact_intGL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:38:08.035047+00:00
-- url     : https://prove2.me/theorems/46aa47b3-3fd6-5c6f-bc6d-b045cdd15406
-- title:
--   Der Exhaust: is Compact int GL
-- statement:
--   The Der Exhaust construction uses the is Compact int GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentFiniteSetCompactSubgroup.lean#L55-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentFiniteSetCompactSubgroup.lean#L55-L69

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_1f.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentFiniteSetCompactSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir ValuativeRel
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DerExhaust
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.DerExhaust.isCompact_intGL (N : ℕ) : IsCompact (intGL k N : Set (GL (Fin N) k)) := by sorry
