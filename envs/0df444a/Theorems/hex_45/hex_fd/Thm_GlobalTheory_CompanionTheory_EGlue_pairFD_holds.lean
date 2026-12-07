-- Prove2me | Theorems.hex_45.hex_fd.Thm_GlobalTheory_CompanionTheory_EGlue_pairFD_holds
-- name    : GlobalTheory.CompanionTheory.EGlue.pairFD_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:47:27.144317+00:00
-- url     : https://prove2.me/theorems/45fd43e6-d7e8-4618-a667-b29737ca4180
-- title:
--   EGlue: pair FD holds
-- statement:
--   The EGlue construction uses the pair FD holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairFiniteDimensional.lean#L61-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairFiniteDimensional.lean#L61-L78

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_f6.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairFiniteDimensional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem GlobalTheory.CompanionTheory.EGlue.pairFD_holds : PairFD := by sorry
