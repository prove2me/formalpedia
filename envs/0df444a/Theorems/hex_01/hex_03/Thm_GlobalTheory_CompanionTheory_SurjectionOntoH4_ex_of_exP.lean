-- Prove2me | Theorems.hex_01.hex_03.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_ex_of_exP
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.ex_of_exP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:53:04.044794+00:00
-- url     : https://prove2.me/theorems/0103f8f7-803e-5cef-90b5-d6455105d2b0
-- title:
--   Surjection Onto H4: ex of ex P
-- statement:
--   The Surjection Onto H4 construction uses the ex of ex P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PmExactnessOfExP.lean#L30-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PmExactnessOfExP.lean#L30-L40

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_6b.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PmExactnessOfExP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
variable {R : Type} [CommRing R] {ι : Type} [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.ex_of_exP : ∀ {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] (P : PM.{0} R ι),
    ExP P.M (fun h x => P.res h x) → P.Ex := by sorry
