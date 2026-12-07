-- Prove2me | Theorems.hex_0e.hex_32.Thm_GlobalTheory_CompanionTheory_BasePsi_phiA_test
-- name    : GlobalTheory.CompanionTheory.BasePsi.phiA_test
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:49:00.81941+00:00
-- url     : https://prove2.me/theorems/0e32d8cb-fdc1-5885-85f2-ebce19bfea13
-- title:
--   Base Psi: phi A test
-- statement:
--   The Base Psi construction uses the phi A test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanCutoffContinuousCompactSupport.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanCutoffContinuousCompactSupport.lean#L13-L32

import Mathlib
import Definitions.hex_eb.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThPr
import Definitions.hex_e0.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureAdelicFunctionFormulaStatement
import Definitions.hex_4c.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedDenominatorsCompactIdeleSetStatement
import Definitions.hex_e3.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanCutoffContinuousCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global PositivityTheory.Rg.Base1 GlobalTheory.CompanionTheory.BasePsi
open scoped ENNReal NNReal Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BasePsi

theorem GlobalTheory.CompanionTheory.BasePsi.phiA_test : ∀ (F : Type) [Field F] [NumberField F] (G : Ainf F → ℝ) (a : (AF F)ˣ), Continuous G → HasCompactSupport G →
    Continuous (phiA G a) ∧ HasCompactSupport (phiA G a) := by sorry
