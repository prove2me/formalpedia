-- Prove2me | Theorems.hex_39.hex_a7.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Arch_Bound_sesq_re_add
-- name    : GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound.sesq_re_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:51:01.385531+00:00
-- url     : https://prove2.me/theorems/39a72e8f-5ee3-5378-937b-4a76f62510c6
-- title:
--   Bound: sesq re add
-- statement:
--   The Bound construction uses the sesq re add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanOrbitalIntegralHuaBound.lean#L152-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanOrbitalIntegralHuaBound.lean#L152-L161

import Mathlib
import Definitions.hex_70.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableHermC
import Definitions.hex_23.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TupCoordApply
import Definitions.hex_7c.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSeminormDiffSLe
import Definitions.hex_e1.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetConjUnitary
import Definitions.hex_4a.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PiDens
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanOrbitalIntegralHuaBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory.CompanionTheory.SiegelND.Integ.Arch
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Arch GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound

theorem GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound.sesq_re_add {n M : ℕ} {J : Matrix (Fin M) (Fin M) ℂ} {b : Matrix (Fin n) (Fin n) ℂ}
    (hJ : J.IsHermitian) (hb : b.IsHermitian) (X Y : Fin n → Fin M → ℂ) :
    (sesq J b (X + Y) (X + Y)).re =
      (sesq J b X X).re + (sesq J b Y Y).re + 2 * (sesq J b X Y).re := by sorry
