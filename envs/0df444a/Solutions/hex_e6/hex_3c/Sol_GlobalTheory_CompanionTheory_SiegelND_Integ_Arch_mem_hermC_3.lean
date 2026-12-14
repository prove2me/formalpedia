-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.mem_hermC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:43:17.33049+00:00
-- url     : https://prove2.me/submissions/c391a0ae-076e-480b-83c3-63d2227bb9ab

import Mathlib
import Definitions.hex_70.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableHermC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Arch
open MeasureTheory
open scoped Matrix ComplexConjugate
theorem solution {n : ℕ} {b : Matrix (Fin n) (Fin n) ℂ} : b ∈ hermC n ↔ b.IsHermitian := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
