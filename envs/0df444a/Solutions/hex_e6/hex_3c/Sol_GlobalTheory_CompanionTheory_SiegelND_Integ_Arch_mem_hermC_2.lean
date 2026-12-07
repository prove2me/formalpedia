-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.mem_hermC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:03.827564+00:00
-- url     : https://prove2.me/submissions/6b61c469-20a5-49ce-bee5-13b6e2dee855

import Mathlib
import Definitions.hex_70.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableHermC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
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
  exact Iff.rfl
