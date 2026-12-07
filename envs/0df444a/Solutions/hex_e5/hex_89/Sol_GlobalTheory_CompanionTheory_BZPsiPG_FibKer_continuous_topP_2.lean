-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.BZPsiPG.FibKer.continuous_topP
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:49:22.235415+00:00
-- url     : https://prove2.me/submissions/66c9aeae-989a-49b1-aa25-28f2c6586287

import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_89.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerIffAverage
import Definitions.hex_6c.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactCosetSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.BZPsiPG ValuativeRel
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPsiPG GlobalTheory.CompanionTheory.BZPsiPG.FibKer
variable {k : Type}
theorem solution [TopologicalSpace k] (i t : ℕ) : Continuous (topP (k := k) i t) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
