-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.BZRes.OpenOrbit.vecMul_single_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:41:25.149959+00:00
-- url     : https://prove2.me/submissions/753abec2-b442-4706-800e-f09a88fb0e60

import Mathlib
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_79.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenDoubleCosetCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZRes Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZRes GlobalTheory.CompanionTheory.BZRes.OpenOrbit
variable {k : Type} [Field k]
theorem solution {N : ℕ} (M : Matrix (Fin N) (Fin N) k) (a : Fin N) :
    vecMul (Pi.single a 1) M = M a := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
