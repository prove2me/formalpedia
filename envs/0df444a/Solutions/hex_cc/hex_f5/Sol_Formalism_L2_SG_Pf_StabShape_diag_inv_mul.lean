-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabShape.diag_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T20:09:39.024989+00:00
-- url     : https://prove2.me/submissions/0e04188c-7031-4bc4-8451-e86d6cfd08f3

import Mathlib
import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabLoc
import Definitions.hex_9a.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabShape
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
open Matrix
variable {E F K : Type*} [Field E] [Field F] [CommRing K] [Algebra F K] {r : ℕ}
theorem solution {n : ℕ} (d : Fin n → F) (hd : ∀ i, d i ≠ 0) :
    Matrix.diagonal (fun i => (d i)⁻¹) * Matrix.diagonal d = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact inv_mul_cancel₀ (hd i)
