-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr.w_fam
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:02:26.891896+00:00
-- url     : https://prove2.me/submissions/6f674245-4b83-4dcc-90eb-456902e6c153

import Mathlib
import Definitions.hex_7b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfA
import Definitions.hex_f1.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.PtRepPf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {n : ℕ} (ε : Fin n → Bool)
variable {ε}
open Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr
variable {r k : ℕ} (F : Fr ε r k)
theorem solution (i : Fin k) (a : Fin (r + 1)) : hJ ε (F.wb i) (fam F.e F.z a) = 0 := by
  refine Fin.lastCases ?_ (fun j => ?_) a
  · simp only [fam, Fin.snoc_last]
    rw [← hJ_conj, F.zw i, star_zero]
  · simp only [fam, Fin.snoc_castSucc]
    rw [← hJ_conj, F.ew j i, star_zero]
