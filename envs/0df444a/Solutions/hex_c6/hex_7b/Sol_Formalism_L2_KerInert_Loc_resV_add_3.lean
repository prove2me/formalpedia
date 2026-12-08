-- Prove2me | solution 3 for Formalism.L2.KerInert.Loc.resV_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:51:36.370388+00:00
-- url     : https://prove2.me/submissions/dec49b85-29a5-42c4-9533-72cff8ea47b1

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Loc
variable {ι κ R : Type} [CommRing R]
theorem solution (f : κ → ι) (a b : MvPowerSeries ι R) : resV f (a + b) = resV f a + resV f b := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold resV; first | rfl | ring | abel | norm_num | simp_all | grind)
