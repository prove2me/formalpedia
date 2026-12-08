-- Prove2me | solution 3 for Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.uMat_toUJ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:01:03.291741+00:00
-- url     : https://prove2.me/submissions/a6c7b1e1-d446-4f32-aa5c-749d8bb3b0a0

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
theorem solution {g : Matrix (Fin n) (Fin n) ℂ} (hg : IsIsom ε g) : Formalism.MainNotions.S.uMat (toUJ ε hg) = g := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Formalism.MainNotions.S.uMat; try unfold toUJ; first | rfl | omega | ring | norm_num | simp_all | grind)
