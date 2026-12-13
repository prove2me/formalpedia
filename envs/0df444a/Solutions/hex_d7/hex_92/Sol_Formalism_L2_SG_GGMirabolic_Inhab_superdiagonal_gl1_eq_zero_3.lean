-- Prove2me | solution 3 for Formalism.L2.SG.GGMirabolic.Inhab.superdiagonal_gl1_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:48:06.774548+00:00
-- url     : https://prove2.me/submissions/7e8181ea-a716-4f62-be83-0da74a21411f

import Mathlib
import Definitions.hex_ee.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GGMirabolic
import Definitions.hex_54.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GGMirabolicInhab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.GGMirabolic Formalism.L2.SG.GGMirabolic.Inhab
open Formalism.L2.SG.GGMirabolic
noncomputable section
open Classical
theorem solution (x : Matrix (Fin 1) (Fin 1) (ZMod 3)) : superdiag 1 x = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold superdiag; first | rfl | simp_all | ring | omega | grind | aesop)
