-- Prove2me | solution 3 for Formalism.L2.SG.Pf.AllRowsGA.conjA_coeff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:09:04.112971+00:00
-- url     : https://prove2.me/submissions/f96e12c9-d8bb-4866-913d-6d52cc3dc5f2

import Mathlib
import Definitions.hex_4f.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsGA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsGA
variable {G : Type} [Group G] [Fintype G]
theorem solution (a : MonoidAlgebra ℂ G) (g : G) : (conjA a).coeff g = star (a.coeff g⁻¹) := by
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
  | (try unfold conjA; try unfold coeff; try unfold star; first | rfl | ring | abel | norm_num | simp_all | grind)
