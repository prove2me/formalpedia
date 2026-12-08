-- Prove2me | solution 3 for Formalism.MainNotions.FamilyNumericLemmas.cyl_univ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:49:26.983274+00:00
-- url     : https://prove2.me/submissions/a2857d8e-74fe-43ef-a3f2-1119b3df2ebf

import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
import Definitions.hex_e6.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_FamilyStatementsLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FamilyNumericLemmas
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Filter Topology
theorem solution (D : D7) (k : Fin 2) : cyl D k Set.univ = Set.univ := by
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
  | (try unfold cyl; try unfold Set.univ; first | rfl | omega | ring | norm_num | simp_all | grind)
