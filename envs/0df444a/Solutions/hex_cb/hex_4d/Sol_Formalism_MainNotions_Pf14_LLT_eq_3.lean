-- Prove2me | solution 3 for Formalism.MainNotions.Pf14.LLT_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:19:25.855606+00:00
-- url     : https://prove2.me/submissions/d8d32511-feae-45e3-849a-caa9008200ab

import Definitions.hex_fe.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleNegMono
import Definitions.hex_00.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_FlatSrc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning MvPolynomial
theorem solution (n' : ℕ) : LLT n' = flatLetters (vecE n') := by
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
  | (try unfold LLT; try unfold flatLetters; try unfold vecE; first | rfl | omega | ring | norm_num | simp_all | grind)
