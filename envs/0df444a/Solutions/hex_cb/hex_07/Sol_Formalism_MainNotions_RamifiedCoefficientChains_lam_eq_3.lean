-- Prove2me | solution 3 for Formalism.MainNotions.RamifiedCoefficientChains.lam_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:12:29.755116+00:00
-- url     : https://prove2.me/submissions/4ebde493-7900-4948-83a9-597009af6bd8

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_d0.hex_a7.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LagrangeIdealSgProof
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
theorem solution (l H : ℕ) : lam l H = Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.lam l H := by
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
  | (try unfold lam; try unfold Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.lam; first | rfl | omega | ring | norm_num | simp_all | grind)
