-- Prove2me | solution 2 for Formalism.MainNotions.RamifiedCoefficientChains.lam_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:47:15.794516+00:00
-- url     : https://prove2.me/submissions/c1ec4973-15eb-4a5b-85ba-df1e9a49f4a6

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
