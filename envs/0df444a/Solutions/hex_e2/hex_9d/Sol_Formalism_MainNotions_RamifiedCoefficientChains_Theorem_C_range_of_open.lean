-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Theorem_C_range_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:29:59.251143+00:00
-- url     : https://prove2.me/submissions/7b69c19f-3b7d-477f-be51-2654837c888c

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_d0.hex_a7.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LagrangeIdealSgProof
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Theorems.hex_ed.hex_f3.Thm_Formalism_MainNotions_RamifiedCoefficientChains_thmCKR_of_open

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
namespace Formalism.MainNotions.RamifiedCoefficientChains
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (R : ℕ → Prop) (C CA CB CK : ℝ) (h10 : adm10 D HW F CA CB CK)
    (h : openKR D HW F R C) : TheoremCConstantsRange D HW F R 32 4 10 4 (3 / 2) C := by
  intro l _ K LL hg _
  exact thmCKR_of_open _ R C (h10.1 l K 1 LL hg) (h l K LL hg)
end Formalism.MainNotions.RamifiedCoefficientChains
