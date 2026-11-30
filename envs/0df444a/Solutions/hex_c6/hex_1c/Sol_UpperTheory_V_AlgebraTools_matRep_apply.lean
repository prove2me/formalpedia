-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.matRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:39:49.826426+00:00
-- url     : https://prove2.me/submissions/dba4fb3d-f6cf-483e-b01e-4e78c19f84a3

import Mathlib
import Definitions.hex_43.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_InducedAutomorphicForms_IsIrreducibleIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
namespace UpperTheory.V.AlgebraTools
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] (r : G →* GL n k) (g : G) (v : n → k) :
    matRep r g v = (r g : Matrix n n k).mulVec v := by
  simp [matRep]
end UpperTheory.V.AlgebraTools
