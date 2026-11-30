-- Prove2me | solution 1 for UpperTheory.V.TR.continuous_expU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:48:14.975036+00:00
-- url     : https://prove2.me/submissions/61c22103-616b-40ff-9aab-23cd2b887113

import Mathlib
import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Definitions.hex_c7.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RChar2
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Topology
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.TR
variable {ι : Type} [Fintype ι]
omit [Fintype ι]
namespace UpperTheory.V.TR
theorem _root_.solution : Continuous (expU : (ι → ℝ) → (ι → ℝ)ˣ) :=
  Units.continuous_iff.2 ⟨continuous_pi fun i => Real.continuous_exp.comp (continuous_apply i),
    continuous_pi fun i => Real.continuous_exp.comp (continuous_apply i).neg⟩
end UpperTheory.V.TR
