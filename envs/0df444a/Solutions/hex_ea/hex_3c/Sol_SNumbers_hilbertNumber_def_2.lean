-- Prove2me | solution 2 for SNumbers.hilbertNumber_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:46.549486+00:00
-- url     : https://prove2.me/submissions/0ce1a3ab-f851-452a-9075-2f1d67738746

module
public import Definitions.hex_73.hex_48.Def_SNumbers_Approximation
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Definitions.hex_c5.hex_c4.Def_SNumbers_Hilbert
set_option autoImplicit true
@[expose] public section
public section
universe u
open scoped Cardinal
open ContinuousLinearMap
open SNumbers
variable {𝕜 : Type u} [RCLike 𝕜]
variable {X Y W Z : Type u}
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable [NormedAddCommGroup W] [NormedSpace 𝕜 W]
variable [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
theorem solution (S : X →L[𝕜] Y) (n : ℕ) :
    hilbertNumber S n = sSup (hilbertSet S n) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
