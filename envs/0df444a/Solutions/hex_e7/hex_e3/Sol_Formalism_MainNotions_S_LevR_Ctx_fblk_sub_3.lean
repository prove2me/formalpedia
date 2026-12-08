-- Prove2me | solution 3 for Formalism.MainNotions.S.LevR.Ctx.fblk_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:50:07.482481+00:00
-- url     : https://prove2.me/submissions/8b59c232-5c06-4602-9861-f3645d41e5f5

import Definitions.hex_da.hex_f1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliarySlotStates
import Definitions.hex_93.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedMirrorLevelOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
set_option linter.unusedVariables false
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LevR
open Formalism.QuantumDeterminants
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
open Formalism.MainNotions.S.LevR.Ctx
variable {B : Base E} {r : ℕ} {C : Ctx B r} {SS : Fin B.k0 → (Fin (r + 1) → ℂ) → E →L[ℂ] E} {b : Bool}
theorem solution {n : ℕ} (K K' : Fin 2 → Fin 2 → C.FM n) :
    C.fblk K - C.fblk K' = C.fblk (fun i j => K i j - K' i j) := by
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
  | (try unfold C.fblk; first | rfl | omega | ring | norm_num | simp_all | grind)
