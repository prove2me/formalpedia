-- Prove2me | solution 3 for UpperTheory.V.KT.Cell.le_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:13:07.660526+00:00
-- url     : https://prove2.me/submissions/fcad52ec-021d-4063-85eb-ad369463dad5

import Mathlib
import Definitions.hex_31.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulStrictMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.KT
variable (L : Type) [Field L] [NumberField L] (N : ℕ)
variable {L N}
variable (L N)
variable {L N}
variable (L N)
variable {L N}
theorem solution {F F' : Cell L N} : F ≤ F' ↔ F.1 ⊆ F'.1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
