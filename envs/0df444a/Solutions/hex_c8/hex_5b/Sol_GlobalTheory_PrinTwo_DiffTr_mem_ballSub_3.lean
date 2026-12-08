-- Prove2me | solution 3 for GlobalTheory.PrinTwo.DiffTr.mem_ballSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:54:55.511157+00:00
-- url     : https://prove2.me/submissions/35d4c547-1d0b-4c50-9df9-c50a7e05926f

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_87.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateDifferenceMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.DiffTr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution (r : kˣ) (z : k) : z ∈ ballSub r ↔ valuation k z ≤ valuation k (r : k) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
