-- Prove2me | solution 1 for GlobalTheory.TorFin.WordSpan.wop_add
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:54:58.987835+00:00
-- url     : https://prove2.me/submissions/612dc154-d09e-4ee6-a476-cb42e5b0cde8

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_4f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingAlgebraLineWords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.WordSpan
variable {n : ℕ} {G : Type} [Group G]
theorem solution (z z' : List (ℝ → G) →₀ ℂ) (f : G → ℂ) : wop (z + z') f = wop z f + wop z' f := by
  funext g
  simp only [wop, Pi.add_apply]
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
