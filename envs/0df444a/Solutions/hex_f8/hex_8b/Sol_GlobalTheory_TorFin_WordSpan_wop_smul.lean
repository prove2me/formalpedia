-- Prove2me | solution 1 for GlobalTheory.TorFin.WordSpan.wop_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:52:25.22385+00:00
-- url     : https://prove2.me/submissions/d94c367b-a723-444b-854e-af0dada4bc5f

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
theorem solution (c : ℂ) (z : List (ℝ → G) →₀ ℂ) (f : G → ℂ) : wop (c • z) f = c • wop z f := by
  funext g
  simp only [wop, Pi.smul_apply, smul_eq_mul]
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.mul_sum]
  simp [smul_eq_mul, mul_assoc]
