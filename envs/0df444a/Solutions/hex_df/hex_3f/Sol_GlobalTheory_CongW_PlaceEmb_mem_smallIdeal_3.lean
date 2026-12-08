-- Prove2me | solution 3 for GlobalTheory.CongW.PlaceEmb.mem_smallIdeal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:54:53.776543+00:00
-- url     : https://prove2.me/submissions/2b85ec69-cd5a-4082-afab-79623e743ca3

import Mathlib
import Definitions.hex_1d.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongWtLvLac
import Definitions.hex_a6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeOneOfIsIntegralInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CongW GlobalTheory.CongW.PlaceEmb
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
theorem solution (σ : K →+* PadicAlgCl p) (y : 𝓞 K) : y ∈ smallIdeal σ ↔ ‖σ (y : K)‖ < 1 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
