-- Prove2me | solution 2 for GlobalTheory.CongW.PlaceEmb.mem_smallIdeal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:07.985357+00:00
-- url     : https://prove2.me/submissions/3e2e6ded-62b6-49c6-9d32-31e1788eae2b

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
  exact Iff.rfl
