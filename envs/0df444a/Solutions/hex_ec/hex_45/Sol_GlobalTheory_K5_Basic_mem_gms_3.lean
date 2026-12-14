-- Prove2me | solution 3 for GlobalTheory.K5.Basic.mem_gms
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T07:10:28.378849+00:00
-- url     : https://prove2.me/submissions/22dd2bdb-c093-49f5-89e8-5810dce70216

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Basic
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (O0 p) Ω]
theorem solution (T : Tower p Ω) (m s : ℕ) (g : Gal p Ω) :
    g ∈ Gms T m s ↔ g (T.ζ m) = T.ζ m ∧ g (T.qq s) = T.qq s := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
