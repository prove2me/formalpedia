-- Prove2me | solution 3 for GlobalTheory.QNorm.mem_normSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:22:20.451712+00:00
-- url     : https://prove2.me/submissions/aa6fd81d-b36e-4301-93d9-e5f3158c2e2b

import Mathlib
import Definitions.hex_e1.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_SqSubLeNormSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped WithZero
noncomputable section
open GlobalTheory GlobalTheory.QNorm
theorem solution {F L : Type} [Field F] [Field L] (φ : F →+* L) (δ : F) (x : Fˣ) :
    x ∈ normSub φ δ ↔ ∃ a b : L, φ (x : F) = a ^ 2 - φ δ * b ^ 2 := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
