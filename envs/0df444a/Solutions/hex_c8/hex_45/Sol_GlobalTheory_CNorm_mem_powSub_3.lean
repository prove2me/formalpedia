-- Prove2me | solution 3 for GlobalTheory.CNorm.mem_powSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:06:42.04851+00:00
-- url     : https://prove2.me/submissions/a256acb4-6859-4fc3-b81d-82e539eaba30

import Mathlib
import Definitions.hex_e1.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_SqSubLeNormSub
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CNorm
open NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
theorem solution (p : ℕ) {F L : Type} [Field F] [Field L] (φ : F →+* L)
    (x : Fˣ) : x ∈ _root_.GlobalTheory.CNorm.powSub p φ ↔ ∃ r : L, r ^ p = φ (x : F) := by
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
