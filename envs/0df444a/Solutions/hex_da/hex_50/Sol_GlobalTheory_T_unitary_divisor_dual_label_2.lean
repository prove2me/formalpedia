-- Prove2me | solution 2 for GlobalTheory.T.unitary_divisor_dual_label
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T11:41:33.83133+00:00
-- url     : https://prove2.me/submissions/55712d0d-c46b-4f40-8f8f-ac42ea84926c

import Mathlib
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabel
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_33.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabelStatement
import Theorems.hex_95.hex_b7.Thm_GlobalTheory_DualDivU_hasDiv_dualLab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Formalism.UG Formalism.IndefR.Mult GlobalTheory.SphPar Polynomial
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (σ : L →+* L) (n : ℕ) (d : List ℤ) (g : GL (Fin n) L), (∀ x, Valued.v (σ x) = Valued.v x) → d.length = n → g ∈ GU σ n → HasDiv (intL L) d g → HasDiv (intL L) (dualLab d) g := by
  first
  | exact GlobalTheory.DualDivU.hasDiv_dualLab
  | (intros; exact GlobalTheory.DualDivU.hasDiv_dualLab)
  | (apply GlobalTheory.DualDivU.hasDiv_dualLab <;> first | assumption | infer_instance)
