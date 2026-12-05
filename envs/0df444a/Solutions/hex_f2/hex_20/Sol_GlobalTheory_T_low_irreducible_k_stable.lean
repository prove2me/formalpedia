-- Prove2me | solution 1 for GlobalTheory.T.low_irreducible_k_stable
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:32:26.990348+00:00
-- url     : https://prove2.me/submissions/d05fc259-63ea-4af8-89cc-492e2af8d5a5

import Mathlib
import Definitions.hex_4f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowIrreducibleKStable
import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_04.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowIrreducibleKStableStatement
import Theorems.hex_61.hex_26.Thm_GlobalTheory_LowStable_lowOne_stable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH
set_option maxHeartbeats 1000000
theorem solution : ∀ (P Q R S : ℕ) (x : ℚ) (k k' : ℕ), x - Formalism.BasicNotions.TH.cPair R S = k → x + Formalism.BasicNotions.TH.cPair R S = k' → ∀ Z : Formalism.BasicNotions.TH.Mat R S, Formalism.BasicNotions.TH.IsKC Z → ∀ f ∈ GlobalTheory.KFixIrr.lowOne P Q R S x (P * k + Q * k'), Formalism.BasicNotions.TH.fockAct2 P Q R S Z f ∈ GlobalTheory.KFixIrr.lowOne P Q R S x (P * k + Q * k') := by
  first | exact @GlobalTheory.LowStable.lowOne_stable | exact GlobalTheory.LowStable.lowOne_stable | (intros; apply GlobalTheory.LowStable.lowOne_stable <;> assumption)
