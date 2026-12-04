-- Prove2me | solution 1 for GlobalTheory.T.exists_periodMatrix_of_finrank_alt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T02:00:09.854663+00:00
-- url     : https://prove2.me/submissions/8ada1773-c25c-43d9-83f5-f44884412bfb

import Mathlib
import Definitions.hex_cb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPeriodMatrixOfFinrank
import Mathlib
import Definitions.hex_e4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPeriodMatrixOfFinrankStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c2.hex_f6.Thm_GlobalTheory_RegularRing_exists_periodMatrix_of_finrank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] (B : Type) [CommRing B] [IsDomain B] [Algebra F B] [Algebra E B] [IsScalarTower F E B] (G : Type) (act : G → B →+* B) (n : Type) [Fintype n] [DecidableEq n] (A : G → Matrix n n F), (∀ g, (A g).det ≠ 0) → (∀ g (c : E), act g (algebraMap E B c) = algebraMap E B c) → (∀ b b' : B, b ≠ 0 → (∀ g, b * act g b' = act g b * b') → ∃ c : E, b' = algebraMap E B c * b) → (∀ b : B, b ≠ 0 → (∀ g, ∃ x : F, act g b = algebraMap F B x * b) → IsUnit b) → ∀ W : Submodule F (n → B), (∀ x, x ∈ W ↔ ∀ g, ((A g).map (algebraMap F B)).mulVec (fun i => act g (x i)) = x) → finrank F ↥W = finrank F E * Fintype.card n → ∃ Q : GL n B, ∀ g, (A g).map (algebraMap F B) * (Q : Matrix n n B).map (act g) = Q := by
  first | exact @GlobalTheory.RegularRing.exists_periodMatrix_of_finrank | (intros; apply GlobalTheory.RegularRing.exists_periodMatrix_of_finrank <;> all_goals assumption)
