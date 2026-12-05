-- Prove2me | solution 1 for GlobalTheory.T.unitary_fixing_kernel_eq_oneAddLowRank_of_unitary
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:28:39.449048+00:00
-- url     : https://prove2.me/submissions/f17cccc1-2596-433d-8550-e26b74c70659

import Mathlib
import Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFixingKernelEqOneAddLowRankOfUnitary
import Mathlib
import Definitions.hex_71.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbUnitary
import Definitions.hex_58.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFixingKernelEqOneAddLowRankOfUnitaryStatement
import Theorems.hex_e3.hex_64.Thm_GlobalTheory_PlaneSU_eq_emb_of_fix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.QSA GlobalTheory.PlaneSU
open scoped TensorProduct Quaternion
set_option maxHeartbeats 1000000
theorem solution : ∀ (R : Type) [CommRing R] (c : R →+* R), (∀ x, c (c x) = x) → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) R), IsUnit J.det → ∀ (A : Matrix (Fin M) (Fin 2) R) (B : Matrix (Fin 2) (Fin M) R) (H : Matrix (Fin 2) (Fin 2) R), B * A = 1 → Formalism.UG.cT c A * J = H * B → J * A = Formalism.UG.cT c B * H → ∀ G : Matrix (Fin M) (Fin M) R, Formalism.UG.cT c G * J * G = J → G * (1 - A * B) = 1 - A * B → G = emb A B (B * G * A) ∧ Formalism.UG.cT c (B * G * A) * H * (B * G * A) = H := by
  first | exact @GlobalTheory.PlaneSU.eq_emb_of_fix | exact GlobalTheory.PlaneSU.eq_emb_of_fix | (intros; apply GlobalTheory.PlaneSU.eq_emb_of_fix <;> assumption)
