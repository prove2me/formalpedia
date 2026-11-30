-- Prove2me | solution 1 for GlobalTheory.AdelicU.IsModerate.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:39:08.317724+00:00
-- url     : https://prove2.me/submissions/c3211805-4da4-4888-b8c9-c18d5386d9f3

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Theorems.hex_fc.hex_e6.Thm_GlobalTheory_AdelicU_IsModerate_exists_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
namespace GlobalTheory.AdelicU
namespace IsModerate
theorem _root_.solution {G R X : Type*} [SeminormedAddGroup R] [SeminormedAddGroup X] [SMul R X] [NormSMulClass R X]
    {ht : G → ℝ≥0} {f : G → R} {f' : G → X} (h : IsModerate ht f) (h' : IsModerate ht f') :
    IsModerate ht (f • f') := by
  obtain ⟨C, N, hC, h⟩ := h.exists_nonneg
  obtain ⟨C', N', h'⟩ := h'
  refine ⟨C * C', N + N', fun g => ?_⟩
  rw [Pi.smul_apply', norm_smul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h g) (h' g) (norm_nonneg _) (by positivity)
end IsModerate
end GlobalTheory.AdelicU
