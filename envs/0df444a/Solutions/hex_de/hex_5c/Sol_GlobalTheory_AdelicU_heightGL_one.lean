-- Prove2me | solution 1 for GlobalTheory.AdelicU.heightGL_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:37:24.649681+00:00
-- url     : https://prove2.me/submissions/8b5ee897-1332-4f07-a23e-976501dc5d25

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Theorems.hex_1a.hex_9a.Thm_GlobalTheory_AdelicU_htOf_eq_one
import Theorems.hex_d7.hex_5a.Thm_GlobalTheory_AdelicU_normFin_one_le
import Theorems.hex_f9.hex_88.Thm_GlobalTheory_AdelicU_normInf_one_le
import Theorems.hex_b8.hex_7f.Thm_GlobalTheory_AdelicU_heightGL_eq_one_iff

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
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.AdelicU
theorem _root_.solution : heightGL F (1 : GL n (AF F ⊗[F] E)) = 1 := by
  refine (heightGL_eq_one_iff F).2 ⟨fun w => ?_, fun v => ?_⟩
  · rw [map_one]
    show htOf (normInf F w) 1 = 1
    exact htOf_eq_one.2 ⟨by rw [Units.val_one]; exact normInf_one_le F w,
      by rw [inv_one, Units.val_one]; exact normInf_one_le F w⟩
  · rw [map_one]
    show htOf (normFin F v) 1 = 1
    exact htOf_eq_one.2 ⟨by rw [Units.val_one]; exact normFin_one_le F v,
      by rw [inv_one, Units.val_one]; exact normFin_one_le F v⟩
end GlobalTheory.AdelicU
