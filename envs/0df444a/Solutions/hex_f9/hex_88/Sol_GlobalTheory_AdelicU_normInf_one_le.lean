-- Prove2me | solution 1 for GlobalTheory.AdelicU.normInf_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:09:20.689021+00:00
-- url     : https://prove2.me/submissions/0400d2d9-d9e6-4cf3-b9ff-a2b7fa0759db

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Theorems.hex_1e.hex_01.Thm_GlobalTheory_AdelicU_opNorm_one_le
import Theorems.hex_09.hex_40.Thm_GlobalTheory_AdelicU_normInf_le_iff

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
variable (w : InfinitePlace F)
variable {F w}
variable (F w)
namespace GlobalTheory.AdelicU
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] :
    normInf F w (1 : Matrix n n (w.Completion ⊗[F] E)) ≤ 1 := (normInf_le_iff F w).2 fun τ => by
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  exact opNorm_one_le
end GlobalTheory.AdelicU
