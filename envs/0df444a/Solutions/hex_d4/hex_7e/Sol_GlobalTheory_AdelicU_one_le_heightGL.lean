-- Prove2me | solution 1 for GlobalTheory.AdelicU.one_le_heightGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:14:06.35869+00:00
-- url     : https://prove2.me/submissions/73a09632-6390-46c0-bc54-da12fb0191df

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Theorems.hex_90.hex_f1.Thm_GlobalTheory_AdelicU_one_le_htOf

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
theorem _root_.solution (g : GL n (AF F ⊗[F] E)) : 1 ≤ heightGL F g := one_le_mul_of_one_le_of_one_le (Finset.one_le_prod' fun w _ => one_le_htOf _ _)
  (one_le_finprod' fun v => one_le_htOf _ _)
end GlobalTheory.AdelicU
