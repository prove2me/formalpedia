-- Prove2me | solution 1 for GlobalTheory.T.hasseNormPrinciple_of_cyclic_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T22:00:50.617244+00:00
-- url     : https://prove2.me/submissions/7bad98a8-6937-4d82-9674-ff9cbcf41a7d

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormPrincipleOfCyclicTower
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_06.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormPrincipleOfCyclicTowerStatement
import Theorems.hex_9e.hex_98.Thm_GlobalTheory_CNorm_np_of_cyclic_tower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F M E : Type) [Field F] [NumberField F] [Field M] [NumberField M] [Field E] [NumberField E] [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E] [IsGalois F E], IsCyclic (E ≃ₐ[F] E) → NP M E → NP F M → NP F E := by
  first | exact @GlobalTheory.CNorm.np_of_cyclic_tower | exact GlobalTheory.CNorm.np_of_cyclic_tower | (intros; apply GlobalTheory.CNorm.np_of_cyclic_tower <;> assumption)
end _root_.GlobalTheory.T
