-- Prove2me | solution 1 for GlobalTheory.CNorm.np_cyclic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:46:51.903625+00:00
-- url     : https://prove2.me/submissions/28064fa6-240f-4e43-977c-a0061e3e82ac

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_9f.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NpOfOddPrimeDegreeStatement
import Definitions.hex_5d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NpOfFinrankTwoStatement
import Definitions.hex_06.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormPrincipleOfCyclicTowerStatement
import Definitions.hex_90.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormPrincipleOfIsCyclic
import Theorems.hex_ea.hex_91.Thm_GlobalTheory_CNorm_hasseNormPrinciple_cyclic_of_finrank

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
open GlobalTheory GlobalTheory.CNorm
namespace GlobalTheory.CNorm
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E], IsGalois F E → IsCyclic (E ≃ₐ[F] E) → NP F E :=
  fun F E _ _ _ _ _ hG hC => hasseNormPrinciple_cyclic_of_finrank _ F E rfl hG hC
end GlobalTheory.CNorm
