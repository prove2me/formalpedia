-- Prove2me | solution 1 for GlobalTheory.T.height_le_height_comap_finite_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:40:29.844531+00:00
-- url     : https://prove2.me/submissions/84750562-f0cf-453e-9c74-8e7e03c5961e

import Mathlib
import Definitions.hex_ec.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeHeightComapFiniteType
import Mathlib
import Definitions.hex_c6.hex_e7.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_AlgStep
import Definitions.hex_dd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeHeightComapFiniteTypeStatement
import Theorems.hex_76.hex_d8.Thm_GlobalTheory_HeightContract_height_le_height_comap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R S : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S] [Algebra.FiniteType R S] [Algebra.IsAlgebraic R S] (q : Ideal S) [q.IsPrime], q.height ≤ (q.comap (algebraMap R S)).height := by
  first | exact @GlobalTheory.HeightContract.height_le_height_comap | exact GlobalTheory.HeightContract.height_le_height_comap | (intros; apply GlobalTheory.HeightContract.height_le_height_comap <;> assumption)
end _root_.GlobalTheory.T
