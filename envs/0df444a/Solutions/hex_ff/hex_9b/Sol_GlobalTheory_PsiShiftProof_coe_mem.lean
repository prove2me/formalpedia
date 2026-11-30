-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.coe_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:02:32.979515+00:00
-- url     : https://prove2.me/submissions/1bb27bb8-98d5-4487-8d99-b04055fe2ca4

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_a6.hex_22.Thm_GlobalTheory_PsiShiftProof_mem_Dp_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
variable {k : Type} [Field k]
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution (b : k⟦X⟧) : (b : k⸨X⸩) ∈ Dp k 0 := mem_Dp_zero.2 ⟨b, rfl⟩
end GlobalTheory.PsiShiftProof
