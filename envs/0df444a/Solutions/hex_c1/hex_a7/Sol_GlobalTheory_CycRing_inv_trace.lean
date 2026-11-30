-- Prove2me | solution 1 for GlobalTheory.CycRing.inv_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:41:51.265992+00:00
-- url     : https://prove2.me/submissions/c50f57fc-18c9-47f1-9afb-61d57fc6e589

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_38.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPrimitiveRootSubIsUnitOfDvdSubOne
import Definitions.hex_f4.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomic
import Theorems.hex_5e.hex_c1.Thm_GlobalTheory_CycRing_hom_trace
import Theorems.hex_f2.hex_ad.Thm_GlobalTheory_CycRing_trace_mul
import Theorems.hex_4f.hex_83.Thm_GlobalTheory_CycRing_act_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CycRing
open scoped LaurentSeries PowerSeries
open PowerSeries GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare GlobalTheory.PsiShiftProof
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
namespace GlobalTheory.CycRing
theorem _root_.solution (m : ℤ_[l]) : Inv l (trace k l m) := fun z hz => by
  rw [hom_trace _ z (act_X z), trace_mul hz]
end GlobalTheory.CycRing
