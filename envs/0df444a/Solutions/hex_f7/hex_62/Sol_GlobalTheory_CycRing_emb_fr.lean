-- Prove2me | solution 1 for GlobalTheory.CycRing.emb_fr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:36:41.851437+00:00
-- url     : https://prove2.me/submissions/a59583df-5547-491a-a3d6-be9c9df4b1a0

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_38.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPrimitiveRootSubIsUnitOfDvdSubOne
import Definitions.hex_f4.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomic
import Theorems.hex_55.hex_50.Thm_GlobalTheory_CycRing_sb_sb
import Theorems.hex_5e.hex_c1.Thm_GlobalTheory_CycRing_hom_trace
import Theorems.hex_db.hex_42.Thm_GlobalTheory_CycRing_trace_l
import Theorems.hex_bd.hex_9a.Thm_GlobalTheory_CycRing_emb_X
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_CycRing_fr_X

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
theorem _root_.solution (a : k⟦X⟧) : emb k l (fr k l a) = fr k l (emb k l a) := by
  refine sb_sb ?_ a
  change emb k l _ = fr k l _
  rw [hom_trace _ _ fr_X, trace_l, map_pow, emb_X]
end GlobalTheory.CycRing
