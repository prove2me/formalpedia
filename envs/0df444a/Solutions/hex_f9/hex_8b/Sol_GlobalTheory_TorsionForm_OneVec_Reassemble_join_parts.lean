-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.Reassemble.join_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:10:14.417037+00:00
-- url     : https://prove2.me/submissions/ad19dfc3-d1b7-4129-b37e-e3cc51c3d0b6

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_82.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLambdaPullRhoIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.Reassemble
namespace GlobalTheory.TorsionForm.OneVec.Reassemble
theorem _root_.solution {m g : ℕ} (U : Finset (Fin (m + g))) :
    join (basePart U) (fibrePart U) = U := by
  ext x; simp only [join, basePart, fibrePart, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  refine Fin.addCases (fun i => ?_) (fun c => ?_) x
  · constructor
    · rintro (⟨j, hj, he⟩ | ⟨j, hj, he⟩)
      · rwa [← he]
      · exact absurd he (by simp [Fin.ext_iff]; omega)
    · intro h; exact Or.inl ⟨i, h, rfl⟩
  · constructor
    · rintro (⟨j, hj, he⟩ | ⟨j, hj, he⟩)
      · exact absurd he (by simp [Fin.ext_iff]; omega)
      · rwa [← he]
    · intro h; exact Or.inr ⟨c, h, rfl⟩
end GlobalTheory.TorsionForm.OneVec.Reassemble
