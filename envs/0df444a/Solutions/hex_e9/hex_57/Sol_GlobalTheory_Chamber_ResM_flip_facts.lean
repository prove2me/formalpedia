-- Prove2me | solution 1 for GlobalTheory.Chamber.ResM.flip_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:41:45.746056+00:00
-- url     : https://prove2.me/submissions/86ae6da0-d27a-4885-9915-19a77c833142

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_d0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRootInvolutionParabolicStatement
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjectionEraseRootFormulaStatement
import Definitions.hex_f9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GramRootDeterminantEraseStatement
import Definitions.hex_bb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicResidueSumZero
import Theorems.hex_3d.hex_24.Thm_GlobalTheory_Chamber_ResM_flipOf_spec
import Theorems.hex_65.hex_c8.Thm_GlobalTheory_Chamber_ResM_vecSpan_insert_eq_of_add_mem
import Theorems.hex_50.hex_72.Thm_GlobalTheory_Chamber_ResM_rt_flip
import Theorems.hex_4b.hex_cf.Thm_GlobalTheory_Chamber_IsOrth_mono
import Theorems.hex_c4.hex_fd.Thm_GlobalTheory_Chamber_IsPar_mono
import Theorems.hex_98.hex_66.Thm_GlobalTheory_Chamber_mem_parP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber Finset
open scoped InnerProductSpace ContDiff Classical
noncomputable section
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.ResM
variable {k : ℕ}
namespace GlobalTheory.Chamber.ResM
theorem _root_.solution {𝔞 : Submodule ℝ (A0 k)} {Q P : Finset (SV k)} (hP : P ∈ parP 𝔞 Q) {u : SV k} (hu : u ∈ P \ Q) :
    insert (flipOf (P.erase u) u) (P.erase u) ∈ parP 𝔞 Q ∧
      flipOf (P.erase u) u ∈ insert (flipOf (P.erase u) u) (P.erase u) \ Q ∧
      rt (insert (flipOf (P.erase u) u) (P.erase u)) (flipOf (P.erase u) u) = - rt P u ∧
      (insert (flipOf (P.erase u) u) (P.erase u)).erase (flipOf (P.erase u) u) = P.erase u ∧
      flipOf (P.erase u) u ≠ u ∧ flipOf (P.erase u) (flipOf (P.erase u) u) = u := by
  obtain ⟨hPp, hPa, hQ⟩ := mem_parP.1 hP
  obtain ⟨huP, huQ⟩ := mem_sdiff.1 hu
  have hQW : Q ⊆ P.erase u := fun v hv => mem_erase.2 ⟨fun e => huQ (e ▸ hv), hQ hv⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := flipOf_spec (hPp.mono (erase_subset u P)) (notMem_erase u P)
    ((insert_erase huP).symm ▸ hPp)
  refine ⟨mem_parP.2 ⟨h3, ?_, hQW.trans (subset_insert _ _)⟩, mem_sdiff.2 ⟨mem_insert_self _ _, fun h => h1 (hQW h)⟩,
    ?_, erase_insert h1, h2, h5⟩
  · rw [vecSpan_insert_eq_of_add_mem h4, insert_erase huP, hPa]
  · rw [rt_flip (notMem_erase u P) h1 h4, insert_erase huP]
end GlobalTheory.Chamber.ResM
