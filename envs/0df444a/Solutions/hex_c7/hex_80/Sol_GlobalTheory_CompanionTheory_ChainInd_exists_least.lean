-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChainInd.exists_least
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:30:24.576877+00:00
-- url     : https://prove2.me/submissions/901b0962-6378-4d99-a6b4-58955661fab3

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_f8.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightIndicator
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChainInd
variable {V : Type} [Fintype V] [DecidableEq V]
namespace GlobalTheory.CompanionTheory.ChainInd
theorem _root_.solution (R : V → V → Prop) (hr : ∀ x, R x x) (ht : ∀ x y z, R x y → R y z → R x z)
    (B : Finset V) (hne : B.Nonempty) (hc : IsChain R (↑B : Set V)) : ∃ e ∈ B, ∀ x ∈ B, R e x := by
  revert hne hc
  refine Finset.induction_on B ?_ ?_
  · intro hne _
    exact absurd hne Finset.not_nonempty_empty
  · intro a s ha ih hne hc
    have hcs : IsChain R (↑s : Set V) := hc.mono (Finset.coe_subset.2 (Finset.subset_insert a s))
    by_cases hs : s.Nonempty
    · obtain ⟨e, he, hle⟩ := ih hs hcs
      have hae : a ≠ e := fun h => ha (h ▸ he)
      rcases hc (Finset.mem_coe.2 (Finset.mem_insert_self a s))
          (Finset.mem_coe.2 (Finset.mem_insert_of_mem he)) hae with h | h
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hr _
        · exact ht _ _ _ h (hle x hx)
      · refine ⟨e, Finset.mem_insert_of_mem he, fun x hx => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact h
        · exact hle x hx
    · refine ⟨a, Finset.mem_insert_self a s, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hr _
      · exact absurd ⟨x, hx⟩ hs
end GlobalTheory.CompanionTheory.ChainInd
