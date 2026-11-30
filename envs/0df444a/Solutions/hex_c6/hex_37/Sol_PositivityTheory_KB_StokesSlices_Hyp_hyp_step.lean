-- Prove2me | solution 1 for PositivityTheory.KB.StokesSlices.Hyp.hyp_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:59:00.555185+00:00
-- url     : https://prove2.me/submissions/5e018cec-98bf-46c3-9199-0e6e524913d2

import Definitions.hex_c7.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SubSlice
import Definitions.hex_7a.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_InsertNthSuccEq
import Theorems.hex_a1.hex_ea.Thm_P2M_PositivityTheory_KB_StokesSlices_Hyp_measurableSet___1838f65b01d0
import Theorems.hex_f2.hex_4c.Thm_PositivityTheory_KB_StokesSlices_Hyp_preimage_invC
import Theorems.hex_68.hex_71.Thm_PositivityTheory_KB_StokesSlices_Hyp_mp_invC
import Theorems.hex_27.hex_a4.Thm_PositivityTheory_KB_StokesSlices_Hyp_insertNth_succ_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Function MeasureTheory
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StokesSlices
open PositivityTheory.KB.StokesSlices.Hyp
variable {n : ℕ}
namespace PositivityTheory.KB.StokesSlices.Hyp
theorem _root_.solution (m : ℕ) (G : (Fin (m + 1) → ℝ) → ℝ) (i : Fin m) :
    ∫ s in Δ m, G (i.succ.insertNth (1 - ∑ j, s j) s) =
      ∫ s in Δ m, G (i.castSucc.insertNth (1 - ∑ j, s j) s) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := i.pos; omega⟩
  have h := (mp_invC i).setIntegral_preimage_emb (invCE i).measurableEmbedding
    (fun s => G (i.castSucc.insertNth (1 - ∑ j, s j) s)) (Δ (n + 1))
  rw [preimage_invC] at h
  rw [← h]
  refine setIntegral_congr_fun (measurableSet_Δ _) fun s _ => ?_
  exact congrArg G (insertNth_succ_eq i s)
end PositivityTheory.KB.StokesSlices.Hyp
