-- Prove2me | solution 1 for PositivityTheory.CW.PageTheorem.sob_le_flatMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:41:35.012099+00:00
-- url     : https://prove2.me/submissions/02c3c14b-f95d-44bf-9d26-98ea814a324a

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_d2.hex_45.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_PageTheorem
import Theorems.hex_ee.hex_01.Thm_PositivityTheory_CW_PageTheorem_sob_flatMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_70.hex_0e.Thm_GlobalTheory_TypeSum_sobNorm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.LowTypeDetermined Filter Topology
open PositivityTheory PositivityTheory.CW PositivityTheory.CW.PageTheorem
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)}
namespace PositivityTheory.CW.PageTheorem
theorem _root_.solution (f : ℕ → List (List (Mx n))) (w : H) {i k : ℕ} (hik : i ≤ k) :
    sobNorm σ (f i) w ≤ sobNorm σ ((List.range (k + 1)).flatMap f) w := by
  rw [sob_flatMap]
  exact List.single_le_sum (fun x hx => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact sobNorm_nonneg _ _ _) _ (List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩)
end PositivityTheory.CW.PageTheorem
