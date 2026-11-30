-- Prove2me | solution 1 for GlobalTheory.Mom.Standing.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:45:43.413063+00:00
-- url     : https://prove2.me/submissions/8884135f-65a2-42a6-9276-986cbcd33b55

import Mathlib
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PrCloudAddPrNode
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_Mom_InPP_mono
import Theorems.hex_26.hex_9a.Thm_GlobalTheory_Mom_IsRange_mono
import Theorems.hex_70.hex_70.Thm_GlobalTheory_Mom_Setup_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Mom
variable {k r : ℕ}
attribute [instance] Flag.nG Flag.iP
variable {c Ch Cg C₀ bv h q : ℝ} {P : Mat k r} {lam μ : Fin (2 * r + k + 1) → ℝ}
  {R : (Fin (2 * r + k + 1) → ℝ) → HRep k r}
open GlobalTheory.Mom.Standing
namespace GlobalTheory.Mom.Standing
theorem _root_.solution {q' : ℝ} (H : Standing k r c Ch Cg C₀ P lam bv h q' R) (h0 : 0 ≤ q) (hq : q ≤ q') :
    Standing k r c Ch Cg C₀ P lam bv h q R := by
  obtain ⟨a1, a2, a3, a4, a5, -, a7, a8, a9, a10⟩ := H
  exact ⟨a1, a2, a3, a4, a5, h0, a7.mono hq, a8, a9, fun μ hμ => a10 μ (hμ.mono (by linarith))⟩
end GlobalTheory.Mom.Standing
