-- Prove2me | solution 1 for GlobalTheory.Mom.Setup.standing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:14:06.303127+00:00
-- url     : https://prove2.me/submissions/94fab3b4-4439-4a8a-9d78-483230a15a12

import Mathlib
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PrCloudAddPrNode
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_Mom_InPP_mono
import Theorems.hex_26.hex_9a.Thm_GlobalTheory_Mom_IsRange_mono
import Theorems.hex_70.hex_70.Thm_GlobalTheory_Mom_Setup_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_67.hex_d0.Thm_GlobalTheory_Mom_IsRange_le_gap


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
namespace GlobalTheory.Mom
namespace Setup
theorem _root_.solution {q' : ℝ} (hS : Setup k r c Ch P lam bv h q' R) (hk : 1 ≤ k) (hCh : 915 ≤ Ch)
    (hCg : 1 ≤ Cg) (hC₀ : 10 ^ 4 ≤ C₀) (hq : 0 ≤ q) (h1 : q + r + 2 ≤ q') (h2 : Cg * (2 * r + 2 : ℝ) ^ 3 ≤ 100 * q')
    (h3 : C₀ * ((2 * r + k + 1 : ℕ) : ℝ) ^ 7 ≤ bv) : Standing k r c Ch Cg C₀ P lam bv h q R := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  exact ⟨hk, hS.2.2.1.1, hCh, hCg, hC₀, hq, hS.mono (by linarith),
    fun i j hij => h2.trans (hS.2.2.1.le_gap hS.2.1 hij), h3,
    fun μ hμ => hS.2.2.2.2 μ (hμ.mono h1)⟩
end Setup
end GlobalTheory.Mom
