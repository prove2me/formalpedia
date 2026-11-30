-- Prove2me | solution 1 for GlobalTheory.FlagPoly.WallNear.vanNear_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:34.319511+00:00
-- url     : https://prove2.me/submissions/e64a1587-5d8a-4c02-a8a3-1d56501da2db

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_30.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisibleStatement
import Definitions.hex_b4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominantStatement
import Definitions.hex_17.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallOnWallsNearDiscriminant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.WallNear
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.WallNear
theorem _root_.solution {P : Pol ι N} {τ : ι} {a b : Fin N} (c d : Fin N)
    (hP : rename (swapAt τ c d) P = -P) (h : VanNear P τ a b) :
    VanNear P τ (Equiv.swap c d a) (Equiv.swap c d b) := by
  obtain ⟨U, hU, ⟨x, hx, hxe⟩, hv⟩ := h
  let T : (ι → Fin N → ℝ) → (ι → Fin N → ℝ) :=
    fun y t i => y (swapAt τ c d (t, i)).1 (swapAt τ c d (t, i)).2
  have hT : Continuous T := by
    refine continuous_pi fun t => continuous_pi fun i => ?_
    exact (continuous_apply _).comp (continuous_apply _)
  have hTT : ∀ y, T (T y) = y := by
    intro y; funext t i
    by_cases ht : t = τ <;> simp [T, swapAt, ht]
  have hTτ : ∀ y i, T y τ i = y τ (Equiv.swap c d i) := by
    intro y i; simp [T, swapAt]
  refine ⟨T ⁻¹' U, hU.preimage hT, ⟨T x, by simpa [hTT] using hx, ?_⟩, fun y hy hye => ?_⟩
  · rw [← hTτ (T x), ← hTτ (T x), hTT]; exact hxe
  · have h1 := hv (T y) hy (by rw [hTτ, hTτ]; exact hye)
    have h2 : ev (T y) P = ev y (rename (swapAt τ c d) P) := by
      unfold ev
      rw [eval_rename]; rfl
    rw [h2, hP] at h1
    simpa [ev] using h1
end GlobalTheory.FlagPoly.WallNear
