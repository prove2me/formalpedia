-- Prove2me | solution 1 for GlobalTheory.FlagPoly.WallNear.near_discriminant_multiple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:31:03.74286+00:00
-- url     : https://prove2.me/submissions/e6da65de-2e07-468c-8ef6-d076f3f42c74

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_30.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisibleStatement
import Definitions.hex_b4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominantStatement
import Definitions.hex_17.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallOnWallsNearDiscriminant
import Theorems.hex_5b.hex_92.Thm_GlobalTheory_FlagPoly_WallNear_near_kernel
import Theorems.hex_50.hex_96.Thm_GlobalTheory_FlagPoly_WallNear_vanNear_all
import Theorems.hex_10.hex_59.Thm_GlobalTheory_FlagPoly_WallNear_finite_deg
import Theorems.hex_ba.hex_a9.Thm_GlobalTheory_FlagPoly_WallNear_finiteDimensional_antiSub
import Theorems.hex_37.hex_e7.Thm_GlobalTheory_T_vanishing_on_walls_divisible
import Theorems.hex_c2.hex_4e.Thm_GlobalTheory_T_wall_set_compact_dominant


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
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (j : ℕ), 1 ≤ j → j < N → ∃ C : ℝ, 0 < C ∧ ∀ (P : Pol ι N) (e : ℝ), 0 ≤ e → P.IsHomogeneous (dimFl ι N + 1) → AntiL j P → (∀ τ, ∀ lam ∈ wallSet (N := N) j τ (1 / (4 * (N : ℝ))), |ev lam P| ≤ e) → ∃ al be : ι → ℝ, CoefLe (P - delPol ι N * invForm j al be) (C * e) := by
  intro ι _ _ N j hj hjN
  set n := dimFl ι N + 1 with hn
  haveI := finite_deg (ι := ι) (N := N) n
  haveI := finiteDimensional_antiSub (ι := ι) (N := N) j n
  obtain ⟨C, hC, H⟩ := near_kernel (V := antiSub ι N j n)
    (S := Σ τ : ι, wallSet (N := N) j τ (1 / (4 * (N : ℝ))))
    (M := {m : (ι × Fin N) →₀ ℕ // m.degree = n})
    (fun s => (aeval (R := ℝ) (fun x : ι × Fin N => s.2.1 x.1 x.2)).toLinearMap ∘ₗ (antiSub ι N j n).subtype)
    (fun m => lcoeff ℝ m.1 ∘ₗ (antiSub ι N j n).subtype)
  refine ⟨C, hC, fun P e he hP hA hs => ?_⟩
  obtain ⟨u, hu, hb⟩ := H ⟨P, hP, hA⟩ e he (fun s => by
    simpa [ev, aeval_eq_eval] using hs s.1 s.2.1 s.2.2)
  have hu' : ∀ τ, ∀ lam ∈ wallSet (N := N) j τ (1 / (4 * (N : ℝ))), ev lam u.1 = 0 := by
    intro τ lam hl
    simpa [ev, aeval_eq_eval] using hu ⟨τ, lam, hl⟩
  obtain ⟨al, be, hab⟩ := GlobalTheory.T.vanishing_on_walls_divisible ι N j u.1 u.2.1 u.2.2 (fun τ a b ha hb => by
    refine vanNear_all hj hjN u.2.2 τ ?_ a b ha hb
    obtain ⟨-, -, U, hU, ⟨x, hx, hg⟩, hw⟩ := GlobalTheory.T.wall_set_compact_dominant ι N j τ hj hjN
    refine ⟨U, hU, ⟨x, hx, hg _ _ (by simp; omega) rfl⟩, fun y hy hye => hu' τ y (hw y hy ?_)⟩
    intro c d h1 h2
    have hc : c = ⟨j - 1, lt_of_le_of_lt (Nat.sub_le j 1) hjN⟩ := Fin.ext (by simp; omega)
    have hd : d = ⟨j, hjN⟩ := Fin.ext h2
    rw [hc, hd]; exact hye)
  refine ⟨al, be, fun m => ?_⟩
  rw [← hab]
  by_cases hm : m.degree = n
  · simpa using hb ⟨m, hm⟩
  · rw [(hP.sub u.2.1).coeff_eq_zero hm, abs_zero]; positivity
end GlobalTheory.FlagPoly.WallNear
