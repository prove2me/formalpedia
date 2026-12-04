-- Prove2me | solution 1 for GlobalTheory.PeriodFormPos.real_pos_of_discrete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:28:25.335944+00:00
-- url     : https://prove2.me/submissions/d7611642-e820-44e4-ab2e-749791dabb37

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d7.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrderStatement
import Definitions.hex_0a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocalStatement
import Definitions.hex_3c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RealPosOfDiscrete
import Theorems.hex_18.hex_41.Thm_GlobalTheory_PeriodFormPos_real_pos_of_int_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.PeriodFormPos
namespace GlobalTheory.PeriodFormPos
theorem _root_.solution {X ι : Type} [AddCommGroup X] [Fintype ι] (b : Module.Basis ι ℤ X)
    (β : X → X → ℝ) (hs : ∀ a a', β a a' = β a' a)
    (hadd : ∀ a a' y, β (a + a') y = β a y + β a' y) (c : ℝ) (hc : 0 < c)
    (hint : ∀ a a', ∃ n : ℤ, β a a' = c * n) (hpos : ∀ a, a ≠ 0 → 0 < β a a)
    (x : ι → ℝ) (hx : x ≠ 0) : 0 < ∑ i, ∑ k, x i * x k * β (b i) (b k) := by
  choose n hn using hint
  have hsum : ∀ (z : ι → ℤ) (y : X), β (∑ i, z i • b i) y = ∑ i, (z i : ℝ) * β (b i) y := by
    intro z y
    have := map_sum (AddMonoidHom.mk' (fun a => β a y) (fun a a' => hadd a a' y))
      (fun i => z i • b i) Finset.univ
    simp only [map_zsmul, AddMonoidHom.mk'_apply, zsmul_eq_mul] at this
    exact this
  have key := real_pos_of_int_pos (fun i k => n (b i) (b k)) (fun i k => by
      have h := hs (b i) (b k)
      rw [hn, hn] at h
      exact_mod_cast mul_left_cancel₀ hc.ne' h) (fun z hz => by
      have hne : ∑ i, z i • b i ≠ 0 := fun h =>
        hz (funext (Fintype.linearIndependent_iff.1 b.linearIndependent z h))
      have h := hpos _ hne
      rw [hsum] at h
      have h2 : ∑ i, (z i : ℝ) * β (b i) (∑ k, z k • b k) =
          c * ((∑ i, ∑ k, z i * z k * n (b i) (b k) : ℤ) : ℝ) := by
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hs, hsum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hs, hn]
        ring
      rw [h2] at h
      exact_mod_cast (mul_pos_iff_of_pos_left hc).1 h) x hx
  have h3 : ∑ i, ∑ k, x i * x k * β (b i) (b k) =
      c * ∑ i, ∑ k, x i * x k * (n (b i) (b k) : ℝ) := by
    simp only [Finset.mul_sum, hn]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h3]
  exact mul_pos hc key
end GlobalTheory.PeriodFormPos
