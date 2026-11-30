-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.intersection_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:22:51.634209+00:00
-- url     : https://prove2.me/submissions/2d7e93af-273b-4a77-8b23-7ac2a185ba1b

import Definitions.hex_73.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Exists
import Definitions.hex_cb.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MultiIsProjVarFOfRatDiv
import Theorems.hex_08.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_multi_isProjVarF_of_ratDiv
import Theorems.hex_5a.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_multi_eval_sec
import Theorems.hex_4c.hex_95.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_multi_swap_last_two
import Theorems.hex_d2.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_cycEval_congr
import Theorems.hex_6c.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isRatSection_sec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution {I : IFamily F ι} (hI : IsFieldIntersection I) (n : ℕ) :
    ∀ (V : Ideal (MRingOver F ι)) (L : Fin n → K → ℤ) (σ : Equiv.Perm (Fin n)),
      IsProjVarF V n → I V n (L ∘ σ) = I V n L := by
  induction n with
  | zero =>
    intro V L σ _
    congr 1
    funext i
    exact i.elim0
  | succ n ih =>
    have hcs : ∀ (V : Ideal (MRingOver F ι)) (L : Fin (n + 1) → K → ℤ) (x y : Fin n),
        IsProjVarF V (n + 1) → I V (n + 1) (L ∘ Equiv.swap x.castSucc y.castSucc) = I V (n + 1) L := by
      intro V L x y hV
      rw [multi_eval_sec hI hV, multi_eval_sec hI hV (L := L)]
      have e1 : (L ∘ Equiv.swap x.castSucc y.castSucc) (Fin.last n) = L (Fin.last n) := by
        simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last x).symm (Fin.castSucc_ne_last y).symm]
      have e2 : Fin.init (L ∘ Equiv.swap x.castSucc y.castSucc) = Fin.init L ∘ Equiv.swap x y := by
        funext i
        simp only [Fin.init, Function.comp_apply]
        rw [(Fin.castSucc_injective n).swap_apply]
      rw [e1, e2]
      apply cycEval_congr
      intro W hW
      exact ih W _ _ (multi_isProjVarF_of_ratDiv hV (isRatSection_sec hV.1 _) hW)
    have hlast : ∀ (V : Ideal (MRingOver F ι)) (L : Fin (n + 1) → K → ℤ) (x : Fin n),
        IsProjVarF V (n + 1) → I V (n + 1) (L ∘ Equiv.swap x.castSucc (Fin.last n)) =
          I V (n + 1) L := by
      intro V L x hV
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (Fin.pos x).ne'
      by_cases hx : x = Fin.last m
      · subst hx
        exact multi_swap_last_two hI hV L
      · have hxk : x.castSucc ≠ (Fin.last m).castSucc := fun h => hx (Fin.castSucc_injective _ h)
        have hxl : x.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last _
        have e : Equiv.swap x.castSucc (Fin.last (m + 1)) =
            Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) *
              Equiv.swap x.castSucc (Fin.last m).castSucc *
                Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) := by
          rw [Equiv.swap_mul_swap_mul_swap hxk hxl, Equiv.swap_comm]
        rw [e, Equiv.Perm.coe_mul, Equiv.Perm.coe_mul]
        change I V (m + 1 + 1) (((L ∘ Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1))) ∘
          Equiv.swap x.castSucc (Fin.last m).castSucc) ∘
            Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1))) = _
        rw [multi_swap_last_two hI hV, hcs V _ x (Fin.last m) hV, multi_swap_last_two hI hV]
    have hsw : ∀ (V : Ideal (MRingOver F ι)) (L : Fin (n + 1) → K → ℤ) (x y : Fin (n + 1)),
        IsProjVarF V (n + 1) → I V (n + 1) (L ∘ Equiv.swap x y) = I V (n + 1) L := by
      intro V L x y hV
      by_cases hx : x = Fin.last n
      · by_cases hy : y = Fin.last n
        · subst hx; subst hy
          rw [Equiv.swap_self, Equiv.coe_refl, Function.comp_id]
        · obtain ⟨y', rfl⟩ := Fin.exists_castSucc_eq.mpr hy
          subst hx
          rw [Equiv.swap_comm]
          exact hlast V L y' hV
      · obtain ⟨x', rfl⟩ := Fin.exists_castSucc_eq.mpr hx
        by_cases hy : y = Fin.last n
        · subst hy
          exact hlast V L x' hV
        · obtain ⟨y', rfl⟩ := Fin.exists_castSucc_eq.mpr hy
          exact hcs V L x' y' hV
    intro V L σ hV
    revert L
    refine Equiv.Perm.swap_induction_on
      (motive := fun σ => ∀ L : Fin (n + 1) → K → ℤ, I V (n + 1) (L ∘ σ) = I V (n + 1) L) σ
      (fun L => by simp) (fun f x y _ hf L => ?_)
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hf, hsw V L x y hV]
end ReciprocityTheory.ChartRestriction.G.AI.I1
