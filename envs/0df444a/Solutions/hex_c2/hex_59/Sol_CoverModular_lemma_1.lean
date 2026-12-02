-- Prove2me | solution 1 for CoverModular.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @ywei
-- created : 2026-12-02T02:50:25.141913+00:00
-- url     : https://prove2.me/submissions/446e1b40-1893-467c-9e2b-a42218a35267

import Definitions.hex_b6.hex_f1.Def_CoverModular_lpValue
import Definitions.hex_cc.hex_94.Def_CoverModular_IsDualFeasible

open CoverModular
open scoped BigOperators

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem solution (c : I → ℝ) (d : J → ℝ) (p : I → J → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ j, 0 ≤ d j) (hp : ∀ i j, 0 ≤ p i j)
    (S T : Finset (I × J)) (α : I → ℝ) (β : J → ℝ) (hαβ : IsDualFeasible p S α β) :
    lpValue c d p (S ∪ T) ≤ ∑ i, c i * α i + ∑ j, d j * β j +
      ∑ a ∈ T \ S, min (c a.1) (d a.2) * max (p a.1 a.2 - α a.1 - β a.2) 0 := by
  rcases hαβ with ⟨hprice, hα, hβ⟩
  unfold lpValue
  apply csSup_le
  · refine ⟨profit p (fun _ _ => 0), ⟨(fun _ _ => 0), ?_, rfl⟩⟩
    exact ⟨fun _ _ => le_rfl, fun _ _ _ => rfl,
      fun i => by simpa [network] using hc i,
      fun j => by simpa [network] using hd j⟩
  · rintro y ⟨x, hx, rfl⟩
    rcases hx with ⟨hx0, hxOff, hSupply, hDemand⟩
    change (∀ i j, (i, j) ∉ S ∪ T → x i j = 0) at hxOff
    change (∀ i, ∑ j, x i j ≤ c i) at hSupply
    change (∀ j, ∑ i, x i j ≤ d j) at hDemand
    let correction : I × J → ℝ := fun a =>
      min (c a.1) (d a.2) * max (p a.1 a.2 - α a.1 - β a.2) 0
    have hArc (i : I) (j : J) :
        p i j * x i j ≤ α i * x i j + β j * x i j +
          (if (i, j) ∈ T \ S then correction (i, j) else 0) := by
      by_cases hi : (i, j) ∈ S
      · simpa [Finset.mem_sdiff, hi, add_mul] using
          mul_le_mul_of_nonneg_right (hprice i j hi) (hx0 i j)
      · by_cases hj : (i, j) ∈ T
        · rw [if_pos (Finset.mem_sdiff.mpr ⟨hj, hi⟩)]
          have hflow : x i j ≤ min (c i) (d j) :=
            le_min
              ((Finset.single_le_sum (fun k _ => hx0 i k) (Finset.mem_univ j)).trans
                (hSupply i))
              ((Finset.single_le_sum (fun k _ => hx0 k j) (Finset.mem_univ i)).trans
                (hDemand j))
          have hprice' : p i j ≤ α i + β j + max (p i j - α i - β j) 0 := by
            linarith only [le_max_left (p i j - α i - β j) 0]
          calc
            p i j * x i j ≤ (α i + β j + max (p i j - α i - β j) 0) * x i j :=
              mul_le_mul_of_nonneg_right hprice' (hx0 i j)
            _ = α i * x i j + β j * x i j + x i j * max (p i j - α i - β j) 0 := by ring
            _ ≤ _ := add_le_add le_rfl
              (mul_le_mul_of_nonneg_right hflow (le_max_right _ _))
        · have hout : (i, j) ∉ S ∪ T := by simp [hi, hj]
          simp [Finset.mem_sdiff, hj, hxOff i j hout]
    have hSupplyCost : (∑ i, ∑ j, α i * x i j) ≤ ∑ i, c i * α i := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.mul_sum, mul_comm (c i) (α i)]
      exact mul_le_mul_of_nonneg_left (hSupply i) (hα i)
    have hDemandCost : (∑ i, ∑ j, β j * x i j) ≤ ∑ j, d j * β j := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.mul_sum, mul_comm (d j) (β j)]
      exact mul_le_mul_of_nonneg_left (hDemand j) (hβ j)
    have hCorrection :
        (∑ i, ∑ j, if (i, j) ∈ T \ S then correction (i, j) else 0) =
          ∑ a ∈ T \ S, correction a := by
      let term : I × J → ℝ := fun a => if a ∈ T \ S then correction a else 0
      change (∑ i, ∑ j, term (i, j)) = _
      calc
        (∑ i, ∑ j, term (i, j)) = ∑ a : I × J, term a := by
          rw [← Finset.univ_product_univ, Finset.sum_product]
        _ = _ := by
          dsimp [term]
          rw [← Finset.sum_filter]
          have hfilter : Finset.univ.filter (fun a => a ∈ T \ S) = T \ S := by
            ext a
            simp
          rw [hfilter]
    calc
      profit p x ≤ ∑ i, ∑ j,
          (α i * x i j + β j * x i j + (if (i, j) ∈ T \ S then correction (i, j) else 0)) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hArc i j))
      _ = (∑ i, ∑ j, α i * x i j) + (∑ i, ∑ j, β j * x i j) + ∑ a ∈ T \ S, correction a := by
        simp only [Finset.sum_add_distrib, hCorrection]
      _ ≤ _ := add_le_add (add_le_add hSupplyCost hDemandCost) le_rfl
