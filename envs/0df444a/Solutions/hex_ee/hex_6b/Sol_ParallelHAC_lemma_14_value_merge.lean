-- Prove2me | solution 1 for ParallelHAC.lemma_14_value_merge
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T03:54:43.353786+00:00
-- url     : https://prove2.me/submissions/44269027-0172-484d-b76d-be208aa3937d

import Mathlib
import Definitions.hex_20.hex_9d.Def_ParallelHAC_WellBehaved
import Definitions.hex_27.hex_cb.Def_ParallelHAC_clusterValue

open ParallelHAC

namespace ParallelHACAux

theorem core (x y z δ : ℝ) (hδ : 0 < δ) (hz : (x + y) / 2 - 2 * δ ≤ z) :
    (2 : ℝ) ^ (-(z / (4 * δ))) ≤
      1 / Real.sqrt 2 * ((2 : ℝ) ^ (-(x / (4 * δ))) + (2 : ℝ) ^ (-(y / (4 * δ)))) := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (2 : ℝ) ^ (-(x / (8 * δ))) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (2 : ℝ) ^ (-(y / (8 * δ))) := ⟨_, rfl⟩
  have hu2 : (2 : ℝ) ^ (-(x / (4 * δ))) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    field_simp
    ring
  have hv2 : (2 : ℝ) ^ (-(y / (4 * δ))) = v ^ 2 := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    field_simp
    ring
  have hexp : -(z / (4 * δ)) ≤ -(x / (8 * δ)) + -(y / (8 * δ)) + 1 / 2 := by
    rw [← sub_nonneg]
    have e : -(x / (8 * δ)) + -(y / (8 * δ)) + 1 / 2 - -(z / (4 * δ)) =
        (z - ((x + y) / 2 - 2 * δ)) / (4 * δ) := by
      field_simp
      ring
    rw [e]
    exact div_nonneg (by linarith) (by positivity)
  have h1 : (2 : ℝ) ^ (-(z / (4 * δ))) ≤ u * v * Real.sqrt 2 := by
    calc (2 : ℝ) ^ (-(z / (4 * δ)))
        ≤ (2 : ℝ) ^ (-(x / (8 * δ)) + -(y / (8 * δ)) + 1 / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = u * v * Real.sqrt 2 := by
          rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), ← hu, ← hv,
            Real.sqrt_eq_rpow]
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 / Real.sqrt 2 := ⟨_, rfl⟩
  have hs : Real.sqrt 2 = 2 * c := by
    rw [hcdef, mul_one_div, eq_div_iff hs0.ne']
    exact Real.mul_self_sqrt (by norm_num)
  have hc : 0 < c := by rw [hcdef]; positivity
  rw [hu2, hv2]
  refine le_trans h1 ?_
  rw [← hcdef, hs]
  nlinarith [mul_nonneg hc.le (sq_nonneg (u - v))]

end ParallelHACAux

theorem solution {V : Type*} [DecidableEq V] (P : Finset V) (k : ℕ) (κ a cΔ b : ℝ)
    (d : Finset V → Finset V → ℝ) (hd : WellBehaved P k κ a cΔ b d)
    (Xt : Finset V) (δt : ℝ) (hXt : Xt.Nonempty) (hXtP : Xt ⊆ P) (hδt : 0 < δt)
    (A B : Finset V) (hA : A.Nonempty) (hAP : A ⊆ P) (hB : B.Nonempty) (hBP : B ⊆ P)
    (hAB : Disjoint A B) (hdAB : d A B ≤ 2 * δt) (hcard : A.card + B.card ≤ Xt.card) :
    clusterValue d Xt δt (A ∪ B) ≤
      1 / Real.sqrt 2 * (clusterValue d Xt δt A + clusterValue d Xt δt B) := by
  have hUn : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
  have hUP : A ∪ B ⊆ P := Finset.union_subset hAP hBP
  have h1 := hd.avgReducible A B Xt hA hAP hB hBP hXt hXtP hAB hcard
  rw [← hd.symm Xt A hXt hXtP hA hAP, ← hd.symm Xt B hXt hXtP hB hBP,
    ← hd.symm Xt (A ∪ B) hXt hXtP hUn hUP] at h1
  unfold clusterValue
  exact ParallelHACAux.core _ _ _ δt hδt (by linarith)
