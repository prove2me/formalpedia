-- Prove2me | solution 1 for ssc_d1_packing_load
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:07.184584+00:00
-- url     : https://prove2.me/submissions/8d33bde1-b280-409a-9492-8729bc3a18e8

import Theorems.hex_e1.hex_53.Thm_ssc_d1_packing_collisions
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
private theorem firstMoment {l r e k : ℕ} (ends : Fin e → Fin l × Fin r) (f : Ssc.D1.Coloring l r k) :
    Finset.univ.sum (Ssc.D1.labelLoad ends f) = e := by
  change Finset.univ.sum (fun γ => (Finset.univ.filter (fun i => Ssc.D1.edgeColor ends f i = γ)).card) = e
  simpa using (Finset.sum_fiberwise' Finset.univ (Ssc.D1.edgeColor ends f)
    (fun _ => (1:ℕ)))

private theorem secondMoment {l r e k : ℕ} (ends : Fin e → Fin l × Fin r) (f : Ssc.D1.Coloring l r k) :
    Finset.univ.sum (fun γ => (Ssc.D1.labelLoad ends f γ)^2) = Ssc.D1.collisions ends f := by
  classical
  have individual (i : Fin e) : Finset.univ.sum (fun j =>
      if Ssc.D1.edgeColor ends f i = Ssc.D1.edgeColor ends f j then (1:ℕ) else 0) =
      Ssc.D1.labelLoad ends f (Ssc.D1.edgeColor ends f i) := by
    simp [Ssc.D1.labelLoad, eq_comm]
  unfold Ssc.D1.collisions
  simp_rw [individual]
  rw [← Finset.sum_fiberwise' Finset.univ (Ssc.D1.edgeColor ends f) (Ssc.D1.labelLoad ends f)]
  simp [Ssc.D1.labelLoad, sq]

theorem solution {l r e : ℕ} (ends : Fin e → Fin l × Fin r) (k Δ : ℕ) (hk : 0 < k)
    (leftDegree : ∀ v, (Finset.univ.filter (fun i => (ends i).1 = v)).card ≤ Δ)
    (rightDegree : ∀ v, (Finset.univ.filter (fun i => (ends i).2 = v)).card ≤ Δ) :
    ∀ γ : Fin k × Fin k, (Ssc.D1.labelLoad ends (Ssc.D1.greedyColoring ends k hk) γ:ℝ) ≤
      (e:ℝ)/((k:ℝ)*k)+Real.sqrt (2*(e:ℝ)*Δ) := by
  classical
  let f := Ssc.D1.greedyColoring ends k hk
  have bound := ssc_d1_packing_collisions ends k Δ hk leftDegree rightDegree
  let D := (k:ℝ)*k
  let μ := (e:ℝ)/D
  let load := fun γ => (Ssc.D1.labelLoad ends f γ:ℝ)
  have Dpos : 0 < D := by dsimp [D]; positivity
  have center : D*μ = e := by dsimp [μ]; field_simp
  have first : Finset.univ.sum load = e := by dsimp [load]; exact_mod_cast firstMoment ends f
  have second : Finset.univ.sum (fun j => (load j)^2) = (Ssc.D1.collisions ends f:ℝ) := by
    dsimp [load]
    exact_mod_cast secondMoment ends f
  have moment : D*(Ssc.D1.collisions ends f:ℝ) ≤ (e:ℝ)^2 + D*(2*e*Δ) := by
    dsimp [D]
    exact_mod_cast bound
  have normalized : (Ssc.D1.collisions ends f:ℝ) ≤ (e:ℝ)*μ+2*e*Δ := by
    apply le_of_mul_le_mul_left (a := D) _ Dpos
    calc
      _ ≤ _ := moment
      _ = _ := by rw [mul_add]; nlinarith [congrArg (fun x:ℝ => x*e) center]
  have variance : Finset.univ.sum (fun j => (load j-μ)^2) ≤ 2*(e:ℝ)*Δ := by
    have expand (j : Fin k × Fin k) : (load j-μ)^2 = (load j)^2-(2*μ)*load j+μ^2 := by ring
    simp_rw [expand]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, first, second]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    change _ + D*μ^2 ≤ _
    nlinarith [congrArg (fun x:ℝ => μ*x) center]
  intro γ
  have term := (Finset.single_le_sum (f := fun j => (load j-μ)^2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ γ)).trans variance
  change load γ ≤ μ + Real.sqrt (2*(e:ℝ)*Δ)
  nlinarith [Real.sq_sqrt (show 0 ≤ 2*(e:ℝ)*Δ by positivity), Real.sqrt_nonneg (2*(e:ℝ)*Δ)]
