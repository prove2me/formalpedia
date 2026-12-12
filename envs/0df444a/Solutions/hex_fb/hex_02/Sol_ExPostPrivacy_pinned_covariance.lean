-- Prove2me | solution 1 for ExPostPrivacy.pinned_covariance
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:15:50.376128+00:00
-- url     : https://prove2.me/submissions/21944724-41ad-49be-9010-4619a3a0d940

import Definitions.hex_34.hex_82.Def_ExPostPrivacy_Bridges
open MeasureTheory ProbabilityTheory Filter Topology ExPostPrivacy
open scoped ENNReal NNReal
noncomputable section

theorem solution {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℝ≥0 → Ω → Vec d) (hB : VectorBM B μ)
    (A : Ω → Vec d) (hA : Measurable A) (h2 : MemLp A 2 μ) (b : Vec d)
    (hind : IndepFun A (fun w t => B t w) μ) (T : ℝ≥0) (hT : 0 < T)
    (s t : ℝ≥0) (hs : s ≤ T) (ht : t ≤ T) (i j : Fin d) :
    bridgeCov μ (pinned T A b B) s t i j =
      (1-(s : ℝ)/T)*(1-(t : ℝ)/T) * covariance (fun w => A w i) (fun w => A w j) μ +
      (if i = j then min (s : ℝ) (t : ℝ) - (s : ℝ)*t/T else 0) := by
  have : IsProbabilityMeasure μ := hB.1
  let L := fun i w => A w i
  let W := fun t i w => B t w i
  let c := fun u : ℝ≥0 => (u:ℝ)/T
  let P := fun u i => (1-c u) • L i
  let Q := fun u i => W u i - c u • W T i
  have hL (i : Fin d) : MemLp (L i) 2 μ :=
    h2.of_le ((measurable_pi_apply i).comp hA).aestronglyMeasurable
      (ae_of_all _ (fun w => norm_le_pi_norm (A w) i))
  have hW (u : ℝ≥0) (i : Fin d) : MemLp (W u i) 2 μ :=
    ((hB.2.2.1 i).isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have hP (u : ℝ≥0) (i : Fin d) : MemLp (P u i) 2 μ := (hL i).const_smul _
  have hQ (u : ℝ≥0) (i : Fin d) : MemLp (Q u i) 2 μ := (hW u i).sub ((hW T i).const_smul _)
  have hPQ (u v : ℝ≥0) (i j : Fin d) : covariance (P u i) (Q v j) μ = 0 :=
    (hind.comp (φ := fun y : Vec d => (1-c u) * y i)
      (ψ := fun z : ℝ≥0 → Vec d => z v j - c v * z T j) (by fun_prop) (by fun_prop)).covariance_eq_zero
        (hP u i) (hQ v j)
  have hWW (u v : ℝ≥0) : covariance (W u i) (W v j) μ =
      if i = j then min (u:ℝ) (v:ℝ) else 0 := by
    split_ifs with h
    · subst j
      exact (hB.2.2.1 i).covariance_eval u v
    · exact ((hB.2.2.2.indepFun h).comp (measurable_pi_apply u)
        (measurable_pi_apply v)).covariance_eq_zero (hW u i) (hW v j)
  have hpin (u : ℝ≥0) (i : Fin d) : (fun w => pinned T A b B u w i) =
      fun w => (P u i + Q u i) w + c u * b i := by
    funext w
    simp only [P, Q, W, L, c, pinned, interpolate, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  unfold bridgeCov
  rw [hpin, hpin, covariance_add_const_left (((hP s i).add (hQ s i)).integrable (by norm_num)),
    covariance_add_const_right (((hP t j).add (hQ t j)).integrable (by norm_num)),
    covariance_add_left (hP s i) (hQ s i) ((hP t j).add (hQ t j)),
    covariance_add_right (hP s i) (hP t j) (hQ t j),
    covariance_add_right (hQ s i) (hP t j) (hQ t j),
    hPQ, covariance_comm (Q s i) (P t j), hPQ, add_zero, zero_add]
  congr 1
  · unfold P
    rw [covariance_smul_left, covariance_smul_right, ← mul_assoc]
  unfold Q
  rw [covariance_sub_sub (hW s i) ((hW T i).const_smul _) (hW t j) ((hW T j).const_smul _),
    covariance_smul_right, covariance_smul_left, covariance_smul_left, covariance_smul_right,
    hWW, hWW, hWW, hWW, min_self, min_eq_left (show (s:ℝ) ≤ T from hs),
    min_eq_right (show (t:ℝ) ≤ T from ht)]
  have htr : (0:ℝ) < T := hT
  unfold c
  split_ifs <;> field_simp <;> ring
