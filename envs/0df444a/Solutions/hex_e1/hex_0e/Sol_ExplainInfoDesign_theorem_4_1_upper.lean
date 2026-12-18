-- Prove2me | solution 1 for ExplainInfoDesign.theorem_4_1_upper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:00:44.299625+00:00
-- url     : https://prove2.me/submissions/69ef5848-cbeb-4b6f-b433-4bb7ea5a673d

import Mathlib
import Definitions.hex_6a.hex_9a.Def_ExplainInfoDesign_ConvexPartitional

open MeasureTheory Set

namespace ExplainInfoDesign.U41

noncomputable def vtx (m : ℕ) : Option (Fin m) → (Fin m → ℝ)
  | none => fun _ => 1/4
  | some j => fun i => if i = j then 3/4 else 1/4

noncomputable def ctr (m : ℕ) : Fin m → ℝ := fun _ => 1/4 + 1/(2*((m:ℝ)+1))

noncomputable def β (m : ℕ) : Option (Fin m) → (Fin m → ℝ) → ℝ
  | none => fun y => 1 + (m:ℝ)/2 - 2 * ∑ i, y i
  | some j => fun y => 2 * y j - 1/2

lemma sum_ite_fin {m : ℕ} (j : Fin m) (a b : ℝ) :
    ∑ i : Fin m, (if i = j then a else b) = (a - b) + m * b := by
  have : ∀ i : Fin m, (if i = j then a else b) = b + (if i = j then a - b else 0) := by
    intro i; split_ifs <;> ring
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma vtx_mem {m : ℕ} (o : Option (Fin m)) (i : Fin m) : 1/4 ≤ vtx m o i ∧ vtx m o i ≤ 3/4 := by
  cases o with
  | none => simp [vtx]; norm_num
  | some j => simp only [vtx]; split_ifs <;> norm_num

lemma β_vtx {m : ℕ} (o o' : Option (Fin m)) : β m o (vtx m o') = if o = o' then 1 else 0 := by
  cases o with
  | none =>
    cases o' with
    | none =>
      simp only [β, vtx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        if_true]
      ring
    | some j =>
      simp only [β, vtx]
      rw [sum_ite_fin]
      simp; ring
  | some j =>
    cases o' with
    | none => simp [β, vtx]; norm_num
    | some j' =>
      simp only [β, vtx, Option.some.injEq]
      split_ifs <;> norm_num

lemma abs_coord_le {m : ℕ} (y z : Fin m → ℝ) (i : Fin m) : |y i - z i| ≤ ‖y - z‖ := by
  have := norm_le_pi_norm (y - z) i
  simpa [Real.norm_eq_abs] using this

lemma β_lip {m : ℕ} (hm : 1 ≤ m) (o : Option (Fin m)) (y z : Fin m → ℝ) :
    |β m o y - β m o z| ≤ 2 * m * ‖y - z‖ := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn := norm_nonneg (y - z)
  cases o with
  | none =>
    simp only [β]
    have h1 : |∑ i, (y i - z i)| ≤ ∑ i : Fin m, ‖y - z‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => abs_coord_le y z i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [Finset.sum_sub_distrib] at h1
    have : 1 + (m:ℝ)/2 - 2 * ∑ i, y i - (1 + (m:ℝ)/2 - 2 * ∑ i, z i)
        = -2 * ∑ i, (y i - z i) := by rw [Finset.sum_sub_distrib]; ring
    rw [this, abs_mul]; norm_num; linarith
  | some j =>
    simp only [β]
    have h1 := abs_coord_le y z j
    have : 2 * y j - 1/2 - (2 * z j - 1/2) = 2 * (y j - z j) := by ring
    rw [this, abs_mul]; norm_num; nlinarith

lemma mem_cube_iff' {m : ℕ} (θ : Fin m → ℝ) : θ ∈ cube m ↔ ∀ k, 0 ≤ θ k ∧ θ k ≤ 1 := by
  simp only [cube, mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
  exact ⟨fun h k => ⟨h.1 k, h.2 k⟩, fun h => ⟨fun k => (h k).1, fun k => (h k).2⟩⟩

lemma β_bound {m : ℕ} (hm : 1 ≤ m) (o : Option (Fin m)) {θ : Fin m → ℝ} (hθ : θ ∈ cube m) :
    |β m o θ| ≤ 4 * m := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [mem_cube_iff'] at hθ
  cases o with
  | none =>
    simp only [β]
    have h0 : 0 ≤ ∑ i, θ i := Finset.sum_nonneg fun i _ => (hθ i).1
    have h1 : ∑ i, θ i ≤ ∑ i : Fin m, (1:ℝ) := Finset.sum_le_sum fun i _ => (hθ i).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    rw [abs_le]; constructor <;> linarith
  | some j =>
    simp only [β]
    rw [abs_le]; constructor <;> linarith [(hθ j).1, (hθ j).2]

lemma ball_sub_cube {m : ℕ} {r : ℝ} (hr : r ≤ 1/4) (o : Option (Fin m)) :
    Metric.ball (vtx m o) r ⊆ cube m := by
  intro y hy
  rw [mem_cube_iff']
  intro k
  have h := (dist_le_pi_dist y (vtx m o) k).trans_lt (Metric.mem_ball.1 hy)
  rw [Real.dist_eq, abs_lt] at h
  have := vtx_mem o k
  constructor <;> linarith [h.1, h.2]

lemma dist_vtx {m : ℕ} {o o' : Option (Fin m)} (h : o ≠ o') : 1/2 ≤ dist (vtx m o) (vtx m o') := by
  cases o with
  | none =>
    cases o' with
    | none => exact absurd rfl h
    | some j =>
      refine le_trans ?_ (dist_le_pi_dist _ _ j)
      simp [vtx, Real.dist_eq]; norm_num [abs_of_neg]
  | some j =>
    refine le_trans ?_ (dist_le_pi_dist _ _ j)
    cases o' with
    | none => simp [vtx, Real.dist_eq]; norm_num
    | some j' =>
      have hj : j ≠ j' := fun e => h (by rw [e])
      simp [vtx, Real.dist_eq, hj]; norm_num

lemma ball_disj {m : ℕ} {r : ℝ} (hr : r ≤ 1/4) {o o' : Option (Fin m)} (h : o ≠ o') :
    Disjoint (Metric.ball (vtx m o) r) (Metric.ball (vtx m o') r) :=
  Metric.ball_disjoint_ball (by linarith [dist_vtx h])

lemma sum_vtx (m : ℕ) : ∑ o, vtx m o = ((m:ℝ) + 1) • ctr m := by
  funext i
  rw [Finset.sum_apply, Fintype.sum_option]
  simp only [vtx, ctr, Pi.smul_apply, smul_eq_mul]
  simp_rw [@eq_comm _ i]
  rw [sum_ite_fin]
  field_simp
  ring

lemma vtx_sub (m : ℕ) (i : Fin m) :
    vtx m (some i) - vtx m none = fun j => (1/2 : ℝ) * (if i = j then 1 else 0) := by
  funext j
  simp only [vtx, Pi.sub_apply]
  by_cases h : j = i
  · subst h; simp; norm_num
  · simp [h, Ne.symm h]

lemma sep {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr0 : 0 < r) (hr : 4 * m * (m + 1) * r ≤ 1)
    (y : Option (Fin m) → (Fin m → ℝ)) (hy : ∀ o, y o ∈ Metric.ball (vtx m o) r) :
    Metric.ball (ctr m) r ⊆ convexHull ℝ (range y) := by
  intro z hz
  by_contra hzn
  have hclosed : IsClosed (convexHull ℝ (range y)) := Set.Finite.isClosed_convexHull (𝕜 := ℝ) (Set.finite_range y)
  obtain ⟨f, u, hfz, hfy⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed hzn
  set w : Fin m → ℝ := fun i => f (fun j => if i = j then 1 else 0) with hw
  have hf : ∀ x, f x = ∑ i, x i * w i := by
    intro x
    have := LinearMap.pi_apply_eq_sum_univ (f : (Fin m → ℝ) →ₗ[ℝ] ℝ) x
    simpa [smul_eq_mul] using this
  set W := ∑ i, |w i| with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hlip : ∀ x x', |f x - f x'| ≤ W * ‖x - x'‖ := by
    intro x x'
    rw [hf, hf, ← Finset.sum_sub_distrib, hW, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← sub_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_coord_le x x' i) (abs_nonneg _)
  have hd : ∀ o, -(2 * W * r) < f (vtx m o) - f (ctr m) := by
    intro o
    have h1 := hlip (y o) (vtx m o)
    have h2 := hlip z (ctr m)
    have hy' : ‖y o - vtx m o‖ < r := by rw [← dist_eq_norm]; exact hy o
    have hz' : ‖z - ctr m‖ < r := by rw [← dist_eq_norm]; exact hz
    have h3 : W * ‖y o - vtx m o‖ ≤ W * r := mul_le_mul_of_nonneg_left hy'.le hW0
    have h4 : W * ‖z - ctr m‖ ≤ W * r := mul_le_mul_of_nonneg_left hz'.le hW0
    have h5 := hfy (y o) (subset_convexHull ℝ _ (mem_range_self o))
    rw [abs_le] at h1 h2
    linarith [h1.1, h2.1]
  have hsum : ∑ o, (f (vtx m o) - f (ctr m)) = 0 := by
    rw [Finset.sum_sub_distrib, ← map_sum, sum_vtx, map_smul, Finset.sum_const, Finset.card_univ,
      Fintype.card_option, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
    push_cast; ring
  have hup : ∀ o, f (vtx m o) - f (ctr m) ≤ m * (2 * W * r) := by
    intro o
    have := Finset.single_le_sum (f := fun o => f (vtx m o) - f (ctr m) + 2 * W * r)
      (fun o _ => by linarith [hd o]) (Finset.mem_univ o)
    rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    linarith
  have hwi : ∀ i, |w i| < 4 * (m + 1) * W * r := by
    intro i
    have e1 : f (vtx m (some i)) - f (vtx m none) = w i / 2 := by
      rw [← map_sub, vtx_sub, hf]
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq]; simp; ring
    have a1 := hd (some i); have a2 := hd none; have a3 := hup (some i); have a4 := hup none
    rw [abs_lt]; constructor <;> nlinarith
  have hm1 : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hlt : W < ∑ i : Fin m, 4 * (m + 1) * W * r :=
    Finset.sum_lt_sum_of_nonempty hm1 fun i _ => hwi i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have : (m:ℝ) * (4 * (m + 1) * W * r) = W * (4 * m * (m + 1) * r) := by ring
  rw [this] at hlt
  nlinarith

lemma sig_le_one {E : Type*} [MeasurableSpace E] {K : ℕ} (π : Scheme E K) (s : Fin K) (θ : E) :
    π.sig s θ ≤ 1 := by
  have := Finset.single_le_sum (f := fun t => π.sig t θ) (fun t _ => π.sig_nonneg t θ)
    (Finset.mem_univ s)
  simpa [π.sum_sig θ] using this

lemma integrable_sig {E : Type*} [MeasurableSpace E] {K : ℕ} (F : Measure E) [IsFiniteMeasure F]
    (π : Scheme E K) (s : Fin K) : Integrable (π.sig s) F := by
  refine Integrable.of_bound (π.measurable_sig s).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun θ => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [π.sig_nonneg s θ], sig_le_one π s θ⟩

lemma ae_cube {m : ℕ} {F : Measure (Fin m → ℝ)} (hF : F (cube m)ᶜ = 0) :
    ∀ᵐ θ ∂F, θ ∈ cube m := by
  rw [ae_iff]; exact hF

lemma norm_le_one_of_mem_cube {m : ℕ} {θ : Fin m → ℝ} (h : θ ∈ cube m) : ‖θ‖ ≤ 1 := by
  rw [mem_cube_iff'] at h
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(h k).1, (h k).2]

lemma integrable_sig_smul {m K : ℕ} {F : Measure (Fin m → ℝ)} [IsFiniteMeasure F]
    (hF : F (cube m)ᶜ = 0) (π : Scheme (Fin m → ℝ) K) (s : Fin K) :
    Integrable (fun θ => π.sig s θ • θ) F := by
  refine Integrable.of_bound (((π.measurable_sig s).smul measurable_id).aestronglyMeasurable) 1
    ((ae_cube hF).mono fun θ hθ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (π.sig_nonneg s θ)]
  calc π.sig s θ * ‖θ‖ ≤ 1 * 1 :=
        mul_le_mul (sig_le_one π s θ) (norm_le_one_of_mem_cube hθ) (norm_nonneg _) zero_le_one
    _ = 1 := by norm_num

lemma integral_apply_coord {m : ℕ} {F : Measure (Fin m → ℝ)} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    (hf : Integrable f F) (k : Fin m) : (∫ θ, f θ ∂F) k = ∫ θ, f θ k ∂F := by
  have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).integral_comp_comm hf
  simpa using this.symm

lemma integrable_sig_coord {m K : ℕ} {F : Measure (Fin m → ℝ)} [IsFiniteMeasure F]
    (hF : F (cube m)ᶜ = 0) (π : Scheme (Fin m → ℝ) K) (s : Fin K) (k : Fin m) :
    Integrable (fun θ => π.sig s θ * θ k) F := by
  have h2 : Integrable (fun θ => (π.sig s θ • θ) k) F :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).integrable_comp
      (integrable_sig_smul hF π s)
  simpa using h2

lemma postMean_coord {m K : ℕ} {F : Measure (Fin m → ℝ)} [IsFiniteMeasure F]
    (hF : F (cube m)ᶜ = 0) (π : Scheme (Fin m → ℝ) K) (s : Fin K) (k : Fin m) :
    (postMean F π s) k = (sigProb F π s)⁻¹ * ∫ θ, π.sig s θ * θ k ∂F := by
  simp only [postMean, Pi.smul_apply, smul_eq_mul]
  rw [integral_apply_coord (integrable_sig_smul hF π s) k]
  simp [smul_eq_mul]

lemma postMean_mem_cube {m K : ℕ} {F : Measure (Fin m → ℝ)} [IsFiniteMeasure F]
    (hF : F (cube m)ᶜ = 0) (ρ : Scheme (Fin m → ℝ) K) (s : Fin K) (hp : 0 < sigProb F ρ s) :
    postMean F ρ s ∈ cube m := by
  rw [mem_cube_iff']
  intro k
  rw [postMean_coord hF]
  have hae := ae_cube hF
  have h0 : 0 ≤ ∫ θ, ρ.sig s θ * θ k ∂F :=
    integral_nonneg_of_ae (hae.mono fun θ hθ =>
      mul_nonneg (ρ.sig_nonneg s θ) (((mem_cube_iff' θ).1 hθ) k).1)
  have h1 : ∫ θ, ρ.sig s θ * θ k ∂F ≤ sigProb F ρ s := by
    unfold sigProb
    refine integral_mono_ae (integrable_sig_coord hF ρ s k) (integrable_sig F ρ s)
      (hae.mono fun θ hθ => ?_)
    have := ((mem_cube_iff' θ).1 hθ k).2
    calc ρ.sig s θ * θ k ≤ ρ.sig s θ * 1 := mul_le_mul_of_nonneg_left this (ρ.sig_nonneg s θ)
      _ = ρ.sig s θ := mul_one _
  constructor
  · exact mul_nonneg (inv_nonneg.2 hp.le) h0
  · rw [inv_mul_le_iff₀ hp]; simpa using h1

lemma sigProb_nonneg {m K : ℕ} (F : Measure (Fin m → ℝ)) (π : Scheme (Fin m → ℝ) K) (s : Fin K) :
    0 ≤ sigProb F π s :=
  integral_nonneg fun θ => π.sig_nonneg s θ

lemma continuous_β {m : ℕ} (o : Option (Fin m)) : Continuous (β m o) := by
  cases o with
  | none => simp only [β]; fun_prop
  | some j => simp only [β]; fun_prop

lemma postMean_β {m K : ℕ} {F : Measure (Fin m → ℝ)} [IsFiniteMeasure F]
    (hF : F (cube m)ᶜ = 0) (π : Scheme (Fin m → ℝ) K) (s : Fin K) (hp : 0 < sigProb F π s)
    (o : Option (Fin m)) :
    sigProb F π s * β m o (postMean F π s) = ∫ θ, π.sig s θ * β m o θ ∂F := by
  have hpne : sigProb F π s ≠ 0 := hp.ne'
  have hI := integrable_sig F π s
  cases o with
  | none =>
    simp only [β]
    simp_rw [postMean_coord hF π s]
    have e : ∀ θ : Fin m → ℝ, π.sig s θ * (1 + (m:ℝ)/2 - 2 * ∑ i, θ i)
        = (1 + (m:ℝ)/2) * π.sig s θ - 2 * ∑ i, π.sig s θ * θ i := by
      intro θ; rw [← Finset.mul_sum]; ring
    simp_rw [e]
    rw [integral_sub (hI.const_mul _) ((integrable_finsetSum _ fun i _ =>
      integrable_sig_coord hF π s i).const_mul _), integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ => integrable_sig_coord hF π s i]
    rw [← Finset.mul_sum]
    unfold sigProb at hpne ⊢
    field_simp
  | some j =>
    simp only [β]
    rw [postMean_coord hF π s]
    have e : ∀ θ : Fin m → ℝ, π.sig s θ * (2 * θ j - 1/2)
        = 2 * (π.sig s θ * θ j) - (1/2) * π.sig s θ := by intro θ; ring
    simp_rw [e]
    rw [integral_sub ((integrable_sig_coord hF π s j).const_mul _) (hI.const_mul _),
      integral_const_mul, integral_const_mul]
    unfold sigProb at hpne ⊢
    field_simp

lemma local_est {m : ℕ} {μ : Measure (Fin m → ℝ)} [IsFiniteMeasure μ] {S : Set (Fin m → ℝ)}
    (hS : ∀ᵐ θ ∂μ, θ ∈ S) {g h : (Fin m → ℝ) → ℝ} (hg : Measurable g) (hg0 : ∀ θ, 0 ≤ g θ)
    (hg1 : ∀ θ, g θ ≤ 1) (hh : Measurable h) {c ρ : ℝ} (hb : ∀ θ ∈ S, |h θ - c| ≤ ρ) :
    |∫ θ, g θ * h θ ∂μ - c * ∫ θ, g θ ∂μ| ≤ ρ * ∫ θ, g θ ∂μ := by
  have hgi : Integrable g μ := by
    refine Integrable.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun θ => ?_)
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hg0 θ], hg1 θ⟩
  have hgh : Integrable (fun θ => g θ * (h θ - c)) μ := by
    refine Integrable.of_bound (hg.mul (hh.sub measurable_const)).aestronglyMeasurable ρ
      (hS.mono fun θ hθ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 θ)]
    have := hb θ hθ
    have h0 : 0 ≤ |h θ - c| := abs_nonneg _
    nlinarith [hg0 θ, hg1 θ]
  have e : ∫ θ, g θ * h θ ∂μ - c * ∫ θ, g θ ∂μ = ∫ θ, g θ * (h θ - c) ∂μ := by
    have : (fun θ => g θ * h θ) = fun θ => g θ * (h θ - c) + c * g θ := by funext θ; ring
    rw [this, integral_add hgh (hgi.const_mul c), integral_const_mul]; ring
  rw [e, ← integral_const_mul]
  have := norm_integral_le_of_norm_le (hgi.const_mul ρ) (hS.mono fun θ hθ => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 θ)]
    have := hb θ hθ
    have h0 : 0 ≤ |h θ - c| := abs_nonneg _
    nlinarith [hg0 θ, hg1 θ] : ∀ᵐ θ ∂μ, ‖g θ * (h θ - c)‖ ≤ ρ * g θ)
  simpa [Real.norm_eq_abs] using this

def Box (m : ℕ) (r : ℝ) (o : Option (Fin m)) : Set (Fin m → ℝ) := Metric.ball (vtx m o) r

noncomputable def Fbg (m : ℕ) (η : ℝ) : Measure (Fin m → ℝ) :=
  ENNReal.ofReal η • volume.restrict (cube m)

noncomputable def Fo (m : ℕ) (r a : ℝ) (o : Option (Fin m)) : Measure (Fin m → ℝ) :=
  ENNReal.ofReal a • volume.restrict (Box m r o)

noncomputable def Fm (m : ℕ) (r η a : ℝ) : Measure (Fin m → ℝ) :=
  Fbg m η + ∑ o, Fo m r a o

lemma measurableSet_cube (m : ℕ) : MeasurableSet (cube m) := measurableSet_Icc

lemma vol_cube (m : ℕ) : volume (cube m) = 1 := by
  rw [cube, Real.volume_Icc_pi]; simp

lemma vol_box {m : ℕ} {r : ℝ} (hr : 0 < r) (o : Option (Fin m)) :
    volume (Box m r o) = ENNReal.ofReal ((2 * r) ^ m) := by
  rw [Box, Real.volume_pi_ball _ hr, Fintype.card_fin]

lemma Fbg_univ (m : ℕ) (η : ℝ) : Fbg m η univ = ENNReal.ofReal η := by
  rw [Fbg, Measure.smul_apply, Measure.restrict_apply_univ, vol_cube, smul_eq_mul, mul_one]

lemma Fo_univ {m : ℕ} {r : ℝ} (hr : 0 < r) (a : ℝ) (o : Option (Fin m)) :
    Fo m r a o univ = ENNReal.ofReal a * ENNReal.ofReal ((2 * r) ^ m) := by
  rw [Fo, Measure.smul_apply, Measure.restrict_apply_univ, vol_box hr, smul_eq_mul]

instance (m : ℕ) (η : ℝ) : IsFiniteMeasure (Fbg m η) :=
  ⟨by rw [Fbg_univ]; exact ENNReal.ofReal_lt_top⟩

instance (m : ℕ) (r a : ℝ) (o : Option (Fin m)) : IsFiniteMeasure (Fo m r a o) :=
  ⟨by
    rw [Fo, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top⟩

instance (m : ℕ) (r η a : ℝ) : IsFiniteMeasure (Fm m r η a) :=
  ⟨by
    rw [Fm, Measure.add_apply, Measure.finsetSum_apply]
    exact ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, ENNReal.sum_lt_top.2 fun o _ => measure_lt_top _ _⟩⟩

lemma ae_Fbg (m : ℕ) (η : ℝ) : ∀ᵐ θ ∂Fbg m η, θ ∈ cube m :=
  Measure.ae_smul_measure (ae_restrict_mem (measurableSet_cube m)) _

lemma ae_Fo (m : ℕ) (r a : ℝ) (o : Option (Fin m)) : ∀ᵐ θ ∂Fo m r a o, θ ∈ Box m r o :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_ball) _

lemma Fbg_compl (m : ℕ) (η : ℝ) : Fbg m η (cube m)ᶜ = 0 := ae_iff.1 (ae_Fbg m η)

lemma Fo_compl {m : ℕ} {r : ℝ} (hr : r ≤ 1/4) (a : ℝ) (o : Option (Fin m)) :
    Fo m r a o (cube m)ᶜ = 0 :=
  ae_iff.1 ((ae_Fo m r a o).mono fun θ h => ball_sub_cube hr o h)

lemma Fm_compl {m : ℕ} {r : ℝ} (hr : r ≤ 1/4) (η a : ℝ) : Fm m r η a (cube m)ᶜ = 0 := by
  rw [Fm, Measure.add_apply, Measure.finsetSum_apply, Fbg_compl,
    Finset.sum_eq_zero (fun o _ => Fo_compl hr a o), add_zero]

lemma integral_Fm {m : ℕ} {r η a : ℝ} {g : (Fin m → ℝ) → ℝ} (h1 : Integrable g (Fbg m η))
    (h2 : ∀ o, Integrable g (Fo m r a o)) :
    ∫ θ, g θ ∂Fm m r η a = ∫ θ, g θ ∂Fbg m η + ∑ o, ∫ θ, g θ ∂Fo m r a o := by
  rw [Fm, integral_add_measure h1 (integrable_finsetSum_measure.2 fun o _ => h2 o),
    integral_finsetSum_measure fun o _ => h2 o]

lemma integrable_sig_β {m K : ℕ} (hm : 1 ≤ m) {μ : Measure (Fin m → ℝ)} [IsFiniteMeasure μ]
    (hμ : μ (cube m)ᶜ = 0) (π : Scheme (Fin m → ℝ) K) (s : Fin K) (k : Option (Fin m)) :
    Integrable (fun θ => π.sig s θ * β m k θ) μ := by
  refine Integrable.of_bound (((π.measurable_sig s).mul
    (continuous_β k).measurable).aestronglyMeasurable) (4 * m) ((ae_cube hμ).mono fun θ hθ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (π.sig_nonneg s θ)]
  have := β_bound hm k hθ
  have h0 := abs_nonneg (β m k θ)
  nlinarith [sig_le_one π s θ, π.sig_nonneg s θ]

noncomputable def nB (m : ℕ) (η : ℝ) {K : ℕ} (π : Scheme (Fin m → ℝ) K) (s : Fin K) : ℝ :=
  ∫ θ, π.sig s θ ∂Fbg m η

noncomputable def nO (m : ℕ) (r a : ℝ) {K : ℕ} (π : Scheme (Fin m → ℝ) K) (s : Fin K)
    (o : Option (Fin m)) : ℝ :=
  ∫ θ, π.sig s θ ∂Fo m r a o

lemma nB_nonneg {m : ℕ} {η : ℝ} {K : ℕ} (π : Scheme (Fin m → ℝ) K) (s : Fin K) :
    0 ≤ nB m η π s := integral_nonneg fun θ => π.sig_nonneg s θ

lemma nO_nonneg {m : ℕ} {r a : ℝ} {K : ℕ} (π : Scheme (Fin m → ℝ) K) (s : Fin K)
    (o : Option (Fin m)) : 0 ≤ nO m r a π s o := integral_nonneg fun θ => π.sig_nonneg s θ

lemma sigProb_split {m : ℕ} {r η a : ℝ} {K : ℕ} (π : Scheme (Fin m → ℝ) K) (s : Fin K) :
    sigProb (Fm m r η a) π s = nB m η π s + ∑ o, nO m r a π s o := by
  unfold sigProb nB nO
  exact integral_Fm (integrable_sig _ π s) fun o => integrable_sig _ π s

lemma key {m : ℕ} (hm : 1 ≤ m) {r η a : ℝ} (hr0 : 0 < r) (hr : r ≤ 1/4) {K : ℕ}
    (π : Scheme (Fin m → ℝ) K) (s : Fin K) (hp : 0 < sigProb (Fm m r η a) π s)
    (k : Option (Fin m)) :
    |sigProb (Fm m r η a) π s * β m k (postMean (Fm m r η a) π s) - nO m r a π s k|
      ≤ 4 * m * nB m η π s + 2 * m * r * sigProb (Fm m r η a) π s := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [postMean_β (Fm_compl hr η a) π s hp k,
    integral_Fm (integrable_sig_β hm (Fbg_compl m η) π s k)
      (fun o => integrable_sig_β hm (Fo_compl hr a o) π s k)]
  have hA := local_est (ae_Fbg m η) (π.measurable_sig s) (π.sig_nonneg s) (sig_le_one π s)
    (continuous_β k).measurable (c := 0) (ρ := 4 * m) (fun θ hθ => by
      rw [sub_zero]; exact β_bound hm k hθ)
  have hB : ∀ o, |∫ θ, π.sig s θ * β m k θ ∂Fo m r a o - (if k = o then 1 else 0) * nO m r a π s o|
      ≤ 2 * m * r * nO m r a π s o := by
    intro o
    refine local_est (ae_Fo m r a o) (π.measurable_sig s) (π.sig_nonneg s) (sig_le_one π s)
      (continuous_β k).measurable (fun θ hθ => ?_)
    rw [← β_vtx k o]
    have h1 := β_lip hm k θ (vtx m o)
    have h2 : ‖θ - vtx m o‖ < r := by rw [← dist_eq_norm]; exact hθ
    have h3 : (0:ℝ) ≤ 2 * m := by positivity
    nlinarith
  have hsum : ∑ o, (if k = o then (1:ℝ) else 0) * nO m r a π s o = nO m r a π s k := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hS : |∑ o, (∫ θ, π.sig s θ * β m k θ ∂Fo m r a o -
      (if k = o then 1 else 0) * nO m r a π s o)| ≤ ∑ o, 2 * m * r * nO m r a π s o :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => hB o)
  rw [Finset.sum_sub_distrib, hsum, ← Finset.mul_sum] at hS
  rw [zero_mul, sub_zero] at hA
  have hsp := sigProb_split (r := r) (η := η) (a := a) π s
  have hnB := nB_nonneg (η := η) π s
  have hρ : 0 ≤ 2 * (m:ℝ) * r := by positivity
  have hnB' : nB m η π s = ∫ θ, π.sig s θ ∂Fbg m η := rfl
  rw [← hnB'] at hA
  have e : ∫ θ, π.sig s θ * β m k θ ∂Fbg m η + ∑ o, ∫ θ, π.sig s θ * β m k θ ∂Fo m r a o
      - nO m r a π s k = ∫ θ, π.sig s θ * β m k θ ∂Fbg m η +
        (∑ o, ∫ θ, π.sig s θ * β m k θ ∂Fo m r a o - nO m r a π s k) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  nlinarith

def ι {m K : ℕ} (hK : m + 1 ≤ K) : Option (Fin m) → Fin K
  | none => ⟨m, by omega⟩
  | some j => ⟨j, by omega⟩

lemma ι_inj {m K : ℕ} (hK : m + 1 ≤ K) : Function.Injective (ι hK) := by
  intro o o' h
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some j => simp [ι, Fin.ext_iff] at h; omega
  | some j =>
    cases o' with
    | none => simp [ι, Fin.ext_iff] at h; omega
    | some j' => simp [ι, Fin.ext_iff] at h; rw [Fin.ext h]

def Reg (m : ℕ) (r : ℝ) : Option (Fin m) → Set (Fin m → ℝ)
  | none => (⋃ j, Box m r (some j))ᶜ
  | some j => Box m r (some j)

lemma measurableSet_Reg (m : ℕ) (r : ℝ) (o : Option (Fin m)) : MeasurableSet (Reg m r o) := by
  cases o with
  | none => exact (MeasurableSet.iUnion fun j => measurableSet_ball).compl
  | some j => exact measurableSet_ball

lemma Reg_iff {m : ℕ} {r : ℝ} (hr : r ≤ 1/4) {θ : Fin m → ℝ} {o : Option (Fin m)}
    (hθ : θ ∈ Box m r o) (i : Option (Fin m)) : θ ∈ Reg m r i ↔ i = o := by
  have disj : ∀ o1 o2 : Option (Fin m), o1 ≠ o2 → θ ∈ Box m r o1 → θ ∉ Box m r o2 :=
    fun o1 o2 h h1 h2 => Set.disjoint_left.1 (ball_disj hr h) h1 h2
  cases i with
  | none =>
    simp only [Reg, mem_compl_iff, mem_iUnion, not_exists]
    cases o with
    | none => exact ⟨fun _ => rfl, fun _ j hj => disj none (some j) (by simp) hθ hj⟩
    | some j => exact ⟨fun h => absurd hθ (h j), fun h => absurd h (by simp)⟩
  | some j =>
    simp only [Reg]
    by_cases h : some j = o
    · subst h; simp [hθ]
    · exact ⟨fun h' => absurd h' (disj o (some j) (Ne.symm h) hθ), fun h' => absurd h' h⟩

lemma Reg_unique {m : ℕ} {r : ℝ} (hr : r ≤ 1/4) (θ : Fin m → ℝ) :
    ∃ o, θ ∈ Reg m r o ∧ ∀ o', θ ∈ Reg m r o' → o' = o := by
  by_cases h : ∃ j, θ ∈ Box m r (some j)
  · obtain ⟨j, hj⟩ := h
    exact ⟨some j, hj, fun o' ho' => (Reg_iff hr hj o').1 ho'⟩
  · push Not at h
    refine ⟨none, by simpa [Reg] using h, fun o' ho' => ?_⟩
    cases o' with
    | none => rfl
    | some j => exact absurd ho' (h j)

open Classical in
noncomputable def wt (m : ℕ) (r φ : ℝ) (o : Option (Fin m)) (θ : Fin m → ℝ) : ℝ :=
  φ + if θ ∈ Reg m r o then 1 - ((m:ℝ) + 1) * φ else 0

lemma sum_wt {m : ℕ} {r : ℝ} (hr : r ≤ 1/4) (φ : ℝ) (θ : Fin m → ℝ) : ∑ o, wt m r φ o θ = 1 := by
  obtain ⟨o0, h0, hu⟩ := Reg_unique hr θ
  simp only [wt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_option,
    Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_eq_single o0 (fun o _ ho => if_neg fun h => ho (hu o h))
    (fun h => absurd (Finset.mem_univ _) h), if_pos h0]
  push_cast; ring

noncomputable def πs {m K : ℕ} (hK : m + 1 ≤ K) {r φ : ℝ} (hr : r ≤ 1/4) (hφ0 : 0 ≤ φ)
    (hφ1 : ((m:ℝ) + 1) * φ ≤ 1) : Scheme (Fin m → ℝ) K where
  sig s θ := ∑ o, if ι hK o = s then wt m r φ o θ else 0
  measurable_sig s := by
    refine Finset.measurable_sum _ fun o _ => ?_
    split_ifs
    · exact measurable_const.add (Measurable.ite (measurableSet_Reg m r o) measurable_const
        measurable_const)
    · exact measurable_const
  sig_nonneg s θ := Finset.sum_nonneg fun o _ => by
    split_ifs
    · simp only [wt]; split_ifs <;> linarith
    · exact le_refl _
  sum_sig θ := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact sum_wt hr φ θ

lemma πs_sig {m K : ℕ} (hK : m + 1 ≤ K) {r φ : ℝ} (hr : r ≤ 1/4) (hφ0 : 0 ≤ φ)
    (hφ1 : ((m:ℝ) + 1) * φ ≤ 1) (i : Option (Fin m)) (θ : Fin m → ℝ) :
    (πs hK hr hφ0 hφ1).sig (ι hK i) θ = wt m r φ i θ := by
  show (∑ o, if ι hK o = ι hK i then wt m r φ o θ else 0) = _
  simp_rw [(ι_inj hK).eq_iff]
  simp

lemma πs_sig_out {m K : ℕ} (hK : m + 1 ≤ K) {r φ : ℝ} (hr : r ≤ 1/4) (hφ0 : 0 ≤ φ)
    (hφ1 : ((m:ℝ) + 1) * φ ≤ 1) (s : Fin K) (hs : s ∉ range (ι hK)) (θ : Fin m → ℝ) :
    (πs hK hr hφ0 hφ1).sig s θ = 0 := by
  show (∑ o, if ι hK o = s then wt m r φ o θ else 0) = 0
  exact Finset.sum_eq_zero fun o _ => if_neg fun h => hs ⟨o, h⟩

lemma Fo_real_univ {m : ℕ} {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (o : Option (Fin m)) :
    (Fo m r a o).real univ = a * (2 * r) ^ m := by
  rw [measureReal_def, Fo_univ hr, ← ENNReal.ofReal_mul ha, ENNReal.toReal_ofReal (by positivity)]

lemma Fbg_real_univ (m : ℕ) {η : ℝ} (hη : 0 ≤ η) : (Fbg m η).real univ = η := by
  rw [measureReal_def, Fbg_univ, ENNReal.toReal_ofReal hη]

lemma nO_πs {m K : ℕ} (hK : m + 1 ≤ K) {r φ a : ℝ} (hr0 : 0 < r) (hr : r ≤ 1/4) (ha : 0 ≤ a)
    (hφ0 : 0 ≤ φ) (hφ1 : ((m:ℝ) + 1) * φ ≤ 1) (i o : Option (Fin m)) :
    nO m r a (πs hK hr hφ0 hφ1) (ι hK i) o
      = a * (2 * r) ^ m * (φ + if i = o then 1 - ((m:ℝ) + 1) * φ else 0) := by
  unfold nO
  have : ∀ᵐ θ ∂Fo m r a o, (πs hK hr hφ0 hφ1).sig (ι hK i) θ
      = φ + if i = o then 1 - ((m:ℝ) + 1) * φ else 0 :=
    (ae_Fo m r a o).mono fun θ hθ => by
      rw [πs_sig, wt]
      by_cases h : i = o
      · rw [if_pos ((Reg_iff hr hθ i).2 h), if_pos h]
      · rw [if_neg (fun h' => h ((Reg_iff hr hθ i).1 h')), if_neg h]
  rw [integral_congr_ae this, integral_const, smul_eq_mul, Fo_real_univ hr0 ha]

lemma nB_le {m : ℕ} {η : ℝ} (hη : 0 ≤ η) {K : ℕ} (π : Scheme (Fin m → ℝ) K) (s : Fin K) :
    nB m η π s ≤ η := by
  unfold nB
  calc ∫ θ, π.sig s θ ∂Fbg m η ≤ ∫ _θ, (1:ℝ) ∂Fbg m η :=
        integral_mono (integrable_sig _ π s) (integrable_const _) fun θ => sig_le_one π s θ
    _ = η := by rw [integral_const, smul_eq_mul, mul_one, Fbg_real_univ m hη]

lemma nO_le {m : ℕ} {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) {K : ℕ} (π : Scheme (Fin m → ℝ) K)
    (s : Fin K) (o : Option (Fin m)) : nO m r a π s o ≤ a * (2 * r) ^ m := by
  unfold nO
  calc ∫ θ, π.sig s θ ∂Fo m r a o ≤ ∫ _θ, (1:ℝ) ∂Fo m r a o :=
        integral_mono (integrable_sig _ π s) (integrable_const _) fun θ => sig_le_one π s θ
    _ = a * (2 * r) ^ m := by rw [integral_const, smul_eq_mul, mul_one, Fo_real_univ hr ha]

lemma sum_nB {m : ℕ} {η : ℝ} (hη : 0 ≤ η) {K : ℕ} (π : Scheme (Fin m → ℝ) K) :
    ∑ s, nB m η π s = η := by
  unfold nB
  rw [← integral_finsetSum _ fun s _ => integrable_sig _ π s]
  simp_rw [π.sum_sig]
  rw [integral_const, smul_eq_mul, mul_one, Fbg_real_univ m hη]

lemma sum_sigProb {m K : ℕ} (F : Measure (Fin m → ℝ)) [IsProbabilityMeasure F]
    (π : Scheme (Fin m → ℝ) K) : ∑ s, sigProb F π s = 1 := by
  unfold sigProb
  rw [← integral_finsetSum _ fun s _ => integrable_sig _ π s]
  simp_rw [π.sum_sig]
  simp

lemma sigProb_le_one {m K : ℕ} (F : Measure (Fin m → ℝ)) [IsProbabilityMeasure F]
    (π : Scheme (Fin m → ℝ) K) (s : Fin K) : sigProb F π s ≤ 1 := by
  rw [← sum_sigProb F π]
  exact Finset.single_le_sum (fun t _ => sigProb_nonneg F π t) (Finset.mem_univ s)

lemma nO_zero {m : ℕ} {r a : ℝ} (hr : r ≤ 1/4) {K : ℕ} (π : Scheme (Fin m → ℝ) K) (s : Fin K)
    (o : Option (Fin m)) (P : Set (Fin m → ℝ))
    (hP : ∀ θ ∈ cube m, π.sig s θ ≠ 0 → θ ∈ P) (hmiss : ∀ θ ∈ P, θ ∉ Box m r o) :
    nO m r a π s o = 0 := by
  unfold nO
  refine integral_eq_zero_of_ae ((ae_Fo m r a o).mono fun θ hθ => ?_)
  by_contra h
  exact hmiss θ (hP θ (ball_sub_cube hr o hθ) h) hθ

lemma convex_bound {m K : ℕ} (hm : 1 ≤ m) {r η a : ℝ} (hr0 : 0 < r) (hr : r ≤ 1/4)
    (hsep : 4 * m * (m + 1) * r ≤ 1) (hη : 0 ≤ η) (ha : 0 ≤ a)
    [IsProbabilityMeasure (Fm m r η a)]
    (μ : Option (Fin m) → (Fin m → ℝ)) (Tlo Thi : ℝ)
    (hlo : ∀ i k, Tlo ≤ β m k (μ i)) (hhi : ∀ i k, i ≠ k → β m k (μ i) ≤ Thi)
    (hτ : 0 < Tlo - 2 * m * r) (hT : 0 ≤ Thi + 2 * m * r)
    (π : Scheme (Fin m → ℝ) K) (hπ : IsConvexPartitional (cube m) π) :
    expUtil (Fm m r η a) (indicator (range μ) (fun _ => (1:ℝ))) π ≤
      a * (2 * r) ^ m + η + m * (Thi + 2 * m * r + 4 * m * η)
        + 4 * m / (Tlo - 2 * m * r) * η := by
  classical
  obtain ⟨P, hconv, -, -, hdisj, hsig0, -⟩ := hπ
  set F := Fm m r η a with hFdef
  set τ := Tlo - 2 * m * r with hτdef
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  let central : Fin K → Prop := fun s => ∀ o, ∃ θ ∈ P s, θ ∈ Box m r o
  have hball : ∀ s, central s → Metric.ball (ctr m) r ⊆ interior (P s) := by
    intro s hs
    choose y hyP hyB using hs
    exact interior_maximal ((sep hm hr0 hsep y hyB).trans
      (convexHull_min (range_subset_iff.2 hyP) (hconv s))) Metric.isOpen_ball
  have huniq : ∀ s s', central s → central s' → s = s' := by
    intro s s' hs hs'
    by_contra hne
    have hc : ctr m ∈ Metric.ball (ctr m) r := Metric.mem_ball_self hr0
    exact Set.disjoint_left.1 (hdisj s s' hne) (hball s hs hc) (hball s' hs' hc)
  have hnc : ∀ s, ¬ central s → ∃ o, nO m r a π s o = 0 := by
    intro s hs
    simp only [central, not_forall, not_exists, not_and] at hs
    obtain ⟨o, ho⟩ := hs
    exact ⟨o, nO_zero hr π s o (P s) (fun θ hθ h => hsig0 s θ hθ h) ho⟩
  have hPc0 : 0 ≤ a * (2 * r) ^ m + η + m * (Thi + 2 * m * r + 4 * m * η) := by
    have : 0 ≤ (m:ℝ) * (Thi + 2 * m * r + 4 * m * η) := by
      apply mul_nonneg (by positivity); nlinarith
    have : 0 ≤ a * (2 * r) ^ m := by positivity
    linarith
  have hgood : ∀ s i, 0 < sigProb F π s → postMean F π s = μ i →
      sigProb F π s ≤ a * (2 * r) ^ m + η + m * (Thi + 2 * m * r + 4 * m * η) := by
    intro s i hp hpm
    have hk := fun k => key hm hr0 hr (η := η) (a := a) π s hp k
    rw [hpm] at hk
    have hsp := sigProb_split (r := r) (η := η) (a := a) π s
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsp
    have hp1 := sigProb_le_one F π s
    have hnB := nB_le hη π s
    have hO : ∀ o ∈ Finset.univ.erase i, nO m r a π s o ≤ Thi + 2 * m * r + 4 * m * η := by
      intro o ho
      have hoi : i ≠ o := fun h => (Finset.mem_erase.1 ho).1 h.symm
      have h1 := hk o
      have h2 := hhi i o hoi
      rw [abs_le] at h1
      have h3 : sigProb F π s * β m o (μ i) ≤ sigProb F π s * Thi :=
        mul_le_mul_of_nonneg_left h2 hp.le
      have h4 : sigProb F π s * (Thi + 2 * m * r) ≤ Thi + 2 * m * r := by nlinarith
      have h5 : 4 * (m:ℝ) * nB m η π s ≤ 4 * m * η := by nlinarith
      nlinarith [h1.2]
    have hsum := Finset.sum_le_card_nsmul _ _ _ hO
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_option,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    simp only [add_tsub_cancel_right] at hsum
    have hOi := nO_le hr0 ha π s i (r := r)
    linarith
  have hterm : ∀ s, sigProb F π s * indicator (range μ) (fun _ => (1:ℝ)) (postMean F π s) ≤
      (if central s ∧ (0 < sigProb F π s ∧ postMean F π s ∈ range μ) then sigProb F π s else 0)
        + 4 * m / τ * nB m η π s := by
    intro s
    have hR : 0 ≤ 4 * m / τ * nB m η π s := mul_nonneg (by positivity) (nB_nonneg π s)
    have hp0 := sigProb_nonneg F π s
    by_cases hmem : postMean F π s ∈ range μ
    · rw [indicator_of_mem hmem, mul_one]
      by_cases hp : 0 < sigProb F π s
      · by_cases hc : central s
        · rw [if_pos ⟨hc, hp, hmem⟩]; linarith
        · rw [if_neg (fun h => hc h.1), zero_add]
          obtain ⟨i, hi⟩ := hmem
          obtain ⟨o, ho⟩ := hnc s hc
          have h1 := key hm hr0 hr (η := η) (a := a) π s hp o
          rw [← hi, ho, sub_zero, abs_le] at h1
          have h2 : sigProb F π s * Tlo ≤ sigProb F π s * β m o (μ i) :=
            mul_le_mul_of_nonneg_left (hlo i o) hp.le
          have h3 : sigProb F π s * τ ≤ 4 * m * nB m η π s := by rw [hτdef]; nlinarith
          rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
          linarith
      · have : sigProb F π s = 0 := le_antisymm (not_lt.1 hp) hp0
        rw [this]
        split_ifs <;> linarith
    · rw [indicator_of_notMem hmem, mul_zero, if_neg (fun h => hmem h.2.2), zero_add]
      exact hR
  unfold expUtil
  refine (Finset.sum_le_sum fun s _ => hterm s).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_nB hη]
  gcongr
  by_cases hex : ∃ s0, central s0 ∧ (0 < sigProb F π s0 ∧ postMean F π s0 ∈ range μ)
  · obtain ⟨s0, hs0⟩ := hex
    rw [Finset.sum_eq_single s0 (fun s _ hs => if_neg (fun hc => hs (huniq s s0 hc.1 hs0.1)))
      (fun h => absurd (Finset.mem_univ _) h), if_pos hs0]
    obtain ⟨i, hi⟩ := hs0.2.2
    exact hgood s0 i hs0.2.1 hi.symm
  · rw [Finset.sum_eq_zero (fun s _ => if_neg (fun h => hex ⟨s, h⟩))]
    exact hPc0

lemma Fm_prob {m : ℕ} {r η a : ℝ} (hr0 : 0 < r) (hη : 0 ≤ η) (ha : 0 ≤ a)
    (hsum : η + ((m:ℝ) + 1) * (a * (2 * r) ^ m) = 1) : IsProbabilityMeasure (Fm m r η a) := by
  constructor
  rw [Fm, Measure.add_apply, Measure.finsetSum_apply, Fbg_univ]
  simp_rw [Fo_univ hr0]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_mul ha]
  have hc : ((m + 1 : ℕ) : ENNReal) = ENNReal.ofReal ((m:ℝ) + 1) := by
    rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  rw [hc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hη (by positivity), hsum,
    ENNReal.ofReal_one]

lemma Fm_ac {m : ℕ} (r η a : ℝ) : Fm m r η a ≪ volume := by
  have h1 : Fbg m η ≪ volume :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _
  have h2 : ∀ o, Fo m r a o ≪ volume := fun o =>
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _
  intro t ht
  rw [Fm, Measure.add_apply, Measure.finsetSum_apply, h1 ht,
    Finset.sum_eq_zero fun o _ => h2 o ht, add_zero]

lemma Fm_full {m : ℕ} {r η a : ℝ} (hη : 0 < η) : IsFullSupport (cube m) (Fm m r η a) := by
  intro U hU ⟨x, hxU, hxC⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hxU
  set t := min ε 1 with ht
  have ht0 : 0 < t := lt_min hε one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have htε : t ≤ ε := min_le_left _ _
  set x' : Fin m → ℝ := fun j => (1 - t) * x j + t / 2 with hx'
  rw [mem_cube_iff'] at hxC
  have hsub : Metric.ball x' (t / 2) ⊆ U ∩ cube m := by
    intro z hz
    have hz' : ∀ j, |z j - x' j| < t / 2 := fun j => by
      have := (dist_le_pi_dist z x' j).trans_lt (Metric.mem_ball.1 hz)
      rwa [Real.dist_eq] at this
    constructor
    · apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro j
      have h1 := hz' j
      rw [Real.dist_eq]
      simp only [hx'] at h1
      rw [abs_lt] at h1 ⊢
      have := hxC j
      constructor <;> nlinarith
    · rw [mem_cube_iff']
      intro j
      have h1 := hz' j
      simp only [hx'] at h1
      rw [abs_lt] at h1
      have := hxC j
      constructor <;> nlinarith
  have hpos : 0 < volume (U ∩ cube m) :=
    (Metric.measure_ball_pos volume x' (by linarith)).trans_le (measure_mono hsub)
  calc (0 : ENNReal) < Fbg m η U := by
        rw [Fbg, Measure.smul_apply, Measure.restrict_apply hU.measurableSet, smul_eq_mul]
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hη).ne' hpos.ne'
    _ ≤ Fm m r η a U := by rw [Fm, Measure.add_apply]; exact le_self_add

lemma utility_ind {m : ℕ} (μ : Option (Fin m) → (Fin m → ℝ)) :
    IsUtility (cube m) (indicator (range μ) (fun _ => (1:ℝ))) where
  usc := (IsClosed.upperSemicontinuous_indicator (Set.finite_range μ).isClosed zero_le_one).upperSemicontinuousOn _
  mem_Icc x _ := by
    by_cases h : x ∈ range μ
    · rw [indicator_of_mem h]; norm_num
    · rw [indicator_of_notMem h]; norm_num

lemma expUtil_le_one {m K : ℕ} (F : Measure (Fin m → ℝ)) [IsProbabilityMeasure F]
    (μ : Option (Fin m) → (Fin m → ℝ)) (π : Scheme (Fin m → ℝ) K) :
    expUtil F (indicator (range μ) (fun _ => (1:ℝ))) π ≤ 1 := by
  unfold expUtil
  refine le_trans (Finset.sum_le_sum fun s _ => ?_) (le_of_eq (sum_sigProb F π))
  have h0 := sigProb_nonneg F π s
  have : indicator (range μ) (fun _ => (1:ℝ)) (postMean F π s) ≤ 1 := by
    by_cases h : postMean F π s ∈ range μ
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]; norm_num
  nlinarith

lemma lo_bound {p t f η φ q ρ C : ℝ} (hf : 0 < f) (hp1 : f ≤ p) (hp2 : p ≤ f + η) (hηf : η ≤ f)
    (hq : C * η ≤ q * f) (hqφ : q ≤ φ / 4) (hq0 : 0 ≤ q) (h : f * φ - C * η - ρ * p ≤ p * t) :
    φ / 2 - ρ - q ≤ t := by
  by_contra hc
  push Not at hc
  have hp : 0 < p := hf.trans_le hp1
  have h1 : p * t < p * (φ / 2 - ρ - q) := mul_lt_mul_of_pos_left hc hp
  have h2 : p * (φ / 2 - q) ≤ (2 * f) * (φ / 2 - q) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith

lemma hi_bound {p t f η φ q ρ C : ℝ} (hf : 0 < f) (hp1 : f ≤ p) (hq : C * η ≤ q * f)
    (hφq : 0 ≤ φ + q) (h : p * t ≤ f * φ + C * η + ρ * p) : t ≤ φ + ρ + q := by
  by_contra hc
  push Not at hc
  have hp : 0 < p := hf.trans_le hp1
  have h1 : p * (φ + ρ + q) < p * t := mul_lt_mul_of_pos_left hc hp
  have h2 : f * (φ + q) ≤ p * (φ + q) := mul_le_mul_of_nonneg_right hp1 hφq
  nlinarith

lemma πs_T {m K : ℕ} (hm : 1 ≤ m) (hK : m + 1 ≤ K) {r η a φ q : ℝ} (hr0 : 0 < r) (hr : r ≤ 1/4)
    (hη : 0 ≤ η) (ha : 0 ≤ a) (hφ0 : 0 ≤ φ) (hφ1 : ((m:ℝ) + 1) * φ ≤ 1)
    (hf : 0 < a * (2 * r) ^ m) (hηf : η ≤ a * (2 * r) ^ m)
    (hq : 4 * m * η ≤ q * (a * (2 * r) ^ m)) (hqφ : q ≤ φ / 4) (hq0 : 0 ≤ q)
    (i k : Option (Fin m)) :
    φ / 2 - 2 * m * r - q ≤ β m k (postMean (Fm m r η a) (πs hK hr hφ0 hφ1) (ι hK i)) ∧
      (i ≠ k → β m k (postMean (Fm m r η a) (πs hK hr hφ0 hφ1) (ι hK i)) ≤ φ + 2 * m * r + q) := by
  set f := a * (2 * r) ^ m with hfdef
  set p := sigProb (Fm m r η a) (πs hK hr hφ0 hφ1) (ι hK i) with hpdef
  have hsp := sigProb_split (r := r) (η := η) (a := a) (πs hK hr hφ0 hφ1) (ι hK i)
  have hO : ∑ o, nO m r a (πs hK hr hφ0 hφ1) (ι hK i) o = f := by
    simp_rw [nO_πs hK hr0 hr ha hφ0 hφ1 i]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _),
      Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hO] at hsp
  have hnB0 := nB_nonneg (η := η) (πs hK hr hφ0 hφ1) (ι hK i)
  have hnB1 := nB_le hη (πs hK hr hφ0 hφ1) (ι hK i)
  have hp1 : f ≤ p := by rw [← hpdef] at hsp; linarith
  have hp2 : p ≤ f + η := by rw [← hpdef] at hsp; linarith
  have hp : 0 < p := hf.trans_le hp1
  have hk := key hm hr0 hr (η := η) (a := a) (πs hK hr hφ0 hφ1) (ι hK i) hp k
  rw [← hpdef, nO_πs hK hr0 hr ha hφ0 hφ1 i k, abs_le] at hk
  have hm0 : (0:ℝ) ≤ m := by positivity
  have h4 : 4 * (m:ℝ) * nB m η (πs hK hr hφ0 hφ1) (ι hK i) ≤ 4 * m * η := by nlinarith
  constructor
  · apply lo_bound hf hp1 hp2 hηf hq hqφ hq0 (C := 4 * m) (ρ := 2 * m * r)
    have : 0 ≤ f * (if i = k then 1 - ((m:ℝ) + 1) * φ else 0) := by
      apply mul_nonneg hf.le; split_ifs <;> linarith
    nlinarith [hk.1]
  · intro hik
    rw [if_neg hik, add_zero] at hk
    apply hi_bound hf hp1 hq (by linarith) (C := 4 * m) (ρ := 2 * m * r)
    nlinarith [hk.2]

lemma expUtil_πs {m K : ℕ} (hK : m + 1 ≤ K) {r η a φ : ℝ} (hr : r ≤ 1/4) (hφ0 : 0 ≤ φ)
    (hφ1 : ((m:ℝ) + 1) * φ ≤ 1) [IsProbabilityMeasure (Fm m r η a)] :
    expUtil (Fm m r η a)
      (indicator (range fun i => postMean (Fm m r η a) (πs hK hr hφ0 hφ1) (ι hK i))
        (fun _ => (1:ℝ))) (πs hK hr hφ0 hφ1) = 1 := by
  unfold expUtil
  refine (Finset.sum_congr rfl fun s _ => ?_).trans (sum_sigProb (Fm m r η a) (πs hK hr hφ0 hφ1))
  by_cases hs : s ∈ range (ι hK)
  · obtain ⟨i, rfl⟩ := hs
    have hmem : postMean (Fm m r η a) (πs hK hr hφ0 hφ1) (ι hK i) ∈
        range (fun i => postMean (Fm m r η a) (πs hK hr hφ0 hφ1) (ι hK i)) := ⟨i, rfl⟩
    rw [indicator_of_mem hmem, mul_one]
  · have : sigProb (Fm m r η a) (πs hK hr hφ0 hφ1) s = 0 := by
      unfold sigProb
      simp_rw [πs_sig_out hK hr hφ0 hφ1 s hs]
      simp
    rw [this, zero_mul]

theorem main (m : ℕ) (hm : 1 ≤ m) (K : ℕ) (hK : m + 1 ≤ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : Measure (Fin m → ℝ)) (u : (Fin m → ℝ) → ℝ),
      IsContinuousPrior (cube m) F ∧ IsUtility (cube m) u ∧ 0 < OPT F u K ∧
        OPTconvex (cube m) F u K ≤ (1 / ((m : ℝ) + 1) + ε) * OPT F u K := by
  have hx : (1:ℝ) ≤ m := by exact_mod_cast hm
  set x : ℝ := (m:ℝ) with hxdef
  have hx0 : 0 < x := by linarith
  set e := min ε 1 with hedef
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = e / (8 * x) := ⟨_, rfl⟩
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = e / (256 * x ^ 2) := ⟨_, rfl⟩
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = e ^ 2 / (1024 * x ^ 2 * (x + 1)) := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = 8 * x * (x + 1) * η := ⟨_, rfl⟩
  obtain ⟨f, hfd⟩ : ∃ f : ℝ, f = (1 - η) / (x + 1) := ⟨_, rfl⟩
  obtain ⟨a, had⟩ : ∃ a : ℝ, a = f / (2 * r) ^ m := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hrd]; positivity
  have hr14 : r ≤ 1 / 4 := by
    rw [hrd, div_le_iff₀ (by positivity)]; nlinarith
  have hsep : 4 * x * (x + 1) * r ≤ 1 := by
    rw [hrd, show 4 * x * (x + 1) * (e / (256 * x ^ 2)) = (x + 1) * e / (64 * x) by
      field_simp; ring, div_le_one (by positivity)]
    nlinarith
  have hφ0 : 0 ≤ φ := by rw [hφ]; positivity
  have hφ1 : (x + 1) * φ ≤ 1 := by
    rw [hφ, show (x + 1) * (e / (8 * x)) = (x + 1) * e / (8 * x) by ring,
      div_le_one (by positivity)]
    nlinarith
  have hη0 : 0 < η := by rw [hηd]; positivity
  have hηh : η ≤ 1 / (2 * (x + 1)) := by
    rw [hηd, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul he1 he1 he0.le zero_le_one]
  have hη2 : η ≤ 1 / 2 := by
    refine hηh.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hfpos : 0 < f := by rw [hfd]; apply div_pos <;> linarith
  have hxf : (x + 1) * f = 1 - η := by rw [hfd]; field_simp
  have hηf : η ≤ f := by
    have : η * (2 * (x + 1)) ≤ 1 := by
      have := hηh; rwa [le_div_iff₀ (by positivity)] at this
    nlinarith
  have ha : 0 ≤ a := by rw [had]; positivity
  have haV : a * (2 * r) ^ m = f := by
    rw [had]; field_simp
  have hsum : η + ((m:ℝ) + 1) * (a * (2 * r) ^ m) = 1 := by
    rw [haV, ← hxdef, hxf]; ring
  have hq : 4 * x * η ≤ q * (a * (2 * r) ^ m) := by
    rw [haV, hqd]
    have : 8 * x * (x + 1) * η * f = 8 * x * η * ((x + 1) * f) := by ring
    rw [this, hxf]
    nlinarith [mul_nonneg (mul_pos hx0 hη0).le (show (0:ℝ) ≤ 1 - 2 * η by linarith)]
  have hq' : q = e ^ 2 / (128 * x) := by
    rw [hqd, hηd]; field_simp; ring
  have hqφ : q ≤ φ / 4 := by
    rw [hq', hφ, show e / (8 * x) / 4 = (4 * e) / (128 * x) by field_simp; ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have hq0 : 0 ≤ q := by rw [hq']; positivity
  set Tlo := φ / 2 - 2 * x * r - q with hTlo
  set Thi := φ + 2 * x * r + q with hThi
  have hτ' : Tlo - 2 * x * r = e * (6 - e) / (128 * x) := by
    rw [hTlo, hq', hφ, hrd]; field_simp; ring
  have hτ : 0 < Tlo - 2 * x * r := by
    rw [hτ']; apply div_pos (mul_pos he0 (by linarith)) (by positivity)
  have hT : 0 ≤ Thi + 2 * x * r := by rw [hThi]; positivity
  have hfinal : a * (2 * r) ^ m + η + x * (Thi + 2 * x * r + 4 * x * η)
      + 4 * x / (Tlo - 2 * x * r) * η ≤ 1 / (x + 1) + ε := by
    rw [haV, hτ']
    have e1 : x * (Thi + 2 * x * r + 4 * x * η) = e / 8 + e / 64 + e ^ 2 / 128
        + e ^ 2 / (256 * (x + 1)) := by
      rw [hThi, hq', hφ, hrd, hηd]; field_simp; ring
    have e2 : 4 * x / (e * (6 - e) / (128 * x)) * η = e / (2 * (6 - e) * (x + 1)) := by
      rw [hηd]; field_simp; ring
    have e3 : f = 1 / (x + 1) - η / (x + 1) := by rw [hfd]; ring
    rw [e1, e2, e3]
    have b0 : 0 ≤ η / (x + 1) := by positivity
    have hee : e ^ 2 ≤ e := by rw [sq]; exact mul_le_of_le_one_right he0.le he1
    have b1 : η ≤ e / 2048 := by
      rw [hηd, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 2 ≤ x ^ 2 * (x + 1) := by
        have := mul_le_mul (one_le_pow₀ hx : (1:ℝ) ≤ x ^ 2) (by linarith : (2:ℝ) ≤ x + 1)
          (by norm_num) (by positivity)
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 he0.le
      have h3 : e * (1024 * x ^ 2 * (x + 1)) = 1024 * (e * (x ^ 2 * (x + 1))) := by ring
      rw [h3]; linarith
    have b2 : e ^ 2 / 128 ≤ e / 128 := by
      apply div_le_div_of_nonneg_right hee (by norm_num)
    have b3 : e ^ 2 / (256 * (x + 1)) ≤ e / 512 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 2 ≤ x + 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 he0.le
      have h3 : e * (256 * (x + 1)) = 256 * (e * (x + 1)) := by ring
      rw [h3]; linarith
    have b4 : e / (2 * (6 - e) * (x + 1)) ≤ e / 20 := by
      have h1 : 20 ≤ 2 * (6 - e) * (x + 1) := by
        have := mul_le_mul (by linarith : (10:ℝ) ≤ 2 * (6 - e)) (by linarith : (2:ℝ) ≤ x + 1)
          (by norm_num) (by linarith)
        linarith
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      have h2 := mul_le_mul_of_nonneg_left h1 he0.le
      linarith
    linarith
  haveI hprob := Fm_prob (m := m) hr0 hη0.le ha hsum
  have hφ1' : ((m:ℝ) + 1) * φ ≤ 1 := hφ1
  set π0 := πs hK hr14 hφ0 hφ1' with hπ0
  set μ : Option (Fin m) → (Fin m → ℝ) := fun i => postMean (Fm m r η a) π0 (ι hK i) with hμ
  have hfV : 0 < a * (2 * r) ^ m := by rw [haV]; exact hfpos
  have hηV : η ≤ a * (2 * r) ^ m := by rw [haV]; exact hηf
  have hT2 := fun i k => πs_T hm hK hr0 hr14 hη0.le ha hφ0 hφ1' hfV hηV hq hqφ hq0 i k
  have hlo : ∀ i k, Tlo ≤ β m k (μ i) := fun i k => (hT2 i k).1
  have hhi : ∀ i k, i ≠ k → β m k (μ i) ≤ Thi := fun i k h => (hT2 i k).2 h
  refine ⟨Fm m r η a, indicator (range μ) (fun _ => (1:ℝ)),
    ⟨⟨hprob, Fm_compl hr14 η a⟩, Fm_ac r η a, Fm_full hη0⟩, utility_ind μ, ?_⟩
  have hbdd : BddAbove (range fun π : Scheme (Fin m → ℝ) K =>
      expUtil (Fm m r η a) (indicator (range μ) (fun _ => (1:ℝ))) π) :=
    ⟨1, by rintro _ ⟨π, rfl⟩; exact expUtil_le_one _ μ π⟩
  have hO1 : 1 ≤ OPT (Fm m r η a) (indicator (range μ) (fun _ => (1:ℝ))) K := by
    unfold OPT
    exact le_ciSup_of_le hbdd π0 (expUtil_πs hK hr14 hφ0 hφ1').ge
  refine ⟨by linarith, ?_⟩
  have hc : OPTconvex (cube m) (Fm m r η a) (indicator (range μ) (fun _ => (1:ℝ))) K
      ≤ 1 / (x + 1) + ε := by
    unfold OPTconvex
    exact Real.iSup_le (fun π => (convex_bound hm hr0 hr14 hsep hη0.le ha μ Tlo Thi hlo hhi hτ hT
      π.1 π.2).trans hfinal) (by positivity)
  calc _ ≤ 1 / (x + 1) + ε := hc
    _ = (1 / (x + 1) + ε) * 1 := by ring
    _ ≤ (1 / (x + 1) + ε) * OPT (Fm m r η a) (indicator (range μ) (fun _ => (1:ℝ))) K :=
        mul_le_mul_of_nonneg_left hO1 (by positivity)

end ExplainInfoDesign.U41

open ExplainInfoDesign in
theorem solution (m : ℕ) (hm : 1 ≤ m) (K : ℕ) (hK : m + 1 ≤ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : Measure (Fin m → ℝ)) (u : (Fin m → ℝ) → ℝ),
      IsContinuousPrior (cube m) F ∧ IsUtility (cube m) u ∧ 0 < OPT F u K ∧
        OPTconvex (cube m) F u K ≤ (1 / ((m : ℝ) + 1) + ε) * OPT F u K :=
  ExplainInfoDesign.U41.main m hm K hK ε hε
