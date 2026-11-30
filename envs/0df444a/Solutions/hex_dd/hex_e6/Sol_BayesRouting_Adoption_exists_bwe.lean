-- Prove2me | solution 1 for BayesRouting.Adoption.exists_bwe
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:33:41.445067+00:00
-- url     : https://prove2.me/submissions/add3d2ec-f814-4200-988c-c3d12d009d8e

import Mathlib
import Definitions.hex_f5.hex_5d.Def_BayesRouting_Adoption_Game
import Definitions.hex_28.hex_63.Def_BayesRouting_Adoption_Potential
import Definitions.hex_ec.hex_32.Def_BayesRouting_Adoption_Flows
import Definitions.hex_ef.hex_8f.Def_BayesRouting_Adoption_SizeSets

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset Filter Topology

/-! ### Scalar facts about `x ↦ ∫_0^x c` -/

lemma vsi_support {c : ℝ → ℝ} (hc : Monotone c) (hcc : Continuous c) (x y : ℝ) :
    c x * (y - x) ≤ (∫ z in (0:ℝ)..y, c z) - ∫ z in (0:ℝ)..x, c z := by
  rw [intervalIntegral.integral_interval_sub_left
    (hcc.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    (hcc.intervalIntegrable (μ := MeasureTheory.volume) _ _)]
  rcases le_total x y with hxy | hxy
  · have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hxy (continuous_const.intervalIntegrable x y)
      (hcc.intervalIntegrable x y) (fun z hz => hc hz.1)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  · rw [intervalIntegral.integral_symm]
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hxy (hcc.intervalIntegrable y x)
      (continuous_const.intervalIntegrable y x) (fun z hz => hc hz.2)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    nlinarith

lemma vsi_nonneg {c : ℝ → ℝ} (hpos : ∀ z, 0 ≤ z → 0 < c z) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ∫ z in (0:ℝ)..x, c z :=
  intervalIntegral.integral_nonneg hx (fun u hu => (hpos u hu.1).le)

lemma vsi_convex {c : ℝ → ℝ} (hc : Monotone c) (hcc : Continuous c) (x y a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (∫ z in (0:ℝ)..(a * x + b * y), c z) ≤
      a * (∫ z in (0:ℝ)..x, c z) + b * ∫ z in (0:ℝ)..y, c z := by
  have h1 := vsi_support hc hcc (a * x + b * y) x
  have h2 := vsi_support hc hcc (a * x + b * y) y
  have h3 : a * (c (a * x + b * y) * (x - (a * x + b * y))) +
      b * (c (a * x + b * y) * (y - (a * x + b * y))) = 0 := by
    have : b = 1 - a := by linarith
    subst this; ring
  have h4 := mul_le_mul_of_nonneg_left h1 ha
  have h5 := mul_le_mul_of_nonneg_left h2 hb
  set m := ∫ z in (0:ℝ)..(a * x + b * y), c z
  have h6 : a * m + b * m = m := by rw [← add_mul, hab, one_mul]
  nlinarith

/-- Upper bound used for the Lipschitz estimate. -/
lemma vsi_up {c : ℝ → ℝ} (hc : Monotone c) (hcc : Continuous c) (hpos : ∀ z, 0 ≤ z → 0 < c z)
    {w w' Δ M : ℝ} (hw : 0 ≤ w) (hle : w ≤ w' + Δ) (hΔ : 0 ≤ Δ) (hM : w' + Δ ≤ M) :
    (∫ z in (0:ℝ)..w, c z) ≤ (∫ z in (0:ℝ)..w', c z) + c M * Δ := by
  have h := vsi_support hc hcc w w'
  have hcw : 0 < c w := hpos w hw
  have hcM : c w ≤ c M := hc (by linarith)
  rcases le_total w w' with h1 | h1
  · nlinarith
  · nlinarith

/-! ### Helpers on the direction `z^{ij}` and convexity along lines -/

open BayesRouting.Adoption in
lemma brv_pt_i {I : Type} [DecidableEq I] {i j : I} (hij : i ≠ j) (lam : I → ℝ) (ε : ℝ) :
    (lam + ε • pairDir i j) i = lam i + ε := by
  simp [pairDir, Pi.single_apply, hij]

open BayesRouting.Adoption in
lemma brv_pt_j {I : Type} [DecidableEq I] {i j : I} (hij : i ≠ j) (lam : I → ℝ) (ε : ℝ) :
    (lam + ε • pairDir i j) j = lam j - ε := by
  simp [pairDir, Pi.single_apply, hij.symm, sub_eq_add_neg]

open BayesRouting.Adoption in
lemma brv_pt_other {I : Type} [DecidableEq I] {i j k : I} (hki : k ≠ i) (hkj : k ≠ j)
    (lam : I → ℝ) (ε : ℝ) : (lam + ε • pairDir i j) k = lam k := by
  simp [pairDir, Pi.single_apply, hki, hkj]

open BayesRouting.Adoption in
lemma brv_sum_dir {I : Type} [Fintype I] [DecidableEq I] (i j : I) : ∑ k, pairDir i j k = 0 := by
  simp [pairDir, Finset.sum_sub_distrib]

open BayesRouting.Adoption in
lemma brv_mem {I : Type} [Fintype I] [DecidableEq I] {i j : I} (hij : i ≠ j) {lam : I → ℝ}
    (hlam : lam ∈ stdSimplex ℝ I) {ε : ℝ} (h1 : -lam i ≤ ε) (h2 : ε ≤ lam j) :
    lam + ε • pairDir i j ∈ stdSimplex ℝ I := by
  refine ⟨fun k => ?_, ?_⟩
  · by_cases hki : k = i
    · subst hki; rw [brv_pt_i hij]; linarith
    · by_cases hkj : k = j
      · subst hkj; rw [brv_pt_j hij]; linarith
      · rw [brv_pt_other hki hkj]; exact hlam.1 k
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, brv_sum_dir, hlam.2]
    ring

lemma brv_line_convex {I : Type} {f : (I → ℝ) → ℝ} {C : Set (I → ℝ)} (hf : ConvexOn ℝ C f)
    (μ d : I → ℝ) : ConvexOn ℝ {ε : ℝ | μ + ε • d ∈ C} (fun ε => f (μ + ε • d)) := by
  have key : ∀ x y a b : ℝ, a + b = 1 →
      μ + (a • x + b • y) • d = a • (μ + x • d) + b • (μ + y • d) := by
    intro x y a b hab
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(μ k)) * hab
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    show μ + (a • x + b • y) • d ∈ C
    rw [key x y a b hab]
    exact hf.1 hx hy ha hb hab
  · intro x hx y hy a b ha hb hab
    show f (μ + (a • x + b • y) • d) ≤ a • f (μ + x • d) + b • f (μ + y • d)
    rw [key x y a b hab]
    exact hf.2 hx hy ha hb hab

namespace BayesRouting.Adoption

variable {I : Type} [Fintype I] [DecidableEq I] {T : I → Type} [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (T i)] {S E R : Type} [Fintype S] [Fintype E] [DecidableEq E] [Fintype R]

lemma vg_cont (G : Game I T S E R) (s : S) (e : E) : Continuous (G.cost s e) :=
  (G.cost_diff s e).continuous

lemma vg_mono (G : Game I T S E R) (s : S) (e : E) : Monotone (G.cost s e) :=
  (G.cost_strictMono s e).monotone

lemma vg_load_add (G : Game I T S E R) (q p : (k : I) → T k → R → ℝ) (ε : ℝ) (e : E)
    (t : (k : I) → T k) : edgeLoad G (q + ε • p) e t = edgeLoad G q e t + ε * edgeLoad G p e t := by
  simp only [edgeLoad, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    Finset.mul_sum]

lemma vg_load_comb (G : Game I T S E R) (q p : (k : I) → T k → R → ℝ) (a b : ℝ) (e : E)
    (t : (k : I) → T k) :
    edgeLoad G (a • q + b • p) e t = a * edgeLoad G q e t + b * edgeLoad G p e t := by
  simp only [edgeLoad, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    Finset.mul_sum]

lemma vg_load_sub (G : Game I T S E R) (q p : (k : I) → T k → R → ℝ) (e : E)
    (t : (k : I) → T k) : edgeLoad G (q - p) e t = edgeLoad G q e t - edgeLoad G p e t := by
  simp only [edgeLoad, Pi.sub_apply, Finset.sum_sub_distrib]

lemma vg_load_nonneg (G : Game I T S E R) {lam : I → ℝ} {q : (k : I) → T k → R → ℝ}
    (hq : q ∈ feasibleStrategies G lam) (e : E) (t : (k : I) → T k) : 0 ≤ edgeLoad G q e t :=
  Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun k _ => hq.2 k (t k) r))

lemma vg_load_le (G : Game I T S E R) {lam : I → ℝ} (hlam : lam ∈ stdSimplex ℝ I)
    {q : (k : I) → T k → R → ℝ} (hq : q ∈ feasibleStrategies G lam) (e : E)
    (t : (k : I) → T k) : edgeLoad G q e t ≤ G.D := by
  unfold edgeLoad
  calc ∑ r ∈ univ.filter (fun r => e ∈ G.route r), ∑ k, q k (t k) r
      ≤ ∑ r, ∑ k, q k (t k) r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun r _ _ => Finset.sum_nonneg (fun k _ => hq.2 k (t k) r))
    _ = ∑ k, lam k * G.D := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun k _ => hq.1 k (t k))
    _ = G.D := by rw [← Finset.sum_mul, hlam.2, one_mul]

lemma vg_pot_nonneg (G : Game I T S E R) {lam : I → ℝ} {q : (k : I) → T k → R → ℝ}
    (hq : q ∈ feasibleStrategies G lam) : 0 ≤ potential G q :=
  Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun t _ =>
    mul_nonneg (G.prior_nonneg s t) (vsi_nonneg (G.cost_pos s e) (vg_load_nonneg G hq e t))

lemma vg_bdd (G : Game I T S E R) (lam : I → ℝ) :
    BddBelow (potential G '' feasibleStrategies G lam) :=
  ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact vg_pot_nonneg G hq⟩

lemma vg_nonempty [Nonempty R] (G : Game I T S E R) {lam : I → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    (feasibleStrategies G lam).Nonempty := by
  refine ⟨fun k _ _ => lam k * G.D / (Fintype.card R : ℝ), fun k _ => ?_, fun k _ _ => ?_⟩
  · have : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · exact div_nonneg (mul_nonneg (hlam k) G.D_pos.le) (Nat.cast_nonneg _)

lemma vg_le (G : Game I T S E R) {lam : I → ℝ} {q : (k : I) → T k → R → ℝ}
    (hq : q ∈ feasibleStrategies G lam) : eqPotential G lam ≤ potential G q :=
  csInf_le (vg_bdd G lam) ⟨q, hq, rfl⟩

lemma vg_inf_bound {X : Type} {s : Set X} (hs : s.Nonempty) (f : X → ℝ) {b K : ℝ} (hb : 0 ≤ b)
    (h : ∀ x ∈ s, K ≤ b * f x) : K ≤ b * sInf (f '' s) := by
  rcases hb.lt_or_eq with hb | hb
  · have : K / b ≤ sInf (f '' s) := by
      apply le_csInf (hs.image f)
      rintro _ ⟨x, hx, rfl⟩
      rw [div_le_iff₀ hb]; linarith [h x hx]
    rw [div_le_iff₀ hb] at this; linarith
  · obtain ⟨x, hx⟩ := hs
    have := h x hx; rw [← hb] at this ⊢; simpa using this

lemma vg_typeProb_pos [∀ i, Nonempty (T i)] (G : Game I T S E R) (k : I) (tk : T k) :
    0 < typeProb G k tk := by
  unfold typeProb
  rw [Finset.sum_comm]
  set t0 : (k' : I) → T k' := Function.update (fun k' => Classical.arbitrary (T k')) k tk
  have hmem : t0 ∈ univ.filter (fun t : (k' : I) → T k' => t k = tk) := by
    simp [t0]
  calc (0:ℝ) < ∑ s, G.prior s t0 := G.prior_full_support t0
    _ ≤ _ := Finset.single_le_sum (f := fun t => ∑ s, G.prior s t)
        (fun t _ => Finset.sum_nonneg (fun s _ => G.prior_nonneg s t)) hmem

lemma vg_lin [∀ i, Nonempty (T i)] (G : Game I T S E R) (q p : (k : I) → T k → R → ℝ) :
    ∑ s, ∑ e, ∑ t, G.prior s t * (G.cost s e (edgeLoad G q e t) * edgeLoad G p e t) =
      ∑ k, ∑ tk, typeProb G k tk * ∑ r, expCost G q k tk r * p k tk r := by
  set F : I → R → S → ((k : I) → T k) → E → ℝ := fun k r s t e =>
    if e ∈ G.route r then G.prior s t * (G.cost s e (edgeLoad G q e t) * p k (t k) r) else 0
    with hF
  have hL : ∑ s, ∑ e, ∑ t, G.prior s t * (G.cost s e (edgeLoad G q e t) * edgeLoad G p e t) =
      ∑ s, ∑ e, ∑ t, ∑ r, ∑ k, F k r s t e := by
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun t _ => ?_
    have hp : edgeLoad G p e t = ∑ r, if e ∈ G.route r then ∑ k, p k (t k) r else 0 := by
      simp only [edgeLoad, Finset.sum_filter]
    rw [hp, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hF]
    split_ifs <;> simp [Finset.mul_sum]
  have hswap : ∑ s, ∑ e, ∑ t, ∑ r, ∑ k, F k r s t e = ∑ k, ∑ r, ∑ s, ∑ t, ∑ e, F k r s t e := by
    calc _ = ∑ s, ∑ e, ∑ t, ∑ k, ∑ r, F k r s t e :=
          Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun e _ =>
            Finset.sum_congr rfl fun t _ => Finset.sum_comm
      _ = ∑ s, ∑ e, ∑ k, ∑ t, ∑ r, F k r s t e :=
          Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun e _ => Finset.sum_comm
      _ = ∑ s, ∑ k, ∑ e, ∑ t, ∑ r, F k r s t e :=
          Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ k, ∑ s, ∑ e, ∑ t, ∑ r, F k r s t e := Finset.sum_comm
      _ = ∑ k, ∑ s, ∑ e, ∑ r, ∑ t, F k r s t e :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ =>
            Finset.sum_congr rfl fun e _ => Finset.sum_comm
      _ = ∑ k, ∑ s, ∑ r, ∑ e, ∑ t, F k r s t e :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ k, ∑ r, ∑ s, ∑ e, ∑ t, F k r s t e :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ k, ∑ r, ∑ s, ∑ t, ∑ e, F k r s t e :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ =>
            Finset.sum_congr rfl fun s _ => Finset.sum_comm
  have hR : ∀ k, ∑ tk, typeProb G k tk * ∑ r, expCost G q k tk r * p k tk r =
      ∑ r, ∑ s, ∑ t, ∑ e, F k r s t e := by
    intro k
    have step1 : ∀ tk, typeProb G k tk * ∑ r, expCost G q k tk r * p k tk r =
        ∑ r, ∑ s, ∑ t ∈ univ.filter (fun t : (k' : I) → T k' => t k = tk), ∑ e, F k r s t e := by
      intro tk
      have hne := (vg_typeProb_pos G k tk).ne'
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold expCost belief
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htk : t k = tk := (Finset.mem_filter.mp ht).2
      have he : ∑ e, F k r s t e =
          ∑ e ∈ G.route r, G.prior s t * (G.cost s e (edgeLoad G q e t) * p k (t k) r) := by
        simp only [hF]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [he, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [htk]
      field_simp
    rw [Finset.sum_congr rfl fun tk _ => step1 tk, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact Finset.sum_fiberwise univ (fun t : (k' : I) → T k' => t k) (fun t => ∑ e, F k r s t e)
  rw [hL, hswap]
  exact Finset.sum_congr rfl fun k _ => (hR k).symm

lemma vg_bwe_sum [∀ i, Nonempty (T i)] [Nonempty R] (G : Game I T S E R) {lam : I → ℝ}
    {q : (k : I) → T k → R → ℝ} (hq : IsBWE G lam q) (k : I) (tk : T k) :
    ∑ r, expCost G q k tk r * q k tk r =
      univ.inf' univ_nonempty (fun r => expCost G q k tk r) * (lam k * G.D) := by
  rw [← hq.1.1 k tk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rcases (hq.1.2 k tk r).lt_or_eq with h | h
  · have : expCost G q k tk r = univ.inf' univ_nonempty (fun r => expCost G q k tk r) :=
      le_antisymm (Finset.le_inf' _ _ fun r' _ => hq.2 k tk r h r')
        (Finset.inf'_le _ (mem_univ r))
    rw [this]
  · rw [← h]; ring

lemma vg_ge_min [Nonempty R] (G : Game I T S E R) {lam' : I → ℝ}
    {q' : (k : I) → T k → R → ℝ} (hq' : q' ∈ feasibleStrategies G lam')
    (q : (k : I) → T k → R → ℝ) (k : I) (tk : T k) :
    univ.inf' univ_nonempty (fun r => expCost G q k tk r) * (lam' k * G.D) ≤
      ∑ r, expCost G q k tk r * q' k tk r := by
  rw [← hq'.1 k tk, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_right (Finset.inf'_le _ (mem_univ r)) (hq'.2 k tk r)

lemma vg_pot_support (G : Game I T S E R) (q q' : (k : I) → T k → R → ℝ) :
    ∑ s, ∑ e, ∑ t, G.prior s t * (G.cost s e (edgeLoad G q e t) * edgeLoad G (q' - q) e t) ≤
      potential G q' - potential G q := by
  unfold potential
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun e _ =>
    Finset.sum_le_sum fun t _ => ?_
  rw [vg_load_sub, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (vsi_support (vg_mono G s e) (vg_cont G s e) _ _)
    (G.prior_nonneg s t)

lemma vg_lower [∀ i, Nonempty (T i)] [Nonempty R] (G : Game I T S E R) {lam : I → ℝ}
    {q : (k : I) → T k → R → ℝ} (hq : IsBWE G lam q) {lam' : I → ℝ}
    {q' : (k : I) → T k → R → ℝ} (hq' : q' ∈ feasibleStrategies G lam') :
    potential G q + G.D * ∑ k, (lam' k - lam k) * popCost G q k ≤ potential G q' := by
  have h1 := vg_pot_support G q q'
  rw [vg_lin] at h1
  suffices G.D * ∑ k, (lam' k - lam k) * popCost G q k ≤
      ∑ k, ∑ tk, typeProb G k tk * ∑ r, expCost G q k tk r * (q' - q) k tk r by linarith
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  unfold popCost
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun tk _ => ?_
  have e1 := vg_bwe_sum G hq k tk
  have e2 := vg_ge_min G hq' q k tk
  have hsub : ∑ r, expCost G q k tk r * (q' - q) k tk r =
      ∑ r, expCost G q k tk r * q' k tk r - ∑ r, expCost G q k tk r * q k tk r := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Pi.sub_apply]; ring
  rw [hsub, e1]
  have hp := (vg_typeProb_pos G k tk).le
  set m := univ.inf' univ_nonempty (fun r => expCost G q k tk r)
  calc G.D * ((lam' k - lam k) * (typeProb G k tk * m))
      = typeProb G k tk * (m * (lam' k * G.D) - m * (lam k * G.D)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hp

lemma vg_hasDeriv (G : Game I T S E R) (q p : (k : I) → T k → R → ℝ) :
    HasDerivAt (fun ε : ℝ => potential G (q + ε • p))
      (∑ s, ∑ e, ∑ t, G.prior s t * (G.cost s e (edgeLoad G q e t) * edgeLoad G p e t)) 0 := by
  have hfun : (fun ε : ℝ => potential G (q + ε • p)) = fun ε => ∑ s, ∑ e, ∑ t,
      G.prior s t * ∫ z in (0:ℝ)..(edgeLoad G q e t + ε * edgeLoad G p e t), G.cost s e z := by
    funext ε; unfold potential; simp only [vg_load_add]
  rw [hfun]
  apply HasDerivAt.fun_sum; intro s _
  apply HasDerivAt.fun_sum; intro e _
  apply HasDerivAt.fun_sum; intro t _
  apply HasDerivAt.const_mul
  have h1 : HasDerivAt (fun ε : ℝ => edgeLoad G q e t + ε * edgeLoad G p e t)
      (edgeLoad G p e t) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (edgeLoad G p e t)).const_add
      (edgeLoad G q e t)
  have h2 := ((vg_cont G s e).integral_hasStrictDerivAt 0
    (edgeLoad G q e t + 0 * edgeLoad G p e t)).hasDerivAt
  have h3 := h2.comp (0:ℝ) h1
  rw [zero_mul, add_zero] at h3
  exact h3

lemma vg_convex [∀ i, Nonempty (T i)] [Nonempty R] (G : Game I T S E R) :
    ConvexOn ℝ (stdSimplex ℝ I) (eqPotential G) := by
  refine ⟨convex_stdSimplex ℝ I, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have key : ∀ q ∈ feasibleStrategies G x, ∀ q' ∈ feasibleStrategies G y,
      eqPotential G (a • x + b • y) ≤ a * potential G q + b * potential G q' := by
    intro q hq q' hq'
    have hmem : a • q + b • q' ∈ feasibleStrategies G (a • x + b • y) := by
      refine ⟨fun k tk => ?_, fun k tk r => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hq.1 k tk, hq'.1 k tk]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hq.2 k tk r)) (mul_nonneg hb (hq'.2 k tk r))
    refine (vg_le G hmem).trans ?_
    unfold potential
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun e _ =>
      Finset.sum_le_sum fun t _ => ?_
    rw [vg_load_comb]
    have h := vsi_convex (vg_mono G s e) (vg_cont G s e) (edgeLoad G q e t)
      (edgeLoad G q' e t) a b ha hb hab
    have hp := G.prior_nonneg s t
    calc G.prior s t * ∫ z in (0:ℝ)..(a * edgeLoad G q e t + b * edgeLoad G q' e t), G.cost s e z
        ≤ G.prior s t * (a * (∫ z in (0:ℝ)..(edgeLoad G q e t), G.cost s e z) +
            b * ∫ z in (0:ℝ)..(edgeLoad G q' e t), G.cost s e z) :=
          mul_le_mul_of_nonneg_left h hp
      _ = _ := by ring
  have hQx := vg_nonempty G hx.1
  have hQy := vg_nonempty G hy.1
  have h2 : ∀ q' ∈ feasibleStrategies G y,
      eqPotential G (a • x + b • y) - a * eqPotential G x ≤ b * potential G q' := by
    intro q' hq'
    have h := vg_inf_bound hQx (potential G) ha
      (K := eqPotential G (a • x + b • y) - b * potential G q')
      (fun q hq => by linarith [key q hq q' hq'])
    change _ ≤ a * eqPotential G x at h
    linarith
  have h3 := vg_inf_bound hQy (potential G) hb
    (K := eqPotential G (a • x + b • y) - a * eqPotential G x) h2
  change _ ≤ b * eqPotential G y at h3
  linarith

lemma vg_transfer [Nonempty R] (G : Game I T S E R) {lam lam' : I → ℝ}
    (hl : ∀ k, 0 ≤ lam k) (hl' : ∀ k, 0 ≤ lam' k) {q' : (k : I) → T k → R → ℝ}
    (hq' : q' ∈ feasibleStrategies G lam') :
    ∃ q ∈ feasibleStrategies G lam, ∃ Δ : ℝ, 0 ≤ Δ ∧ Δ ≤ G.D * ∑ k, |lam k - lam' k| ∧
      Δ ≤ G.D * ∑ k, lam k ∧ ∀ e t, edgeLoad G q e t ≤ edgeLoad G q' e t + Δ := by
  have hD := G.D_pos
  have hR : (0:ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  set a : I → ℝ := fun k => if lam k ≤ lam' k then lam k / lam' k else 1 with ha
  set b : I → ℝ := fun k => if lam k ≤ lam' k then 0 else (lam k - lam' k) * G.D /
    (Fintype.card R : ℝ) with hb
  have ha0 : ∀ k, 0 ≤ a k := fun k => by
    simp only [ha]; split_ifs
    · exact div_nonneg (hl k) (hl' k)
    · exact zero_le_one
  have ha1 : ∀ k, a k ≤ 1 := fun k => by
    simp only [ha]; split_ifs with h
    · rcases (hl' k).lt_or_eq with h' | h'
      · rw [div_le_one h']; exact h
      · rw [← h', div_zero]; exact zero_le_one
    · exact le_rfl
  have hb0 : ∀ k, 0 ≤ b k := fun k => by
    simp only [hb]; split_ifs with h
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (by linarith) hD.le) hR.le
  have hbR : ∀ k, (Fintype.card R : ℝ) * b k = if lam k ≤ lam' k then 0 else (lam k - lam' k) * G.D := by
    intro k; simp only [hb]; split_ifs
    · ring
    · field_simp
  refine ⟨fun k tk r => a k * q' k tk r + b k, ⟨fun k tk => ?_, fun k tk r => ?_⟩,
    (Fintype.card R : ℝ) * ∑ k, b k, ?_, ?_, ?_, fun e t => ?_⟩
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hq'.1 k tk, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hbR k]
    simp only [ha]
    split_ifs with h
    · rcases (hl' k).lt_or_eq with h' | h'
      · field_simp; ring
      · have : lam k = 0 := le_antisymm (h'.symm ▸ h) (hl k)
        rw [← h', this]; ring
    · ring
  · exact add_nonneg (mul_nonneg (ha0 k) (hq'.2 k tk r)) (hb0 k)
  · exact mul_nonneg hR.le (Finset.sum_nonneg fun k _ => hb0 k)
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hbR k]; split_ifs with h
    · exact mul_nonneg hD.le (abs_nonneg _)
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self _) hD.le
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hbR k]; split_ifs with h
    · exact mul_nonneg hD.le (hl k)
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith [hl' k]) hD.le
  · unfold edgeLoad
    calc ∑ r ∈ univ.filter (fun r => e ∈ G.route r), ∑ k, (a k * q' k (t k) r + b k)
        = ∑ r ∈ univ.filter (fun r => e ∈ G.route r), ∑ k, a k * q' k (t k) r +
            ∑ r ∈ univ.filter (fun r => e ∈ G.route r), ∑ k, b k := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ => Finset.sum_add_distrib
      _ ≤ ∑ r ∈ univ.filter (fun r => e ∈ G.route r), ∑ k, q' k (t k) r +
            ∑ r, ∑ k, b k :=
          add_le_add (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun k _ =>
              mul_le_of_le_one_left (hq'.2 k (t k) r) (ha1 k))
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset (fun r => e ∈ G.route r) (univ : Finset R))
              (fun r _ _ => Finset.sum_nonneg fun k _ => hb0 k))
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma vg_lip [∀ i, Nonempty (T i)] [Nonempty R] (G : Game I T S E R) {lam lam' : I → ℝ}
    (hlam : lam ∈ stdSimplex ℝ I) (hlam' : lam' ∈ stdSimplex ℝ I) :
    eqPotential G lam ≤ eqPotential G lam' +
      (∑ s, ∑ e, ∑ t, G.prior s t * G.cost s e (2 * G.D)) * (G.D * ∑ k, |lam k - lam' k|) := by
  set K := ∑ s, ∑ e, ∑ t, G.prior s t * G.cost s e (2 * G.D) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun e _ =>
    Finset.sum_nonneg fun t _ => mul_nonneg (G.prior_nonneg s t)
      (G.cost_pos s e _ (by linarith [G.D_pos])).le
  have h := vg_inf_bound (vg_nonempty G hlam'.1) (potential G) zero_le_one
    (K := eqPotential G lam - K * (G.D * ∑ k, |lam k - lam' k|)) (fun q' hq' => by
      obtain ⟨q, hq, Δ, hΔ0, hΔ1, hΔ2, hw⟩ := vg_transfer G hlam.1 hlam'.1 hq'
      rw [hlam.2, mul_one] at hΔ2
      have h1 : potential G q ≤ potential G q' + K * Δ := by
        unfold potential
        rw [hK, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun s _ => ?_
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun e _ => ?_
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun t _ => ?_
        have := vsi_up (vg_mono G s e) (vg_cont G s e) (G.cost_pos s e)
          (vg_load_nonneg G hq e t) (hw e t) hΔ0
          (by linarith [vg_load_le G hlam' hq' e t] : edgeLoad G q' e t + Δ ≤ 2 * G.D)
        have hp := G.prior_nonneg s t
        calc G.prior s t * ∫ z in (0:ℝ)..(edgeLoad G q e t), G.cost s e z
            ≤ G.prior s t * ((∫ z in (0:ℝ)..(edgeLoad G q' e t), G.cost s e z) +
                G.cost s e (2 * G.D) * Δ) := mul_le_mul_of_nonneg_left this hp
          _ = _ := by ring
      have h2 := vg_le G hq
      have h3 : K * Δ ≤ K * (G.D * ∑ k, |lam k - lam' k|) := mul_le_mul_of_nonneg_left hΔ1 hK0
      linarith)
  change _ ≤ 1 * eqPotential G lam' at h
  linarith

lemma vg_part2 [∀ i, Nonempty (T i)] [Nonempty R] (G : Game I T S E R) :
    ∀ lam ∈ stdSimplex ℝ I, ∀ d : I → ℝ, (∃ δ : ℝ, 0 < δ ∧ lam + δ • d ∈ stdSimplex ℝ I) →
      ∃ L : ℝ, Tendsto (fun ε : ℝ => (eqPotential G (lam + ε • d) - eqPotential G lam) / ε)
        (𝓝[>] 0) (𝓝 L) := by
  intro lam hlam d ⟨δ, hδ, hδmem⟩
  have hconv := brv_line_convex (vg_convex G) lam d
  have h0 : (0:ℝ) ∈ {ε : ℝ | lam + ε • d ∈ stdSimplex ℝ I} := by simpa using hlam
  have hsub : Set.Icc 0 δ ⊆ {ε : ℝ | lam + ε • d ∈ stdSimplex ℝ I} :=
    by rw [← segment_eq_Icc hδ.le]; exact hconv.1.segment_subset h0 hδmem
  set K := ∑ s, ∑ e, ∑ t, G.prior s t * G.cost s e (2 * G.D)
  refine ⟨_, MonotoneOn.tendsto_nhdsWithin_Ioo_right (y := δ) ⟨δ / 2, by linarith, by linarith⟩
    ?_ ⟨-(K * (G.D * ∑ k, |d k|)), ?_⟩⟩
  · intro x hx y hy hxy
    have := hconv.secant_mono (a := 0) (x := x) (y := y) h0 (hsub ⟨hx.1.le, hx.2.le⟩)
      (hsub ⟨hy.1.le, hy.2.le⟩) (ne_of_gt hx.1) (ne_of_gt hy.1) hxy
    simpa using this
  · rintro _ ⟨ε, hε, rfl⟩
    have hmem : lam + ε • d ∈ stdSimplex ℝ I := hsub ⟨hε.1.le, hε.2.le⟩
    have h := vg_lip G hlam hmem
    have habs : ∑ k, |lam k - (lam + ε • d) k| = ε * ∑ k, |d k| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_add_cancel_left, abs_neg,
        abs_mul, abs_of_pos hε.1]
    rw [habs] at h
    rw [le_div_iff₀ hε.1]
    nlinarith

lemma vg_part3 [∀ i, Nonempty (T i)] [Nonempty R] (G : Game I T S E R) :
    ∀ lam ∈ stdSimplex ℝ I, ∀ i j : I, i ≠ j → 0 < lam j →
      ∀ q : (k : I) → T k → R → ℝ, IsBWE G lam q →
        Tendsto (fun ε : ℝ => (eqPotential G (lam + ε • pairDir i j) - eqPotential G lam) / ε)
          (𝓝[>] 0) (𝓝 (-(G.D * (popCost G q j - popCost G q i)))) := by
  classical
  intro lam hlam i j hij hj q hq
  have hD := G.D_pos
  have hex : ∀ k (tk : T k), ∃ r ∈ (univ : Finset R), ∀ r' ∈ (univ : Finset R),
      expCost G q k tk r ≤ expCost G q k tk r' := fun k tk =>
    Finset.exists_min_image univ (fun r => expCost G q k tk r) univ_nonempty
  set rs : (k : I) → T k → R := fun k tk => (hex k tk).choose with hrs
  have hrs_eq : ∀ k (tk : T k), expCost G q k tk (rs k tk) =
      univ.inf' univ_nonempty (fun r => expCost G q k tk r) := fun k tk =>
    le_antisymm (Finset.le_inf' _ _ fun r' hr' => (hex k tk).choose_spec.2 r' hr')
      (Finset.inf'_le _ (mem_univ _))
  set p : (k : I) → T k → R → ℝ := fun k tk r =>
    (if k = i then (if r = rs k tk then G.D else 0) else 0) -
      (if k = j then q k tk r / lam j else 0) with hp
  -- the linear term
  have hrow : ∀ k (tk : T k), ∑ r, expCost G q k tk r * p k tk r =
      (if k = i then G.D * univ.inf' univ_nonempty (fun r => expCost G q k tk r) else 0) -
        (if k = j then G.D * univ.inf' univ_nonempty (fun r => expCost G q k tk r) else 0) := by
    intro k tk
    simp only [hp, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · split_ifs with h
      · simp only [mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, if_true, hrs_eq]; ring
      · simp
    · split_ifs with h
      · subst h
        have := vg_bwe_sum G hq k tk
        simp only [mul_div_assoc'] 
        rw [← Finset.sum_div, this]
        field_simp
      · simp
  have hk : ∀ k, ∑ tk, typeProb G k tk * ∑ r, expCost G q k tk r * p k tk r =
      (if k = i then G.D * popCost G q k else 0) - (if k = j then G.D * popCost G q k else 0) := by
    intro k
    simp only [hrow, mul_sub, Finset.sum_sub_distrib]
    unfold popCost
    congr 1
    · split_ifs with h
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun tk _ => by ring
      · simp
    · split_ifs with h
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun tk _ => by ring
      · simp
  have hlin : ∑ s, ∑ e, ∑ t, G.prior s t * (G.cost s e (edgeLoad G q e t) * edgeLoad G p e t) =
      -(G.D * (popCost G q j - popCost G q i)) := by
    rw [vg_lin, Finset.sum_congr rfl fun k _ => hk k, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, mem_univ, if_true]
    ring
  have hfeas : ∀ ε : ℝ, 0 ≤ ε → ε ≤ lam j →
      q + ε • p ∈ feasibleStrategies G (lam + ε • pairDir i j) := by
    intro ε h0 h1
    refine ⟨fun k tk => ?_, fun k tk r => ?_⟩
    · have hsp : ∑ r, p k tk r = G.D * pairDir i j k := by
        simp only [hp, Finset.sum_sub_distrib, pairDir, Pi.sub_apply, Pi.single_apply]
        by_cases hki : k = i
        · have hkj : k ≠ j := fun h => hij (hki.symm.trans h)
          simp only [if_pos hki, if_neg hkj, Finset.sum_const_zero, sub_zero]
          simp
        · by_cases hkj : k = j
          · simp only [if_neg hki, if_pos hkj, Finset.sum_const_zero, zero_sub]
            rw [← Finset.sum_div, hq.1.1 k tk, hkj, mul_div_right_comm, div_self hj.ne']
            ring
          · simp only [if_neg hki, if_neg hkj, Finset.sum_const_zero, sub_zero]
            simp
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hq.1.1 k tk, hsp]
      ring
    · have hq0 := hq.1.2 k tk r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp]
      by_cases hki : k = i
      · have hkj : k ≠ j := fun h => hij (hki.symm.trans h)
        rw [if_pos hki, if_neg hkj]
        split_ifs
        · nlinarith
        · simp [hq0]
      · by_cases hkj : k = j
        · rw [if_neg hki, if_pos hkj]
          have : ε * (q k tk r / lam j) ≤ q k tk r := by
            rw [mul_div_assoc', div_le_iff₀ hj]; nlinarith
          linarith
        · rw [if_neg hki, if_neg hkj]; simp [hq0]
  have hΦ0 : eqPotential G lam = potential G q := by
    refine le_antisymm (vg_le G hq.1) (le_csInf ((vg_nonempty G hlam.1).image _) ?_)
    rintro _ ⟨q', hq', rfl⟩
    have := vg_lower G hq hq'
    simp only [sub_self, zero_mul, Finset.sum_const_zero, mul_zero, add_zero] at this
    exact this
  have hsumdir : ∀ ε : ℝ, ∑ k, ((lam + ε • pairDir i j) k - lam k) * popCost G q k =
      ε * (popCost G q i - popCost G q j) := by
    intro ε
    have hk' : ∀ k, ((lam + ε • pairDir i j) k - lam k) * popCost G q k =
        (if k = i then ε * popCost G q k else 0) - (if k = j then ε * popCost G q k else 0) := by
      intro k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pairDir, Pi.sub_apply, Pi.single_apply]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun k _ => hk' k, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, mem_univ, if_true]
    ring
  have hlow : ∀ ε : ℝ, 0 < ε → ε ≤ lam j →
      eqPotential G lam - ε * (G.D * (popCost G q j - popCost G q i)) ≤ eqPotential G (lam + ε • pairDir i j) := by
    intro ε h0 h1
    have hmem := brv_mem hij hlam (by linarith [hlam.1 i]) h1
    apply le_csInf ((vg_nonempty G hmem.1).image _)
    rintro _ ⟨q', hq', rfl⟩
    have := vg_lower G hq hq'
    rw [hsumdir] at this
    rw [hΦ0]
    linarith
  have hder := vg_hasDeriv G q p
  rw [hlin] at hder
  have hslope := hder.tendsto_slope_zero_right
  have hslope' : Tendsto (fun ε : ℝ => (potential G (q + ε • p) - eqPotential G lam) / ε)
      (𝓝[>] 0) (𝓝 (-(G.D * (popCost G q j - popCost G q i)))) := by
    refine hslope.congr' (Eventually.of_forall fun ε => ?_)
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul, hΦ0]
    rw [div_eq_inv_mul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hslope' ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hj] with ε hε
    rw [le_div_iff₀ hε.1]
    have := hlow ε hε.1 hε.2.le
    linarith
  · filter_upwards [Ioo_mem_nhdsGT hj] with ε hε
    exact div_le_div_of_nonneg_right (by linarith [vg_le G (hfeas ε hε.1.le hε.2.le)]) hε.1.le

end BayesRouting.Adoption


namespace BayesRouting.Adoption

variable {I : Type} [Fintype I] [DecidableEq I] {T : I → Type} [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (T i)] {S E R : Type} [Fintype S] [Fintype E] [DecidableEq E] [Fintype R]

lemma ad_pot_eq (G : Game I T S E R) (q : (k : I) → T k → R → ℝ) :
    potential G q = flowPotential G (routeFlow q) := rfl

lemma ad_sum_update (q : (k : I) → T k → R → ℝ) (t : (k : I) → T k) (i : I) (ti : T i)
    (r : R) :
    ∑ k, q k (Function.update t i ti k) r = q i ti r + ∑ k ∈ univ.erase i, q k (t k) r := by
  rw [← Finset.add_sum_erase _ _ (mem_univ i)]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

lemma ad_routeFlow_mem (G : Game I T S E R) {lam : I → ℝ} (hsum : ∑ k, lam k = 1)
    {q : (k : I) → T k → R → ℝ} (hq : q ∈ feasibleStrategies G lam) :
    routeFlow q ∈ flowBase G := by
  refine ⟨fun r i ti ti' t t' => ?_, fun t => ?_, fun r t => ?_⟩
  · simp only [routeFlow, ad_sum_update]; ring
  · simp only [routeFlow]; rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun k _ => hq.1 k (t k), ← Finset.sum_mul, hsum, one_mul]
  · exact Finset.sum_nonneg fun k _ => hq.2 k (t k) r

lemma ad_impact_le [∀ i, Nonempty (T i)] [Nonempty R] (G : Game I T S E R) {lam : I → ℝ}
    (hsum : ∑ k, lam k = 1) {q : (k : I) → T k → R → ℝ} (hq : q ∈ feasibleStrategies G lam)
    (i : I) : impact G i (routeFlow q) ≤ lam i * G.D := by
  unfold impact
  refine Finset.sup'_le _ _ fun t _ => ?_
  have h1 : ∀ r, ∑ k ∈ univ.erase i, q k (t k) r ≤
      univ.inf' univ_nonempty (fun ti : T i => routeFlow q r (Function.update t i ti)) := by
    intro r
    refine Finset.le_inf' _ _ fun ti _ => ?_
    simp only [routeFlow, ad_sum_update]
    linarith [hq.2 i ti r]
  have h2 : ∑ r, ∑ k ∈ univ.erase i, q k (t k) r = (1 - lam i) * G.D := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun k _ => hq.1 k (t k), ← Finset.sum_mul]
    congr 1
    rw [← hsum, ← Finset.add_sum_erase _ _ (mem_univ i)]; ring
  have := Finset.sum_le_sum fun r (_ : r ∈ univ) => h1 r
  linarith

/-- Separability: a route flow satisfying (14a) is determined by its one-coordinate deviations
from a reference profile. -/
lemma ad_separable (G : Game I T S E R) {f : R → ((k : I) → T k) → ℝ} (hf : f ∈ flowBase G)
    (th : (k : I) → T k) (r : R) (t : (k : I) → T k) :
    f r t = f r th + ∑ i, (f r (Function.update th i (t i)) - f r th) := by
  have key : ∀ A : Finset I, f r (fun k => if k ∈ A then t k else th k) =
      f r th + ∑ i ∈ A, (f r (Function.update th i (t i)) - f r th) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert a A ha ih =>
      set tA : (k : I) → T k := fun k => if k ∈ A then t k else th k with htA
      have e1 : (fun k => if k ∈ insert a A then t k else th k) = Function.update tA a (t a) := by
        funext k
        by_cases hk : k = a
        · subst hk; simp
        · simp [hk, htA]
      have e2 : tA = Function.update tA a (th a) := by
        have : tA a = th a := by simp [htA, ha]
        rw [← this, Function.update_eq_self]
      have h14 := hf.1 r a (t a) (th a) tA th
      rw [Function.update_eq_self] at h14
      have e3 : f r (Function.update tA a (th a)) = f r tA := by rw [← e2]
      rw [e1, Finset.sum_insert ha]
      linarith
  have := key univ
  simpa using this

lemma ad_decomp [∀ i, Nonempty (T i)] [Nonempty R] (G : Game I T S E R)
    {f : R → ((k : I) → T k) → ℝ} (hf : f ∈ flowBase G) :
    ∃ J : I → ℝ, (∀ i, 0 ≤ J i) ∧ (∑ i, J i ≤ G.D) ∧ (∀ i, J i ≤ impact G i f) ∧
      ∀ lam : I → ℝ, ∑ k, lam k = 1 → (∀ i, J i ≤ lam i * G.D) →
        ∃ q ∈ feasibleStrategies G lam, routeFlow q = f := by
  set th : (k : I) → T k := fun k => Classical.arbitrary (T k)
  set mn : I → R → ℝ := fun i r =>
    univ.inf' univ_nonempty (fun ti : T i => f r (Function.update th i ti)) with hmn
  set g : (i : I) → T i → R → ℝ := fun i ti r => f r (Function.update th i ti) - mn i r with hg
  set c : R → ℝ := fun r => f r th + ∑ i, (mn i r - f r th) with hc
  set J : I → ℝ := fun i => G.D - ∑ r, mn i r with hJ
  have hg0 : ∀ i ti r, 0 ≤ g i ti r := fun i ti r => by
    simp only [hg, sub_nonneg, hmn]; exact Finset.inf'_le _ (mem_univ ti)
  have hfg : ∀ r t, f r t = ∑ i, g i (t i) r + c r := by
    intro r t
    rw [ad_separable G hf th r t]
    simp only [hg, hc, Finset.sum_sub_distrib]; ring
  have hc0 : ∀ r, 0 ≤ c r := by
    intro r
    have hex : ∀ i, ∃ ti : T i, f r (Function.update th i ti) = mn i r := fun i => by
      obtain ⟨ti, -, h⟩ := Finset.exists_mem_eq_inf' univ_nonempty
        (fun ti : T i => f r (Function.update th i ti))
      exact ⟨ti, h.symm⟩
    choose ts hts using hex
    have := hfg r ts
    have hz : ∑ i, g i (ts i) r = 0 := Finset.sum_eq_zero fun i _ => by simp [hg, hts]
    rw [hz, zero_add] at this
    rw [← this]; exact hf.2.2 r ts
  have hgJ : ∀ i ti, ∑ r, g i ti r = J i := by
    intro i ti
    simp only [hg, hJ, Finset.sum_sub_distrib, hf.2.1]
  have hJ0 : ∀ i, 0 ≤ J i := fun i => by
    rw [← hgJ i (th i)]; exact Finset.sum_nonneg fun r _ => hg0 i _ r
  have hcs : ∑ r, c r = G.D - ∑ i, J i := by
    have h := hf.2.1 th
    simp only [hfg] at h
    rw [Finset.sum_add_distrib, Finset.sum_comm] at h
    simp only [hgJ] at h
    linarith
  have hJs : ∑ i, J i ≤ G.D := by
    have := Finset.sum_nonneg fun r (_ : r ∈ univ) => hc0 r
    linarith
  refine ⟨J, hJ0, hJs, fun i => ?_, fun lam hsum hlam => ?_⟩
  · unfold impact
    refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (mem_univ th))
    rfl
  set den := G.D - ∑ i, J i with hden
  set α : I → ℝ := fun i => (lam i * G.D - J i) / den with hα
  have hnum : ∑ i, (lam i * G.D - J i) = den := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  have hden0 : 0 ≤ den := by linarith
  refine ⟨fun i ti r => g i ti r + α i * c r, ⟨fun i ti => ?_, fun i ti r => ?_⟩, ?_⟩
  · rw [Finset.sum_add_distrib, hgJ, ← Finset.mul_sum, hcs]
    rcases hden0.lt_or_eq with hd | hd
    · simp only [hα]; rw [div_mul_cancel₀ _ hd.ne']; ring
    · rw [← hd, mul_zero, add_zero]
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k (_ : k ∈ univ) =>
        sub_nonneg.2 (hlam k))).1 (by rw [hnum, ← hd])
      linarith [hz i (mem_univ i)]
  · exact add_nonneg (hg0 i ti r) (mul_nonneg (div_nonneg (sub_nonneg.2 (hlam i)) hden0) (hc0 r))
  · funext r t
    simp only [routeFlow]
    rw [hfg r t, Finset.sum_add_distrib, ← Finset.sum_mul]
    rcases hden0.lt_or_eq with hd | hd
    · have : ∑ i, α i = 1 := by
        simp only [hα]; rw [← Finset.sum_div, hnum, div_self hd.ne']
      rw [this, one_mul]
    · have hcz := (Finset.sum_eq_zero_iff_of_nonneg (fun r (_ : r ∈ univ) => hc0 r)).1
        (by rw [hcs, ← hd])
      rw [hcz r (mem_univ r), mul_zero]

lemma ad_exists_simplex [∀ i, Nonempty (T i)] [Nonempty I] [Nonempty R] (G : Game I T S E R)
    {f : R → ((k : I) → T k) → ℝ} (hf : f ∈ flowBase G) :
    ∃ lam ∈ stdSimplex ℝ I, ∃ q ∈ feasibleStrategies G lam, routeFlow q = f := by
  obtain ⟨J, hJ0, hJs, -, hdec⟩ := ad_decomp G hf
  set n : ℝ := (Fintype.card I : ℝ) with hn'
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hD := G.D_pos
  have hsl : 0 ≤ (G.D - ∑ k, J k) / n := div_nonneg (by linarith) hn.le
  set lam : I → ℝ := fun i => (J i + (G.D - ∑ k, J k) / n) / G.D with hl
  have hlam : lam ∈ stdSimplex ℝ I := by
    refine ⟨fun i => div_nonneg (add_nonneg (hJ0 i) hsl) hD.le, ?_⟩
    simp only [hl, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [← hn']
    field_simp
    ring
  refine ⟨lam, hlam, hdec lam hlam.2 fun i => ?_⟩
  simp only [hl]; rw [div_mul_cancel₀ _ hD.ne']; linarith

lemma ad_deriv_nonneg {φ : ℝ → ℝ} {L δ : ℝ} (hφ : HasDerivAt φ L 0) (hδ : 0 < δ)
    (h : ∀ ε, 0 < ε → ε < δ → φ 0 ≤ φ ε) : 0 ≤ L := by
  have ht := hφ.tendsto_slope_zero_right
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  simp only [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 hε.1.le) (by linarith [h ε hε.1 hε.2])

lemma ad_sum_single [∀ i, Nonempty (T i)] (G : Game I T S E R) (q : (k : I) → T k → R → ℝ)
    (i : I) (a : T i → R → ℝ) :
    ∑ k, ∑ tk, typeProb G k tk * ∑ r, expCost G q k tk r * (Pi.single i a : (k : I) → T k → R → ℝ) k tk r =
      ∑ ti, typeProb G i ti * ∑ r, expCost G q i ti r * a ti r := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · simp

lemma ad_cost_le [∀ i, Nonempty (T i)] [Nonempty R] (G : Game I T S E R) {lam : I → ℝ}
    (hlam : lam ∈ stdSimplex ℝ I) {q : (k : I) → T k → R → ℝ} (hq : IsBWE G lam q)
    (hglob : ∀ lam' : I → ℝ, ∑ k, lam' k = 1 → ∀ q' ∈ feasibleStrategies G lam',
      potential G q ≤ potential G q')
    {i : I} (hi : 0 < lam i) (j : I) : popCost G q i ≤ popCost G q j := by
  classical
  by_cases hij : i = j
  · rw [hij]
  have hr : ∀ tj : T j, ∃ r, expCost G q j tj r =
      univ.inf' univ_nonempty (fun r => expCost G q j tj r) := fun tj => by
    obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_inf' univ_nonempty (fun r => expCost G q j tj r)
    exact ⟨r, hr.symm⟩
  choose rj hrj using hr
  set a1 : T i → R → ℝ := fun ti r => -(q i ti r / lam i) with ha1
  set a2 : T j → R → ℝ := fun tj r => if r = rj tj then G.D else 0 with ha2
  set v : (k : I) → T k → R → ℝ :=
    (Pi.single i a1 : (k : I) → T k → R → ℝ) + (Pi.single j a2 : (k : I) → T k → R → ℝ) with hv
  have hd := vg_hasDeriv G q v
  rw [vg_lin] at hd
  have hL : 0 ≤ ∑ k, ∑ tk, typeProb G k tk * ∑ r, expCost G q k tk r * v k tk r := by
    refine ad_deriv_nonneg hd hi fun ε hε hεi => ?_
    show potential G (q + (0:ℝ) • v) ≤ potential G (q + ε • v)
    rw [zero_smul, add_zero]
    refine hglob (lam + ε • pairDir j i) ?_ _ ⟨fun k tk => ?_, fun k tk r => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hlam.2, pairDir, Pi.sub_apply, Finset.sum_sub_distrib]
      simp
    · by_cases hki : k = i
      · subst hki
        have e := hq.1.1 k tk
        simp only [hv, ha1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne hij, Pi.zero_apply, add_zero, pairDir, Pi.sub_apply]
        simp only [Pi.single_eq_of_ne hij, Pi.single_eq_same, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.sum_div, e]
        field_simp
        ring
      · by_cases hkj : k = j
        · subst hkj
          have e := hq.1.1 k tk
          simp only [hv, ha2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
            Pi.single_eq_of_ne hki, Pi.zero_apply, zero_add, pairDir, Pi.sub_apply]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, e, Finset.sum_ite_eq',
            Finset.mem_univ, if_true, Pi.single_eq_same, Pi.single_eq_of_ne hki]
          ring
        · have e := hq.1.1 k tk
          simp only [hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hki,
            Pi.single_eq_of_ne hkj, Pi.zero_apply, add_zero, mul_zero, pairDir, Pi.sub_apply,
            sub_zero, e]
    · by_cases hki : k = i
      · subst hki
        have h0 := hq.1.2 k tk r
        simp only [hv, ha1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne hij, Pi.zero_apply, add_zero]
        have : ε * (q k tk r / lam k) ≤ q k tk r := by
          rw [mul_div_assoc', div_le_iff₀ hi]; nlinarith
        linarith
      · by_cases hkj : k = j
        · subst hkj
          have h0 := hq.1.2 k tk r
          simp only [hv, ha2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
            Pi.single_eq_of_ne hki, Pi.zero_apply, zero_add]
          have : 0 ≤ (if r = rj tk then G.D else 0) := by split_ifs <;> linarith [G.D_pos]
          nlinarith
        · simp only [hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hki,
            Pi.single_eq_of_ne hkj, Pi.zero_apply, add_zero, mul_zero]
          exact hq.1.2 k tk r
  have hsplit : ∀ k tk r, v k tk r = (Pi.single i a1 : (k : I) → T k → R → ℝ) k tk r +
      (Pi.single j a2 : (k : I) → T k → R → ℝ) k tk r := fun _ _ _ => rfl
  simp only [hsplit, mul_add, Finset.sum_add_distrib, ad_sum_single] at hL
  have p1 : ∑ ti, typeProb G i ti * ∑ r, expCost G q i ti r * a1 ti r = -(G.D * popCost G q i) := by
    unfold popCost
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ti _ => ?_
    have e := vg_bwe_sum G hq i ti
    have : ∑ r, expCost G q i ti r * a1 ti r = -(1 / lam i) * ∑ r, expCost G q i ti r * q i ti r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_; simp only [ha1]; ring
    rw [this, e]; field_simp
  have p2 : ∑ tj, typeProb G j tj * ∑ r, expCost G q j tj r * a2 tj r = G.D * popCost G q j := by
    unfold popCost
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun tj _ => ?_
    simp only [ha2, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hrj]; ring
  rw [p1, p2] at hL
  have h' : 0 ≤ G.D * (popCost G q j - popCost G q i) := by linarith
  have := (mul_nonneg_iff_of_pos_left G.D_pos).1 h'
  linarith

theorem ad_main [Nonempty I] [∀ i, Nonempty (T i)] [Nonempty R] (G : Game I T S E R) :
    ∀ lam ∈ stdSimplex ℝ I, ∀ q, IsBWE G lam q →
      (IsAdoptionEq G lam q ↔ lam ∈ sizeIndepSet G) := by
  intro lam hlam q hq
  constructor
  · intro hadopt
    refine ⟨hlam, routeFlow q, ⟨ad_routeFlow_mem G hlam.2 hq.1, fun g hg => ?_⟩,
      ad_impact_le G hlam.2 hq.1⟩
    obtain ⟨lam', hlam', q', hq', rfl⟩ := ad_exists_simplex G hg
    show potential G q ≤ potential G q'
    have hlow := vg_lower G hq hq'
    suffices 0 ≤ ∑ k, (lam' k - lam k) * popCost G q k by nlinarith [G.D_pos]
    set m := univ.inf' univ_nonempty (fun j => popCost G q j)
    have h1 : ∀ k, lam' k * m - lam k * m ≤ (lam' k - lam k) * popCost G q k := by
      intro k
      have hm : m ≤ popCost G q k := Finset.inf'_le _ (mem_univ k)
      rcases (hlam.1 k).lt_or_eq with hk | hk
      · rw [hadopt k hk]; exact le_of_eq (by ring)
      · rw [← hk]; nlinarith [mul_le_mul_of_nonneg_left hm (hlam'.1 k)]
    have h2 : ∑ k, (lam' k * m - lam k * m) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hlam'.2, hlam.2]; ring
    linarith [Finset.sum_le_sum fun k (_ : k ∈ univ) => h1 k]
  · rintro ⟨-, f, ⟨hfB, hfmin⟩, himp⟩
    obtain ⟨J, -, -, hJimp, hdec⟩ := ad_decomp G hfB
    obtain ⟨qd, hqd, rfl⟩ := hdec lam hlam.2 fun i => (hJimp i).trans (himp i)
    have hq_le : potential G q ≤ potential G qd := by
      have := vg_lower G hq hqd; simpa using this
    have hglob : ∀ lam' : I → ℝ, ∑ k, lam' k = 1 → ∀ q' ∈ feasibleStrategies G lam',
        potential G q ≤ potential G q' :=
      fun lam' h q' hq' => hq_le.trans (hfmin _ (ad_routeFlow_mem G h hq'))
    intro i hi
    exact le_antisymm (Finset.le_inf' _ _ fun j _ => ad_cost_le G hlam hq hglob hi j)
      (Finset.inf'_le _ (mem_univ i))

end BayesRouting.Adoption


namespace BayesRouting.Adoption

variable {I : Type} [Fintype I] [DecidableEq I] {T : I → Type} [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (T i)] {S E R : Type} [Fintype S] [Fintype E] [DecidableEq E] [Fintype R]

lemma ad_prim_cont (G : Game I T S E R) (s : S) (e : E) :
    Continuous (fun y => ∫ z in (0 : ℝ)..y, G.cost s e z) :=
  intervalIntegral.continuous_primitive (fun a b => (vg_cont G s e).intervalIntegrable a b) 0

lemma ad_pot_cont (G : Game I T S E R) : Continuous (potential G) := by
  unfold potential
  refine continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun e _ =>
    continuous_finsetSum _ fun t _ => continuous_const.mul ?_
  refine (ad_prim_cont G s e).comp ?_
  unfold edgeLoad
  refine continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun k _ => ?_
  fun_prop

lemma ad_exists_min [Nonempty R] (G : Game I T S E R) {lam : I → ℝ} (hlam : lam ∈ stdSimplex ℝ I) :
    ∃ q ∈ feasibleStrategies G lam, ∀ q' ∈ feasibleStrategies G lam, potential G q ≤ potential G q' := by
  have hcomp : IsCompact (feasibleStrategies G lam) := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have : feasibleStrategies G lam =
          (⋂ i, ⋂ ti, {q : (k : I) → T k → R → ℝ | ∑ r, q i ti r = lam i * G.D}) ∩
            ⋂ i, ⋂ ti, ⋂ r, {q : (k : I) → T k → R → ℝ | 0 ≤ q i ti r} := by
        ext q; simp [feasibleStrategies]
      rw [this]
      refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun ti => ?_)
        (isClosed_iInter fun i => isClosed_iInter fun ti => isClosed_iInter fun r => ?_)
      · exact isClosed_eq (by fun_prop) continuous_const
      · exact isClosed_le continuous_const (by fun_prop)
    · refine (Metric.isBounded_closedBall (x := 0) (r := G.D)).subset fun q hq => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      have hD := G.D_pos.le
      refine (pi_norm_le_iff_of_nonneg hD).2 fun i => (pi_norm_le_iff_of_nonneg hD).2 fun ti =>
        (pi_norm_le_iff_of_nonneg hD).2 fun r => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hq.2 i ti r)]
      have h1 : lam i ≤ 1 := hlam.2 ▸ Finset.single_le_sum (fun k _ => hlam.1 k) (mem_univ i)
      calc q i ti r ≤ ∑ r', q i ti r' := Finset.single_le_sum (fun r' _ => hq.2 i ti r') (mem_univ r)
        _ = lam i * G.D := hq.1 i ti
        _ ≤ G.D := by nlinarith [hlam.1 i]
  obtain ⟨q, hq, hmin⟩ := hcomp.exists_isMinOn (vg_nonempty G hlam.1) (ad_pot_cont G).continuousOn
  exact ⟨q, hq, fun q' hq' => hmin hq'⟩

lemma ad_eqPot_eq [Nonempty R] (G : Game I T S E R) {lam : I → ℝ} (hlam : lam ∈ stdSimplex ℝ I)
    {q : (k : I) → T k → R → ℝ} (hq : q ∈ feasibleStrategies G lam)
    (hmin : ∀ q' ∈ feasibleStrategies G lam, potential G q ≤ potential G q') :
    eqPotential G lam = potential G q :=
  le_antisymm (vg_le G hq) (le_csInf ((vg_nonempty G hlam.1).image _)
    (by rintro _ ⟨q', hq', rfl⟩; exact hmin q' hq'))

/-- Every `f ∈ ℱ†` has potential at most `Ψ(λ')` for every `λ'` in the simplex. -/
lemma ad_opt_le_eqPot [∀ i, Nonempty (T i)] [Nonempty R] (G : Game I T S E R)
    {f : R → ((k : I) → T k) → ℝ} (hf : f ∈ optFlowsUnconstrained G) {lam' : I → ℝ}
    (hlam' : lam' ∈ stdSimplex ℝ I) : flowPotential G f ≤ eqPotential G lam' :=
  le_csInf ((vg_nonempty G hlam'.1).image _) (by
    rintro _ ⟨q', hq', rfl⟩
    exact hf.2 _ (ad_routeFlow_mem G hlam'.2 hq'))

lemma ad_flowBase_convex [∀ i, Nonempty (T i)] (G : Game I T S E R) : Convex ℝ (flowBase G) := by
  intro f hf g hg a b ha hb hab
  refine ⟨fun r i ti ti' t t' => ?_, fun t => ?_, fun r t => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hf.1 r i ti ti' t t'
    have h2 := hg.1 r i ti ti' t t'
    linear_combination a * h1 + b * h2
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hf.2.1 t, hg.2.1 t]
    linear_combination G.D * hab
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hf.2.2 r t)) (mul_nonneg hb (hg.2.2 r t))

lemma ad_flowLoad_comb (G : Game I T S E R) (f g : R → ((k : I) → T k) → ℝ) (a b : ℝ) (e : E)
    (t : (k : I) → T k) :
    flowLoad G (a • f + b • g) e t = a * flowLoad G f e t + b * flowLoad G g e t := by
  simp only [flowLoad, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    Finset.mul_sum]

lemma ad_prim_strict (G : Game I T S E R) (s : S) (e : E) :
    StrictConvexOn ℝ Set.univ (fun y => ∫ z in (0 : ℝ)..y, G.cost s e z) := by
  apply StrictMono.strictConvexOn_univ_of_deriv (ad_prim_cont G s e)
  have heq : deriv (fun y => ∫ z in (0 : ℝ)..y, G.cost s e z) = G.cost s e :=
    funext fun x => ((vg_cont G s e).integral_hasStrictDerivAt 0 x).hasDerivAt.deriv
  rw [heq]
  exact G.cost_strictMono s e

lemma ad_flow_strict [∀ i, Nonempty (T i)] (G : Game I T S E R) (f g : R → ((k : I) → T k) → ℝ)
    (hne : flowLoad G f ≠ flowLoad G g) :
    flowPotential G ((1/2 : ℝ) • f + (1/2 : ℝ) • g) <
      (1/2 : ℝ) * flowPotential G f + (1/2 : ℝ) * flowPotential G g := by
  obtain ⟨e, t, hne⟩ : ∃ e t, flowLoad G f e t ≠ flowLoad G g e t := by
    by_contra! h
    exact hne (funext fun e => funext fun t => h e t)
  obtain ⟨s, hs⟩ : ∃ s, 0 < G.prior s t := by
    by_contra! h
    exact (not_lt_of_ge (Finset.sum_nonpos fun s _ => h s)) (G.prior_full_support t)
  have hab : (1/2 : ℝ) + 1/2 = 1 := by norm_num
  have hweak (s : S) (e : E) (t : (i : I) → T i) :
      G.prior s t * (∫ z in (0 : ℝ)..((1/2 : ℝ) * flowLoad G f e t + (1/2 : ℝ) * flowLoad G g e t),
        G.cost s e z) ≤
      (1/2 : ℝ) * (G.prior s t * ∫ z in (0 : ℝ)..flowLoad G f e t, G.cost s e z) +
      (1/2 : ℝ) * (G.prior s t * ∫ z in (0 : ℝ)..flowLoad G g e t, G.cost s e z) := by
    have h := mul_le_mul_of_nonneg_left
      ((ad_prim_strict G s e).convexOn.2 (Set.mem_univ (flowLoad G f e t))
        (Set.mem_univ (flowLoad G g e t)) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hab)
      (G.prior_nonneg s t)
    dsimp only [smul_eq_mul] at h
    nlinarith
  have hstrict :
      G.prior s t * (∫ z in (0 : ℝ)..((1/2 : ℝ) * flowLoad G f e t + (1/2 : ℝ) * flowLoad G g e t),
        G.cost s e z) <
      (1/2 : ℝ) * (G.prior s t * ∫ z in (0 : ℝ)..flowLoad G f e t, G.cost s e z) +
      (1/2 : ℝ) * (G.prior s t * ∫ z in (0 : ℝ)..flowLoad G g e t, G.cost s e z) := by
    have h := mul_lt_mul_of_pos_left
      ((ad_prim_strict G s e).2 (Set.mem_univ (flowLoad G f e t)) (Set.mem_univ (flowLoad G g e t))
        hne (by norm_num : (0:ℝ) < 1/2) (by norm_num) hab) hs
    dsimp only [smul_eq_mul] at h
    nlinarith
  simp only [flowPotential, ad_flowLoad_comb]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro s' _
    exact Finset.sum_le_sum fun e' _ => Finset.sum_le_sum fun t' _ => hweak s' e' t'
  · refine ⟨s, Finset.mem_univ _, Finset.sum_lt_sum ?_ ?_⟩
    · intro e' _
      exact Finset.sum_le_sum fun t' _ => hweak s e' t'
    · refine ⟨e, Finset.mem_univ _, Finset.sum_lt_sum ?_ ?_⟩
      · intro t' _
        exact hweak s e t'
      · exact ⟨t, Finset.mem_univ _, hstrict⟩

lemma ad_opt_load_unique [∀ i, Nonempty (T i)] (G : Game I T S E R)
    {f g : R → ((k : I) → T k) → ℝ} (hf : f ∈ optFlowsUnconstrained G)
    (hg : g ∈ optFlowsUnconstrained G) : flowLoad G f = flowLoad G g := by
  by_contra hne
  have hs := ad_flow_strict G f g hne
  have hmid := ad_flowBase_convex G hf.1 hg.1 (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) + 1/2 = 1)
  have h1 := hf.2 _ hmid
  have h2 := hf.2 g hg.1
  have h3 := hg.2 f hf.1
  linarith

/-- At a BWE `q` of `Γ(λ)` with `λ ∈ Λ†`, the route flow of `q` belongs to `ℱ†`. -/
lemma ad_bwe_opt [∀ i, Nonempty (T i)] [Nonempty I] [Nonempty R] (G : Game I T S E R)
    {lam : I → ℝ} (hlam : lam ∈ stdSimplex ℝ I) {q : (k : I) → T k → R → ℝ}
    (hq : IsBWE G lam q) (hL : lam ∈ sizeIndepSet G) :
    routeFlow q ∈ optFlowsUnconstrained G := by
  obtain ⟨-, f, ⟨hfB, hfmin⟩, himp⟩ := hL
  obtain ⟨J, -, -, hJimp, hdec⟩ := ad_decomp G hfB
  obtain ⟨qd, hqd, rfl⟩ := hdec lam hlam.2 fun i => (hJimp i).trans (himp i)
  have hq_le : potential G q ≤ potential G qd := by
    have := vg_lower G hq hqd; simpa using this
  refine ⟨ad_routeFlow_mem G hlam.2 hq.1, fun g hg => ?_⟩
  exact hq_le.trans (hfmin g hg)

theorem ad_prop5 [Nonempty I] [∀ i, Nonempty (T i)] [Nonempty R] (G : Game I T S E R) :
    Convex ℝ (sizeIndepSet G) ∧
    sizeIndepSet G =
      {lam | lam ∈ stdSimplex ℝ I ∧
        ∀ lam' ∈ stdSimplex ℝ I, eqPotential G lam ≤ eqPotential G lam'} ∧
    ∀ lam ∈ stdSimplex ℝ I, ∀ q, IsBWE G lam q →
      (lam ∈ sizeIndepSet G →
          ∀ f ∈ optFlowsUnconstrained G, edgeLoad G q = flowLoad G f) ∧
      ((∃ f ∈ optFlowsUnconstrained G, edgeLoad G q = flowLoad G f) →
          lam ∈ sizeIndepSet G) := by
  have hEq : sizeIndepSet G =
      {lam | lam ∈ stdSimplex ℝ I ∧
        ∀ lam' ∈ stdSimplex ℝ I, eqPotential G lam ≤ eqPotential G lam'} := by
    ext lam
    constructor
    · rintro ⟨hlam, f, hf, himp⟩
      refine ⟨hlam, fun lam' hlam' => ?_⟩
      obtain ⟨J, -, -, hJimp, hdec⟩ := ad_decomp G hf.1
      obtain ⟨qd, hqd, rfl⟩ := hdec lam hlam.2 fun i => (hJimp i).trans (himp i)
      exact (vg_le G hqd).trans (ad_opt_le_eqPot G hf hlam')
    · rintro ⟨hlam, hmin⟩
      obtain ⟨q, hq, hqmin⟩ := ad_exists_min G hlam
      have hΨ := ad_eqPot_eq G hlam hq hqmin
      refine ⟨hlam, routeFlow q, ⟨ad_routeFlow_mem G hlam.2 hq, fun g hg => ?_⟩,
        ad_impact_le G hlam.2 hq⟩
      obtain ⟨lam', hlam', q', hq', rfl⟩ := ad_exists_simplex G hg
      show potential G q ≤ potential G q'
      rw [← hΨ]
      exact (hmin lam' hlam').trans (vg_le G hq')
  refine ⟨?_, hEq, fun lam hlam q hq => ⟨fun hL f hf => ?_, fun ⟨f, hf, hload⟩ => ?_⟩⟩
  · rw [hEq]
    intro x hx y hy a b ha hb hab
    refine ⟨convex_stdSimplex ℝ I hx.1 hy.1 ha hb hab, fun lam' hlam' => ?_⟩
    have h := (vg_convex G).2 hx.1 hy.1 ha hb hab
    simp only [smul_eq_mul] at h
    have h1 := mul_le_mul_of_nonneg_left (hx.2 lam' hlam') ha
    have h2 := mul_le_mul_of_nonneg_left (hy.2 lam' hlam') hb
    have h3 : a * eqPotential G lam' + b * eqPotential G lam' = eqPotential G lam' := by
      rw [← add_mul, hab, one_mul]
    linarith
  · exact ad_opt_load_unique G (ad_bwe_opt G hlam hq hL) hf
  · have hpot : potential G q = flowPotential G f := by
      unfold potential flowPotential
      simp only [hload]
    refine ⟨hlam, routeFlow q, ⟨ad_routeFlow_mem G hlam.2 hq.1, fun g hg => ?_⟩,
      ad_impact_le G hlam.2 hq.1⟩
    show potential G q ≤ flowPotential G g
    rw [hpot]; exact hf.2 g hg

end BayesRouting.Adoption


namespace BayesRouting.Adoption

variable {I : Type} [Fintype I] [DecidableEq I] {T : I → Type} [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (T i)] {S E R : Type} [Fintype S] [Fintype E] [DecidableEq E] [Fintype R]

/-- A minimizer of `Φ` over `𝒬(λ)` is a BWE (one direction of Theorem 1). -/
lemma ad_bwe_of_min [∀ i, Nonempty (T i)] [Nonempty R] (G : Game I T S E R) {lam : I → ℝ}
    {q : (k : I) → T k → R → ℝ} (hq : q ∈ feasibleStrategies G lam)
    (hmin : ∀ q' ∈ feasibleStrategies G lam, potential G q ≤ potential G q') :
    IsBWE G lam q := by
  classical
  refine ⟨hq, fun i ti r hr r' => ?_⟩
  by_contra hlt
  push Not at hlt
  set a : T i → R → ℝ := fun ti' r'' =>
    if ti' = ti then (if r'' = r' then (1:ℝ) else 0) - (if r'' = r then (1:ℝ) else 0) else 0
    with ha
  set v : (k : I) → T k → R → ℝ := (Pi.single i a : (k : I) → T k → R → ℝ) with hv
  have hd := vg_hasDeriv G q v
  rw [vg_lin] at hd
  have hL : 0 ≤ ∑ k, ∑ tk, typeProb G k tk * ∑ r'', expCost G q k tk r'' * v k tk r'' := by
    refine ad_deriv_nonneg hd hr fun ε hε hεr => ?_
    show potential G (q + (0:ℝ) • v) ≤ potential G (q + ε • v)
    rw [zero_smul, add_zero]
    refine hmin _ ⟨fun k tk => ?_, fun k tk r'' => ?_⟩
    · by_cases hki : k = i
      · subst hki
        have e := hq.1 k tk
        simp only [hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Finset.sum_add_distrib, ← Finset.mul_sum, e, ha]
        split_ifs
        · simp [Finset.sum_sub_distrib]
        · simp
      · simp only [hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hki,
          Pi.zero_apply, mul_zero, add_zero]
        exact hq.1 k tk
    · by_cases hki : k = i
      · subst hki
        have h0 := hq.2 k tk r''
        simp only [hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, ha]
        by_cases htk : tk = ti
        · subst htk
          simp only [if_true]
          split_ifs <;> subst_vars <;> linarith
        · simp [htk]; exact h0
      · simp only [hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hki,
          Pi.zero_apply, mul_zero, add_zero]
        exact hq.2 k tk r''
  rw [hv, ad_sum_single] at hL
  have hval : ∑ ti', typeProb G i ti' * ∑ r'', expCost G q i ti' r'' * a ti' r'' =
      typeProb G i ti * (expCost G q i ti r' - expCost G q i ti r) := by
    rw [Finset.sum_eq_single ti]
    · simp only [ha, if_true, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ]
    · intro b _ hb; simp [ha, hb]
    · simp
  rw [hval] at hL
  have hp := vg_typeProb_pos G i ti
  nlinarith

theorem ad_prop2 [∀ i, Nonempty (T i)] [Nonempty R] (G : Game I T S E R) (lam : I → ℝ)
    (hlam : lam ∈ stdSimplex ℝ I) (f : R → ((i : I) → T i) → ℝ) (hf : f ∈ feasibleFlows G lam) :
    f ∈ eqFlows G lam ↔
      ∀ g ∈ feasibleFlows G lam, flowPotential G f ≤ flowPotential G g := by
  constructor
  · rintro ⟨q, hq, rfl⟩ g hg
    obtain ⟨J, -, -, hJimp, hdec⟩ := ad_decomp G hg.1
    obtain ⟨q', hq', rfl⟩ := hdec lam hlam.2 fun i => (hJimp i).trans (hg.2 i)
    show potential G q ≤ potential G q'
    have := vg_lower G hq hq'; simpa using this
  · intro hmin
    obtain ⟨J, -, -, hJimp, hdec⟩ := ad_decomp G hf.1
    obtain ⟨q, hq, rfl⟩ := hdec lam hlam.2 fun i => (hJimp i).trans (hf.2 i)
    refine ⟨q, ad_bwe_of_min G hq fun q' hq' => ?_, rfl⟩
    exact hmin _ ⟨ad_routeFlow_mem G hlam.2 hq', ad_impact_le G hlam.2 hq'⟩

end BayesRouting.Adoption

open BayesRouting.Adoption in
theorem solution {I : Type} [Fintype I] [DecidableEq I] {T : I → Type} [∀ i, Fintype (T i)]
    [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)] {S E R : Type} [Fintype S] [Fintype E]
    [DecidableEq E] [Fintype R] [Nonempty R]
    (G : Game I T S E R) (lam : I → ℝ) (hlam : lam ∈ stdSimplex ℝ I) :
    ∃ q, IsBWE G lam q := by
  obtain ⟨q, hq, hmin⟩ := ad_exists_min G hlam
  exact ⟨q, ad_bwe_of_min G hq hmin⟩
