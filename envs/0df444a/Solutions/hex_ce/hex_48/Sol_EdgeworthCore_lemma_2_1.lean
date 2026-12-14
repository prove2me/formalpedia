-- Prove2me | solution 1 for EdgeworthCore.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-13T23:31:50.828269+00:00
-- url     : https://prove2.me/submissions/60b4ac07-01d5-42ad-ac61-65dc19e8d295

import Mathlib
import Definitions.hex_c2.hex_cb.Def_EdgeworthCore_Model

open EdgeworthCore
open scoped BigOperators

private lemma orthant_convex (ℓ : ℕ) : Convex ℝ (orthant ℓ) := by
  intro x hx y hy a b ha hb _ a_idx
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx a_idx)) (mul_nonneg hb (hy a_idx))

private lemma smul_mem_orthant {ℓ : ℕ} {c : ℝ} {x : Bundle ℓ} (hc : 0 ≤ c) (hx : x ∈ orthant ℓ) :
    c • x ∈ orthant ℓ := by
  intro a
  simp only [PiLp.smul_apply, smul_eq_mul]
  exact mul_nonneg hc (hx a)

private lemma add_mem_orthant {ℓ : ℕ} {x y : Bundle ℓ} (hx : x ∈ orthant ℓ) (hy : y ∈ orthant ℓ) :
    x + y ∈ orthant ℓ := by
  intro a
  simp only [PiLp.add_apply]
  exact add_nonneg (hx a) (hy a)

private lemma sum_mem_orthant {ι : Type*} {ℓ : ℕ} (s : Finset ι) (f : ι → Bundle ℓ)
    (hf : ∀ i ∈ s, f i ∈ orthant ℓ) : (∑ i ∈ s, f i) ∈ orthant ℓ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a
    simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_orthant (hf i (Finset.mem_insert_self i s))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem solution {h ℓ : ℕ} (E : Economy (Fin h) ℓ)
    (hmono : ∀ t, StrictlyMonotone (E.u t))
    (hcont : ∀ t, ContinuousOn (E.u t) (orthant ℓ))
    (hconc : ∀ t, StrictConcaveOn ℝ (orthant ℓ) (E.u t))
    (n : ℕ) (X : Fin n × Fin h → Bundle ℓ) (hX : InKappaCore (replica E n) h X) :
    EqualTreatment X := by
  classical
  by_contra hneq
  unfold EqualTreatment at hneq
  push Not at hneq
  rcases hneq with ⟨t₀, i₁, i₂, hne⟩
  have hi_ne : i₁ ≠ i₂ := fun heq => hne (by rw [heq])
  have hn_pos : 0 < n := Fin.pos i₁
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ge_two : 2 ≤ n := by
    have hcard : ({i₁, i₂} : Finset (Fin n)).card = 2 := Finset.card_pair hi_ne
    have hle : ({i₁, i₂} : Finset (Fin n)).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    simpa [hcard] using hle
  -- Choose the worst-off consumer jstar t for each type t
  have hex_min : ∀ t : Fin h, ∃ j : Fin n, ∀ i : Fin n, E.u t (X (j, t)) ≤ E.u t (X (i, t)) := by
    intro t
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
      (fun i : Fin n => E.u t (X (i, t))) ⟨i₁, Finset.mem_univ i₁⟩
    exact ⟨j, fun i => hj i (Finset.mem_univ i)⟩
  choose jstar hjstar using hex_min
  -- Average bundle per type
  let xhat : Fin h → Bundle ℓ := fun t => ((n : ℝ)⁻¹) • ∑ i : Fin n, X (i, t)
  have hX_mem : ∀ c : Fin n × Fin h, X c ∈ orthant ℓ := hX.1.1
  have hxhat_mem : ∀ t : Fin h, xhat t ∈ orthant ℓ := fun t =>
    smul_mem_orthant (inv_nonneg.mpr hn_real_pos.le)
      (sum_mem_orthant Finset.univ _ (fun i _ => hX_mem (i, t)))
  have hxhat_sum : ∑ t : Fin h, xhat t = ∑ t : Fin h, E.ω t := by
    have hsumX : ∑ c : Fin n × Fin h, X c = ∑ c : Fin n × Fin h, (replica E n).ω c := hX.1.2
    have h1 : ∑ t : Fin h, ∑ i : Fin n, X (i, t) = ∑ c : Fin n × Fin h, X c := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h2 : ∑ c : Fin n × Fin h, (replica E n).ω c = (n : ℝ) • ∑ t : Fin h, E.ω t := by
      rw [Fintype.sum_prod_type]
      simp only [replica, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ]
    have h3 : ∑ t : Fin h, xhat t = ((n : ℝ)⁻¹) • ∑ t : Fin h, ∑ i : Fin n, X (i, t) := by
      simp only [xhat, Finset.smul_sum]
    rw [h3, h1, hsumX, h2, inv_smul_smul₀ hn_real_pos.ne']
  -- Weak utility improvement for every type t
  have hxhat_le : ∀ t : Fin h, E.u t (X (jstar t, t)) ≤ E.u t (xhat t) := by
    intro t
    have hconc_t : ConcaveOn ℝ (orthant ℓ) (E.u t) := (hconc t).concaveOn
    have hsum_w : ∑ _i : Fin n, (n : ℝ)⁻¹ = 1 := by
      simp [hn_real_pos.ne']
    have hcomb : ∑ i : Fin n, ((n : ℝ)⁻¹) • X (i, t) = xhat t := by
      simp only [xhat, Finset.smul_sum]
    have hjen := hconc_t.le_map_sum (t := Finset.univ) (w := fun _ : Fin n => (n : ℝ)⁻¹)
      (p := fun i : Fin n => X (i, t))
      (fun _ _ => inv_nonneg.mpr hn_real_pos.le) hsum_w (fun i _ => hX_mem (i, t))
    rw [hcomb] at hjen
    have hmin_le : E.u t (X (jstar t, t)) ≤ ∑ i : Fin n, (n : ℝ)⁻¹ * E.u t (X (i, t)) := by
      calc E.u t (X (jstar t, t))
          = (∑ _i : Fin n, (n : ℝ)⁻¹) * E.u t (X (jstar t, t)) := by rw [hsum_w, one_mul]
        _ = ∑ _i : Fin n, (n : ℝ)⁻¹ * E.u t (X (jstar t, t)) := by rw [Finset.sum_mul]
        _ ≤ ∑ i : Fin n, (n : ℝ)⁻¹ * E.u t (X (i, t)) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hjstar t i) (inv_nonneg.mpr hn_real_pos.le)
    simpa [smul_eq_mul] using hmin_le.trans hjen
  -- Strict utility improvement for type t₀
  have hxhat_lt : E.u t₀ (X (jstar t₀, t₀)) < E.u t₀ (xhat t₀) := by
    let m : Bundle ℓ := (1 / 2 : ℝ) • X (i₁, t₀) + (1 / 2 : ℝ) • X (i₂, t₀)
    have hm_mem : m ∈ orthant ℓ :=
      orthant_convex ℓ (hX_mem (i₁, t₀)) (hX_mem (i₂, t₀)) (by norm_num) (by norm_num) (by norm_num)
    have hm_lt : (1 / 2 : ℝ) * E.u t₀ (X (i₁, t₀)) + (1 / 2 : ℝ) * E.u t₀ (X (i₂, t₀)) <
        E.u t₀ m := by
      simpa [smul_eq_mul, m] using (hconc t₀).2 (hX_mem (i₁, t₀)) (hX_mem (i₂, t₀)) hne
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have havg_lt : ∑ i : Fin n, (n : ℝ)⁻¹ * E.u t₀ (X (i, t₀)) < E.u t₀ (xhat t₀) := by
      let pair : Finset (Fin n) := {i₁, i₂}
      let s : Finset (Fin n) := Finset.univ \ pair
      have hdisj : Disjoint pair s := Finset.disjoint_sdiff
      have hunion : pair ∪ s = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hpair_card : pair.card = 2 := Finset.card_pair hi_ne
      have hs_card : s.card = n - 2 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hpair_card]
      have hsum_pair : ∑ i ∈ pair, X (i, t₀) = X (i₁, t₀) + X (i₂, t₀) := by
        simp [pair, hi_ne]
      have hsum_u_pair : ∑ i ∈ pair, E.u t₀ (X (i, t₀)) =
          E.u t₀ (X (i₁, t₀)) + E.u t₀ (X (i₂, t₀)) := by
        simp [pair, hi_ne]
      by_cases hn2 : n = 2
      · have hs_empty : s = ∅ := Finset.card_eq_zero.mp (by omega)
        have hpair_univ : pair = Finset.univ := by rw [← hunion, hs_empty, Finset.union_empty]
        have hn2_r : (n : ℝ) = 2 := by exact_mod_cast hn2
        have hxhat_eq_m : xhat t₀ = m := by
          simp only [xhat, m, ← hpair_univ, hsum_pair, hn2_r, smul_add, one_div]
        rw [hxhat_eq_m, ← hpair_univ, ← Finset.mul_sum, hsum_u_pair, hn2_r]
        simpa [one_div, mul_add] using hm_lt
      · have hn_gt2 : 2 < n := by omega
        have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
          have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast hn_gt2
          linarith
        let rest : Bundle ℓ := ((n : ℝ) - 2)⁻¹ • ∑ i ∈ s, X (i, t₀)
        have hrest_mem : rest ∈ orthant ℓ :=
          smul_mem_orthant (inv_nonneg.mpr hn2_pos.le)
            (sum_mem_orthant s _ (fun i _ => hX_mem (i, t₀)))
        have hxhat_split : xhat t₀ = (2 / (n : ℝ)) • m + (((n : ℝ) - 2) / (n : ℝ)) • rest := by
          have hsum_split : ∑ i : Fin n, X (i, t₀) = (∑ i ∈ pair, X (i, t₀)) + ∑ i ∈ s, X (i, t₀) := by
            rw [← Finset.sum_union hdisj, hunion]
          have h2m : (2 / (n : ℝ)) • m = (n : ℝ)⁻¹ • (X (i₁, t₀) + X (i₂, t₀)) := by
            simp only [m, smul_add, smul_smul]
            congr 1 <;> field_simp
          have hrest_term : (((n : ℝ) - 2) / (n : ℝ)) • rest = (n : ℝ)⁻¹ • ∑ i ∈ s, X (i, t₀) := by
            simp only [rest, smul_smul]
            congr 1
            field_simp [hn2_pos.ne', hn_real_pos.ne']
          rw [h2m, hrest_term, ← smul_add, ← hsum_pair, ← hsum_split]
        have hconc_split := (hconc t₀).concaveOn.2 hm_mem hrest_mem
          (div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hn_real_pos.le)
          (div_nonneg hn2_pos.le hn_real_pos.le)
          (by field_simp [hn_real_pos.ne']; ring)
        rw [← hxhat_split] at hconc_split
        have hs_sum_w : ∑ _i ∈ s, ((n : ℝ) - 2)⁻¹ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, hs_card]
          have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
            rw [Nat.cast_sub hn_ge_two]; norm_num
          rw [hcast, mul_inv_cancel₀ hn2_pos.ne']
        have hrest_u : ((n : ℝ) - 2)⁻¹ * ∑ i ∈ s, E.u t₀ (X (i, t₀)) ≤ E.u t₀ rest := by
          have hjen := (hconc t₀).concaveOn.le_map_sum (t := s)
            (w := fun _ : Fin n => ((n : ℝ) - 2)⁻¹) (p := fun i : Fin n => X (i, t₀))
            (fun _ _ => inv_nonneg.mpr hn2_pos.le) hs_sum_w (fun i _ => hX_mem (i, t₀))
          have hcomb : ∑ i ∈ s, ((n : ℝ) - 2)⁻¹ • X (i, t₀) = rest := by
            simp only [rest, Finset.smul_sum]
          rw [hcomb] at hjen
          simpa [smul_eq_mul, Finset.mul_sum] using hjen
        have hsum_u_split : ∑ i : Fin n, (n : ℝ)⁻¹ * E.u t₀ (X (i, t₀)) =
            (2 / (n : ℝ)) * ((1 / 2 : ℝ) * E.u t₀ (X (i₁, t₀)) +
              (1 / 2 : ℝ) * E.u t₀ (X (i₂, t₀))) +
            (((n : ℝ) - 2) / (n : ℝ)) * (((n : ℝ) - 2)⁻¹ * ∑ i ∈ s, E.u t₀ (X (i, t₀))) := by
          rw [← hunion, Finset.sum_union hdisj, ← Finset.mul_sum, ← Finset.mul_sum, hsum_u_pair]
          field_simp [hn2_pos.ne', hn_real_pos.ne']
        rw [hsum_u_split]
        have h1 : (2 / (n : ℝ)) * ((1 / 2 : ℝ) * E.u t₀ (X (i₁, t₀)) +
            (1 / 2 : ℝ) * E.u t₀ (X (i₂, t₀))) < (2 / (n : ℝ)) * E.u t₀ m :=
          mul_lt_mul_of_pos_left hm_lt (div_pos (by norm_num) hn_real_pos)
        have h2 : (((n : ℝ) - 2) / (n : ℝ)) * (((n : ℝ) - 2)⁻¹ * ∑ i ∈ s, E.u t₀ (X (i, t₀))) ≤
            (((n : ℝ) - 2) / (n : ℝ)) * E.u t₀ rest :=
          mul_le_mul_of_nonneg_left hrest_u (div_nonneg hn2_pos.le hn_real_pos.le)
        have h3 : (2 / (n : ℝ)) * E.u t₀ m + (((n : ℝ) - 2) / (n : ℝ)) * E.u t₀ rest ≤
            E.u t₀ (xhat t₀) := by
          simpa [smul_eq_mul] using hconc_split
        linarith
    have hsum_w : ∑ _i : Fin n, (n : ℝ)⁻¹ = 1 := by simp [hn_real_pos.ne']
    have hmin_le : E.u t₀ (X (jstar t₀, t₀)) ≤ ∑ i : Fin n, (n : ℝ)⁻¹ * E.u t₀ (X (i, t₀)) := by
      calc E.u t₀ (X (jstar t₀, t₀))
          = (∑ _i : Fin n, (n : ℝ)⁻¹) * E.u t₀ (X (jstar t₀, t₀)) := by rw [hsum_w, one_mul]
        _ = ∑ _i : Fin n, (n : ℝ)⁻¹ * E.u t₀ (X (jstar t₀, t₀)) := by rw [Finset.sum_mul]
        _ ≤ ∑ i : Fin n, (n : ℝ)⁻¹ * E.u t₀ (X (i, t₀)) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hjstar t₀ i) (inv_nonneg.mpr hn_real_pos.le)
    exact lt_of_le_of_lt hmin_le havg_lt
  -- xhat t₀ ≠ 0 because X (i₁, t₀) ≠ X (i₂, t₀) and both lie in the nonnegative orthant
  have hxhat_ne_zero : xhat t₀ ≠ 0 := by
    intro hzero
    have hcoord_zero : ∀ i : Fin n, ∀ a : Fin ℓ, X (i, t₀) a = 0 := by
      intro i a
      have hsum0 : ∑ k : Fin n, X (k, t₀) a = 0 := by
        have hza : xhat t₀ a = 0 := by rw [hzero]; simp
        simp only [xhat, PiLp.smul_apply, smul_eq_mul] at hza
        have hsum_of : (∑ k : Fin n, X (k, t₀)) a = 0 :=
          (mul_eq_zero.mp hza).resolve_left (inv_ne_zero hn_real_pos.ne')
        simpa using hsum_of
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hX_mem (k, t₀) a)).mp hsum0 i
        (Finset.mem_univ i)
    apply hne
    ext a
    rw [hcoord_zero i₁ a, hcoord_zero i₂ a]
  -- Construct strictly improving S-allocation y : Fin h → Bundle ℓ
  have hy_exists : ∃ y : Fin h → Bundle ℓ, (∀ t, y t ∈ orthant ℓ) ∧
      (∑ t : Fin h, y t = ∑ t : Fin h, E.ω t) ∧
      (∀ t : Fin h, E.u t (X (jstar t, t)) < E.u t (y t)) := by
    by_cases hh1 : h = 1
    · refine ⟨xhat, hxhat_mem, hxhat_sum, fun t => ?_⟩
      have ht : t = t₀ := by
        ext
        omega
      rw [ht]
      exact hxhat_lt
    · have hh_gt1 : 1 < h := by
        have hh_pos : 0 < h := Fin.pos t₀
        omega
      have hh1_pos : (0 : ℝ) < (h : ℝ) - 1 := by
        have : (1 : ℝ) < (h : ℝ) := by exact_mod_cast hh_gt1
        linarith
      -- Find θ ∈ (0, 1) with E.u t₀ (X (jstar t₀, t₀)) < E.u t₀ ((1 - θ) • xhat t₀)
      let g : ℝ → Bundle ℓ := fun θ => (1 - θ) • xhat t₀
      have hg_cont : Continuous g := (continuous_const.sub continuous_id).smul continuous_const
      have hg_mem : ∀ θ ∈ Set.Icc (0 : ℝ) 1, g θ ∈ orthant ℓ := fun θ hθ =>
        smul_mem_orthant (by linarith [hθ.2]) (hxhat_mem t₀)
      have hcomp_cont : ContinuousOn (fun θ => E.u t₀ (g θ)) (Set.Icc (0 : ℝ) 1) :=
        (hcont t₀).comp hg_cont.continuousOn hg_mem
      have hnhds : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Icc (0 : ℝ) 1),
          E.u t₀ (X (jstar t₀, t₀)) < E.u t₀ (g θ) := by
        have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
        have hcont0 : ContinuousWithinAt (fun θ => E.u t₀ (g θ)) (Set.Icc (0 : ℝ) 1) 0 :=
          hcomp_cont 0 h0
        have hval0 : E.u t₀ (X (jstar t₀, t₀)) < E.u t₀ (g 0) := by
          simpa [g] using hxhat_lt
        exact hcont0.eventually (Ioi_mem_nhds hval0)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
      rcases hnhds with ⟨δ, hδ_pos, hδ⟩
      let θ : ℝ := min (δ / 2) (1 / 2)
      have hθ_pos : 0 < θ := lt_min (half_pos hδ_pos) (by norm_num)
      have hθ_lt_one : θ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ_pos.le, hθ_lt_one.le⟩
      have hθ_dist : dist θ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
      have hθ_lt : E.u t₀ (X (jstar t₀, t₀)) < E.u t₀ ((1 - θ) • xhat t₀) :=
        hδ hθ_dist hθ_mem
      let y : Fin h → Bundle ℓ := fun t =>
        if t = t₀ then (1 - θ) • xhat t₀ else xhat t + (θ / ((h : ℝ) - 1)) • xhat t₀
      refine ⟨y, ?_, ?_, ?_⟩
      · intro t
        by_cases ht : t = t₀
        · simp only [y, ht, ↓reduceIte]
          exact smul_mem_orthant (by linarith) (hxhat_mem t₀)
        · simp only [y, ht, ↓reduceIte]
          exact add_mem_orthant (hxhat_mem t)
            (smul_mem_orthant (div_nonneg hθ_pos.le hh1_pos.le) (hxhat_mem t₀))
      · have hsum_y : ∑ t : Fin h, y t = ∑ t : Fin h, xhat t := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀),
            ← Finset.add_sum_erase _ xhat (Finset.mem_univ t₀)]
          have herase : ∑ t ∈ Finset.univ.erase t₀, y t =
              (∑ t ∈ Finset.univ.erase t₀, xhat t) + θ • xhat t₀ := by
            have hcongr : ∑ t ∈ Finset.univ.erase t₀, y t =
                ∑ t ∈ Finset.univ.erase t₀, (xhat t + (θ / ((h : ℝ) - 1)) • xhat t₀) := by
              refine Finset.sum_congr rfl fun t ht => ?_
              simp [y, Finset.ne_of_mem_erase ht]
            rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem
              (Finset.mem_univ t₀), Finset.card_univ, Fintype.card_fin,
              ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
            congr 2
            have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
              rw [Nat.cast_sub (Nat.one_le_of_lt hh_gt1)]; norm_num
            rw [hcast]
            field_simp [hh1_pos.ne']
          rw [herase]
          simp only [y, ↓reduceIte]
          have h1 : (1 - θ) • xhat t₀ + θ • xhat t₀ = xhat t₀ := by
            rw [← add_smul, sub_add_cancel, one_smul]
          calc (1 - θ) • xhat t₀ + ((∑ t ∈ Finset.univ.erase t₀, xhat t) + θ • xhat t₀)
              = ((1 - θ) • xhat t₀ + θ • xhat t₀) + ∑ t ∈ Finset.univ.erase t₀, xhat t := by abel
            _ = xhat t₀ + ∑ t ∈ Finset.univ.erase t₀, xhat t := by rw [h1]
        rw [hsum_y, hxhat_sum]
      · intro t
        by_cases ht : t = t₀
        · subst ht
          simpa [y] using hθ_lt
        · simp only [y, ht, ↓reduceIte]
          have hpos_coef : 0 < θ / ((h : ℝ) - 1) := div_pos hθ_pos hh1_pos
          have hle_coord : ∀ a : Fin ℓ,
              xhat t a ≤ (xhat t + (θ / ((h : ℝ) - 1)) • xhat t₀) a := by
            intro a
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linarith [mul_nonneg hpos_coef.le (hxhat_mem t₀ a)]
          have hne_y : xhat t ≠ xhat t + (θ / ((h : ℝ) - 1)) • xhat t₀ := by
            intro heq
            have hsmul0 : (θ / ((h : ℝ) - 1)) • xhat t₀ = 0 := by
              have := sub_eq_zero.mpr heq.symm
              simpa using this
            exact hxhat_ne_zero ((smul_eq_zero.mp hsmul0).resolve_left hpos_coef.ne')
          have hstrict := hmono t (xhat t) (hxhat_mem t)
            (xhat t + (θ / ((h : ℝ) - 1)) • xhat t₀)
            (add_mem_orthant (hxhat_mem t) (smul_mem_orthant hpos_coef.le (hxhat_mem t₀)))
            hle_coord hne_y
          exact lt_of_le_of_lt (hxhat_le t) hstrict
  rcases hy_exists with ⟨y, hy_mem, hy_sum, hy_lt⟩
  -- Build the blocking coalition S = {(jstar t, t) | t ∈ Fin h}
  let f : Fin h → Fin n × Fin h := fun t => (jstar t, t)
  have hf_inj : Function.Injective f := fun t₁ t₂ h => congrArg Prod.snd h
  let S : Finset (Fin n × Fin h) := Finset.univ.image f
  have hS_card : S.card ≤ h := by
    calc S.card ≤ (Finset.univ : Finset (Fin h)).card := Finset.card_image_le
      _ = h := by simp
  have hS_nonempty : S.Nonempty := ⟨f t₀, Finset.mem_image_of_mem f (Finset.mem_univ t₀)⟩
  have hS_alloc : IsSAllocation (replica E n) S (fun c => y c.2) := by
    refine ⟨fun c _ => hy_mem c.2, ?_⟩
    rw [Finset.sum_image (fun a _ b _ hab => hf_inj hab),
      Finset.sum_image (fun a _ b _ hab => hf_inj hab)]
    simpa [f, replica] using hy_sum
  have hS_imp : ∀ c ∈ S, (replica E n).u c (X c) < (replica E n).u c (y c.2) := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨t, _, rfl⟩
    exact hy_lt t
  exact hX.2 S hS_card ⟨hS_nonempty, fun c => y c.2, hS_alloc, hS_imp⟩
