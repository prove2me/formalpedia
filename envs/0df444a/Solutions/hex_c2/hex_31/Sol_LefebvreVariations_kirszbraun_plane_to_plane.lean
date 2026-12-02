-- Prove2me | solution 1 for LefebvreVariations.kirszbraun_plane_to_plane
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T17:45:38.313424+00:00
-- url     : https://prove2.me/submissions/d658da1d-1e8b-4e09-b04d-ef3a9a5ca396

import Mathlib

set_option autoImplicit false

section KirszbraunHelpers

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma continuous_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (F : ι → E2 → ℝ) (hF : ∀ a ∈ s, Continuous (F a)) :
    Continuous (fun y => s.sup' hs (fun a => F a y)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hF a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    simp only [Finset.sup'_cons hs]
    exact (hF a (Finset.mem_cons_self _ _)).sup (ih fun b hb => hF b (Finset.mem_cons_of_mem hb))

private lemma kirszbraun_finite (s : Finset E2) (hs : s.Nonempty) (g : E2 → E2)
    (hg : ∀ a ∈ s, ∀ b ∈ s, ‖g a - g b‖ ≤ ‖a - b‖) (x0 : E2) :
    ∃ y0 : E2, ∀ a ∈ s, ‖y0 - g a‖ ≤ ‖x0 - a‖ := by
  classical
  by_cases hx0 : x0 ∈ s
  · exact ⟨g x0, fun a ha => hg x0 hx0 a ha⟩
  have hpos : ∀ a ∈ s, 0 < ‖x0 - a‖ := fun a ha => norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hx0 (h ▸ ha)))
  let φ : E2 → ℝ := fun y => s.sup' hs (fun a => ‖y - g a‖ / ‖x0 - a‖)
  have hφ_cont : Continuous φ := continuous_finset_sup' s hs _ fun a _ =>
    ((continuous_id.sub continuous_const).norm).div_const _
  have ⟨a0, ha0⟩ := hs
  set R : ℝ := ‖g a0‖ + (φ 0 + 1) * ‖x0 - a0‖
  have hR_pos : 0 < R := by
    have hφ0 : 0 ≤ φ 0 := le_trans (by positivity) (Finset.le_sup' (fun a => ‖(0 : E2) - g a‖ / ‖x0 - a‖) ha0)
    have := hpos a0 ha0; positivity
  obtain ⟨y0, _, hy0_ball⟩ := (isCompact_closedBall (0 : E2) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hφ_cont.continuousOn
  have hy0_min : ∀ y : E2, φ y0 ≤ φ y := fun y => by
    by_cases hy : y ∈ Metric.closedBall (0 : E2) R
    · exact hy0_ball hy
    · have hyn : R < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      have h1 : φ 0 < ‖y - g a0‖ / ‖x0 - a0‖ := by
        rw [lt_div_iff₀ (hpos a0 ha0)]
        have htri : ‖y‖ - ‖g a0‖ ≤ ‖y - g a0‖ := norm_sub_norm_le y (g a0)
        have : 0 < ‖x0 - a0‖ := hpos a0 ha0
        nlinarith
      have h2 : φ y0 ≤ φ 0 := hy0_ball (Metric.mem_closedBall_self hR_pos.le)
      have h3 : ‖y - g a0‖ / ‖x0 - a0‖ ≤ φ y := Finset.le_sup' (fun a => ‖y - g a‖ / ‖x0 - a‖) ha0
      linarith
  set lam : ℝ := φ y0
  have hlam_le : lam ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hlam_pos : 0 < lam := by linarith
    set I : Finset E2 := s.filter (fun a => ‖y0 - g a‖ / ‖x0 - a‖ = lam)
    have hIne : I.Nonempty := by
      obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_sup' hs (fun a => ‖y0 - g a‖ / ‖x0 - a‖)
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, heq.symm⟩⟩
    set C : Set E2 := convexHull ℝ (g '' (I : Set E2))
    have hC_ne : C.Nonempty := by obtain ⟨a, ha⟩ := hIne; exact ⟨g a, subset_convexHull ℝ _ ⟨a, ha, rfl⟩⟩
    have hC_comp : IsCompact C := (I.finite_toSet.image g).isCompact_convexHull ℝ
    have hy0_in_C : y0 ∈ C := by
      by_contra hnot
      obtain ⟨p, hpC, hp_inf⟩ := exists_norm_eq_iInf_of_complete_convex hC_ne hC_comp.isComplete (convex_convexHull ℝ _) y0
      have hinner : ∀ w ∈ C, inner ℝ (y0 - p) (w - p) ≤ 0 :=
        (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ _) hpC).mp hp_inf
      set v : E2 := p - y0
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hnot (h ▸ hpC))
      have hv_inner : ∀ a ∈ I, ‖v‖ ^ 2 ≤ inner ℝ (g a - y0) v := fun a ha => by
        have hgaC : g a ∈ C := subset_convexHull ℝ _ ⟨a, ha, rfl⟩
        have h1 := hinner (g a) hgaC
        have h2 : g a - y0 = (g a - p) + v := by dsimp [v]; abel
        rw [h2, inner_add_left, real_inner_self_eq_norm_sq]
        have h3 : inner ℝ (g a - p) v = - inner ℝ (y0 - p) (g a - p) := by
          rw [real_inner_comm]; dsimp [v]; rw [show p - y0 = -(y0 - p) by abel, inner_neg_left]
        linarith
      set J : Finset E2 := s \ I
      have ht_ex : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ a ∈ J, t * ‖v‖ < lam * ‖x0 - a‖ - ‖y0 - g a‖ := by
        by_cases hJ : J.Nonempty
        · set δ : ℝ := J.inf' hJ (fun a => (lam * ‖x0 - a‖ - ‖y0 - g a‖) / (2 * ‖v‖))
          have hδ_pos : 0 < δ := by
            rw [Finset.lt_inf'_iff]; intro a ha
            have ha_s : a ∈ s := (Finset.mem_sdiff.mp ha).1
            have ha_nI : a ∉ I := (Finset.mem_sdiff.mp ha).2
            have hle : ‖y0 - g a‖ / ‖x0 - a‖ ≤ lam := Finset.le_sup' (fun b => ‖y0 - g b‖ / ‖x0 - b‖) ha_s
            have hne : ‖y0 - g a‖ / ‖x0 - a‖ ≠ lam := fun h => ha_nI (Finset.mem_filter.mpr ⟨ha_s, h⟩)
            have hlt : ‖y0 - g a‖ < lam * ‖x0 - a‖ := (div_lt_iff₀ (hpos a ha_s)).mp (lt_of_le_of_ne hle hne)
            exact div_pos (by linarith) (by positivity)
          refine ⟨min (1 / 2) δ, lt_min (by norm_num) hδ_pos, lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun a ha => ?_⟩
          have h1 : min (1 / 2) δ ≤ (lam * ‖x0 - a‖ - ‖y0 - g a‖) / (2 * ‖v‖) :=
            (min_le_right _ _).trans (Finset.inf'_le _ ha)
          have h2 : min (1 / 2) δ * (2 * ‖v‖) ≤ lam * ‖x0 - a‖ - ‖y0 - g a‖ := (le_div_iff₀ (by positivity)).mp h1
          have hm_pos : 0 < min (1 / 2) δ := lt_min (by norm_num) hδ_pos
          nlinarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hJ
          exact ⟨1 / 2, by norm_num, by norm_num, fun a ha => by rw [hJ] at ha; exact (Finset.notMem_empty a ha).elim⟩
      obtain ⟨t, ht0, ht1, htJ⟩ := ht_ex
      have hlt_all : ∀ a ∈ s, ‖(y0 + t • v) - g a‖ / ‖x0 - a‖ < lam := fun a ha => by
        rw [div_lt_iff₀ (hpos a ha)]
        by_cases haI : a ∈ I
        · have heq : ‖y0 - g a‖ = lam * ‖x0 - a‖ := (div_eq_iff (hpos a ha).ne').mp (Finset.mem_filter.mp haI).2
          have hsq : ‖(y0 + t • v) - g a‖ ^ 2 < (lam * ‖x0 - a‖) ^ 2 := by
            rw [show (y0 + t • v) - g a = (y0 - g a) + t • v by abel, norm_add_sq_real, norm_smul,
              Real.norm_of_nonneg ht0.le, inner_smul_right,
              show inner ℝ (y0 - g a) v = - inner ℝ (g a - y0) v by rw [← inner_neg_left, neg_sub], heq]
            have hi := mul_le_mul_of_nonneg_left (hv_inner a haI) (by positivity : (0 : ℝ) ≤ 2 * t)
            have hvt : t ^ 2 * ‖v‖ ^ 2 < 2 * t * ‖v‖ ^ 2 := mul_lt_mul_of_pos_right (by nlinarith) (sq_pos_of_pos hv_pos)
            nlinarith
          nlinarith [norm_nonneg ((y0 + t • v) - g a), mul_nonneg hlam_pos.le (hpos a ha).le]
        · have haJ : a ∈ J := Finset.mem_sdiff.mpr ⟨ha, haI⟩
          have htri : ‖(y0 + t • v) - g a‖ ≤ ‖y0 - g a‖ + t * ‖v‖ := by
            rw [show (y0 + t • v) - g a = (y0 - g a) + t • v by abel]
            calc ‖(y0 - g a) + t • v‖ ≤ ‖y0 - g a‖ + ‖t • v‖ := norm_add_le _ _
              _ = ‖y0 - g a‖ + t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
          linarith [htJ a haJ]
      have hφ_lt : φ (y0 + t • v) < lam := (Finset.sup'_lt_iff hs).mpr hlt_all
      linarith [hy0_min (y0 + t • v)]
    obtain ⟨ι, hfin, w, z, hw_nn, hw_sum, hz_mem, hz_eq⟩ := mem_convexHull_iff_exists_fintype.mp hy0_in_C
    let : Fintype ι := hfin
    choose a haI hga using fun i : ι => hz_mem i
    have has : ∀ i : ι, a i ∈ s := fun i => (Finset.mem_filter.mp (haI i)).1
    have hnorm_y : ∀ i : ι, ‖g (a i) - y0‖ = lam * ‖x0 - a i‖ := fun i => by
      rw [norm_sub_rev]; exact (div_eq_iff (hpos (a i) (has i)).ne').mp (Finset.mem_filter.mp (haI i)).2
    have hsum_zero : ∑ i : ι, w i • (g (a i) - y0) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
      rw [show (∑ i : ι, w i • g (a i)) = y0 by simpa [hga] using hz_eq, sub_self]
    have hdouble : ∀ (u : ι → E2) (c : E2),
        ∑ i : ι, ∑ j : ι, w i * w j * ‖u i - u j‖ ^ 2 =
        2 * (∑ i : ι, w i * ‖u i - c‖ ^ 2) - 2 * ‖∑ i : ι, w i • (u i - c)‖ ^ 2 := fun u c => by
      have hexp : ∀ i j : ι, w i * w j * ‖u i - u j‖ ^ 2 =
          w i * w j * ‖u i - c‖ ^ 2 + w i * w j * ‖u j - c‖ ^ 2 - 2 * inner ℝ (w i • (u i - c)) (w j • (u j - c)) := fun i j => by
        rw [show u i - u j = (u i - c) - (u j - c) by abel, norm_sub_sq_real, inner_smul_left, inner_smul_right]
        simp only [RCLike.conj_to_real]; ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hS1 : ∑ i : ι, ∑ j : ι, w i * w j * ‖u i - c‖ ^ 2 = ∑ i : ι, w i * ‖u i - c‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show (∑ j : ι, w i * w j * ‖u i - c‖ ^ 2) = (∑ j : ι, w j) * (w i * ‖u i - c‖ ^ 2) by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring, hw_sum, one_mul]
      have hS2 : ∑ i : ι, ∑ j : ι, w i * w j * ‖u j - c‖ ^ 2 = ∑ j : ι, w j * ‖u j - c‖ ^ 2 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [show (∑ i : ι, w i * w j * ‖u j - c‖ ^ 2) = (∑ i : ι, w i) * (w j * ‖u j - c‖ ^ 2) by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring, hw_sum, one_mul]
      have hS3 : ∑ i : ι, ∑ j : ι, 2 * inner ℝ (w i • (u i - c)) (w j • (u j - c)) = 2 * ‖∑ i : ι, w i • (u i - c)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum, Finset.mul_sum]
      rw [hS1, hS2, hS3]; ring
    have hLHS := hdouble (fun i => g (a i)) y0
    rw [hsum_zero, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hLHS
    have hRHS := hdouble a x0
    have hle_sum : ∑ i : ι, ∑ j : ι, w i * w j * ‖g (a i) - g (a j)‖ ^ 2 ≤
        ∑ i : ι, ∑ j : ι, w i * w j * ‖a i - a j‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hg (a i) (has i) (a j) (has j)) 2)
          (mul_nonneg (hw_nn i) (hw_nn j))
    have hLHS' : ∑ i : ι, w i * ‖g (a i) - y0‖ ^ 2 = lam ^ 2 * ∑ i : ι, w i * ‖x0 - a i‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [hnorm_y i]; ring
    have hnorm_sym : ∀ i : ι, ‖a i - x0‖ = ‖x0 - a i‖ := fun i => norm_sub_rev _ _
    have hS_pos : 0 < ∑ i : ι, w i * ‖x0 - a i‖ ^ 2 := by
      have hex_pos : ∃ i : ι, 0 < w i := by
        by_contra hall; push Not at hall
        have : ∑ i : ι, w i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
        linarith
      obtain ⟨i0, hi0⟩ := hex_pos
      exact Finset.sum_pos' (fun i _ => mul_nonneg (hw_nn i) (sq_nonneg _))
        ⟨i0, Finset.mem_univ _, mul_pos hi0 (sq_pos_of_pos (hpos (a i0) (has i0)))⟩
    have h2 : 2 * (lam ^ 2 * ∑ i : ι, w i * ‖x0 - a i‖ ^ 2) ≤ 2 * ∑ i : ι, w i * ‖x0 - a i‖ ^ 2 := by
      have hsq_nn : 0 ≤ ‖∑ i : ι, w i • (a i - x0)‖ ^ 2 := sq_nonneg _
      simp_rw [hnorm_sym] at hRHS
      linarith
    have hlam2 : 1 < lam ^ 2 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right hlam2 hS_pos]
  exact ⟨y0, fun a ha => (div_le_one (hpos a ha)).mp ((Finset.le_sup' (fun b => ‖y0 - g b‖ / ‖x0 - b‖) ha).trans hlam_le)⟩

private lemma kirszbraun_one_point (G : Set (E2 × E2))
    (hG : ∀ p ∈ G, ∀ q ∈ G, ‖p.2 - q.2‖ ≤ ‖p.1 - q.1‖) (x0 : E2) :
    ∃ y0 : E2, ∀ p ∈ G, ‖y0 - p.2‖ ≤ ‖x0 - p.1‖ := by
  classical
  by_cases hGne : G.Nonempty
  · let ι := {s : Finset (E2 × E2) // s.Nonempty ∧ (s : Set (E2 × E2)) ⊆ G}
    obtain ⟨p0, hp0⟩ := hGne
    have : Nonempty ι := ⟨⟨{p0}, Finset.singleton_nonempty p0, by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr hp0⟩⟩
    let T : ι → Set E2 := fun s => ⋂ p ∈ s.1, Metric.closedBall p.2 ‖x0 - p.1‖
    have hT_ne : ∀ s : ι, (T s).Nonempty := fun s => by
      let dom : Finset E2 := s.1.image Prod.fst
      have hdom_ne : dom.Nonempty := s.2.1.image Prod.fst
      let g : E2 → E2 := fun x => if h : ∃ y, (x, y) ∈ G then Classical.choose h else 0
      have hg_val : ∀ p ∈ G, g p.1 = p.2 := fun p hp => by
        dsimp [g]; rw [dif_pos ⟨p.2, hp⟩]
        have hspec := Classical.choose_spec (⟨p.2, hp⟩ : ∃ y, (p.1, y) ∈ G)
        have h0 := hG (p.1, Classical.choose _) hspec p hp
        simpa [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] using h0
      have hg_lip : ∀ a ∈ dom, ∀ b ∈ dom, ‖g a - g b‖ ≤ ‖a - b‖ := fun a ha b hb => by
        rcases Finset.mem_image.mp ha with ⟨pa, hpa, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨pb, hpb, rfl⟩
        rw [hg_val pa (s.2.2 hpa), hg_val pb (s.2.2 hpb)]
        exact hG pa (s.2.2 hpa) pb (s.2.2 hpb)
      obtain ⟨y0, hy0⟩ := kirszbraun_finite dom hdom_ne g hg_lip x0
      refine ⟨y0, Set.mem_iInter₂.mpr fun p hp => ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, ← hg_val p (s.2.2 hp)]
      exact hy0 p.1 (Finset.mem_image_of_mem Prod.fst hp)
    have hT_closed : ∀ s : ι, IsClosed (T s) := fun s =>
      isClosed_biInter fun p _ => Metric.isClosed_closedBall
    have hT_compact : ∀ s : ι, IsCompact (T s) := fun s => by
      obtain ⟨p, hp⟩ := s.2.1
      exact (isCompact_closedBall p.2 ‖x0 - p.1‖).of_isClosed_subset (hT_closed s) (Set.biInter_subset_of_mem hp)
    have hT_dir : Directed (fun A B => A ⊇ B) T := fun s₁ s₂ =>
      ⟨⟨s₁.1 ∪ s₂.1, s₁.2.1.mono Finset.subset_union_left, by
          rw [Finset.coe_union]; exact Set.union_subset s₁.2.2 s₂.2.2⟩,
       Set.biInter_subset_biInter_left Finset.subset_union_left,
       Set.biInter_subset_biInter_left Finset.subset_union_right⟩
    obtain ⟨y0, hy0⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T hT_dir hT_ne hT_compact hT_closed
    refine ⟨y0, fun p hp => ?_⟩
    have hmem := Set.mem_iInter.mp hy0 ⟨{p}, Finset.singleton_nonempty p, by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr hp⟩
    have hball := Set.mem_iInter₂.mp hmem p (Finset.mem_singleton_self p)
    simpa [Metric.mem_closedBall, dist_eq_norm] using hball
  · rw [Set.not_nonempty_iff_eq_empty] at hGne; exact ⟨0, fun p hp => by rw [hGne] at hp; exact hp.elim⟩

private lemma kirszbraun_unit (A : Set E2) (f : E2 → E2)
    (hf : ∀ a ∈ A, ∀ b ∈ A, ‖f a - f b‖ ≤ ‖a - b‖) :
    ∃ F : E2 → E2, (∀ x y : E2, ‖F x - F y‖ ≤ ‖x - y‖) ∧ Set.EqOn F f A := by
  classical
  let Lip : Set (Set (E2 × E2)) := {G | ∀ p ∈ G, ∀ q ∈ G, ‖p.2 - q.2‖ ≤ ‖p.1 - q.1‖}
  let G0 : Set (E2 × E2) := (fun a => (a, f a)) '' A
  have hG0 : G0 ∈ Lip := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact hf a ha b hb
  obtain ⟨G, hG0_sub, hG_max⟩ := zorn_subset_nonempty Lip (fun c hc hch hne => by
    refine ⟨⋃₀ c, fun p hp q hq => ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    rcases Set.mem_sUnion.mp hp with ⟨S₁, hS₁, hp₁⟩
    rcases Set.mem_sUnion.mp hq with ⟨S₂, hS₂, hq₂⟩
    rcases hch.total hS₁ hS₂ with h12 | h21
    · exact hc hS₂ p (h12 hp₁) q hq₂
    · exact hc hS₁ p hp₁ q (h21 hq₂)) G0 hG0
  have hG_lip : G ∈ Lip := hG_max.prop
  have hdom : ∀ x : E2, ∃ y : E2, (x, y) ∈ G := fun x => by
    obtain ⟨y, hy⟩ := kirszbraun_one_point G hG_lip x
    have hG'_lip : insert (x, y) G ∈ Lip := by
      intro p hp q hq
      rcases hp with rfl | hpG <;> rcases hq with rfl | hqG
      · simp
      · exact hy q hqG
      · rw [norm_sub_rev, norm_sub_rev (a := p.1)]; exact hy p hpG
      · exact hG_lip p hpG q hqG
    have heq := hG_max.eq_of_subset hG'_lip (Set.subset_insert _ _)
    exact ⟨y, heq ▸ Set.mem_insert (x, y) G⟩
  let F : E2 → E2 := fun x => Classical.choose (hdom x)
  have hF_mem : ∀ x, (x, F x) ∈ G := fun x => Classical.choose_spec (hdom x)
  refine ⟨F, fun x y => hG_lip (x, F x) (hF_mem x) (y, F y) (hF_mem y), fun a ha => ?_⟩
  have h0 := hG_lip (a, F a) (hF_mem a) (a, f a) (hG0_sub ⟨a, ha, rfl⟩)
  simpa [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] using h0

end KirszbraunHelpers

theorem solution (A : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (K : NNReal)
    (hf : LipschitzOnWith K f A) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), LipschitzWith K F ∧ Set.EqOn F f A := by
  by_cases hK : K = 0
  · subst hK
    by_cases hAne : A.Nonempty
    · obtain ⟨a0, ha0⟩ := hAne
      refine ⟨fun _ => f a0, LipschitzWith.const (f a0), fun a ha => ?_⟩
      have h0 := hf.dist_le_mul a ha a0 ha0
      simp only [NNReal.coe_zero, zero_mul] at h0
      exact (dist_le_zero.mp h0).symm
    · rw [Set.not_nonempty_iff_eq_empty] at hAne; subst hAne
      exact ⟨fun _ => 0, LipschitzWith.const 0, fun _ h => h.elim⟩
  · have hK_pos : (0 : ℝ) < (K : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK)
    have hf1 : ∀ a ∈ A, ∀ b ∈ A, ‖(K : ℝ)⁻¹ • f a - (K : ℝ)⁻¹ • f b‖ ≤ ‖a - b‖ := fun a ha b hb => by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hK_pos.le)]
      have hd := hf.dist_le_mul a ha b hb
      rw [dist_eq_norm, dist_eq_norm] at hd
      calc (K : ℝ)⁻¹ * ‖f a - f b‖ ≤ (K : ℝ)⁻¹ * ((K : ℝ) * ‖a - b‖) := by gcongr
        _ = ‖a - b‖ := inv_mul_cancel_left₀ hK_pos.ne' _
    obtain ⟨F0, hF0_lip, hF0_eq⟩ := kirszbraun_unit A (fun x => (K : ℝ)⁻¹ • f x) hf1
    refine ⟨fun x => (K : ℝ) • F0 x, ?_, fun a ha => ?_⟩
    · refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hK_pos.le]
      exact mul_le_mul_of_nonneg_left (hF0_lip x y) hK_pos.le
    · dsimp; rw [hF0_eq ha, smul_inv_smul₀ hK_pos.ne']
