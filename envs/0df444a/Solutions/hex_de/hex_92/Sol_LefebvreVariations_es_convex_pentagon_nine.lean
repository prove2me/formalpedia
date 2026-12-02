-- Prove2me | solution 1 for LefebvreVariations.es_convex_pentagon_nine
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T20:34:05.76221+00:00
-- url     : https://prove2.me/submissions/a72c58c4-cf11-4d5e-bd99-266eebaa2a55

import Mathlib

set_option autoImplicit false

section ES5Helpers

private abbrev P2 := EuclideanSpace ℝ (Fin 2)

private def orient (a b c : P2) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private def inTri (p a b c : P2) : Prop :=
  0 < orient a b p ∧ 0 < orient b c p ∧ 0 < orient c a p

private def inCone (h p u v : P2) : Prop :=
  0 < orient p u h ∧ 0 < orient p h v

private noncomputable def extPts (S : Finset P2) : Finset P2 := by
  classical
  exact S.filter fun x => x ∉ convexHull ℝ ((S.erase x : Finset P2) : Set P2)

private lemma orient_swap12 (a b c : P2) : orient b a c = -orient a b c := by unfold orient; ring
private lemma orient_swap23 (a b c : P2) : orient a c b = -orient a b c := by unfold orient; ring
private lemma orient_swap13 (a b c : P2) : orient c b a = -orient a b c := by unfold orient; ring
private lemma orient_cycle (a b c : P2) : orient b c a = orient a b c := by unfold orient; ring
private lemma orient_cycle2 (a b c : P2) : orient c a b = orient a b c := by unfold orient; ring
private lemma orient_self_left (a b : P2) : orient a a b = 0 := by unfold orient; ring
private lemma orient_self_mid (a b : P2) : orient a b a = 0 := by unfold orient; ring
private lemma orient_self_right (a b : P2) : orient a b b = 0 := by unfold orient; ring

private lemma orient_tri_sum (p a b c : P2) :
    orient b c p + orient c a p + orient a b p = orient a b c := by unfold orient; ring

private lemma orient_cone_diff (p u v z : P2) :
    orient v u z - orient v u p = orient p u z + orient p z v := by unfold orient; ring

private lemma orient_cone_lin (p q u v h : P2) :
    orient p u v * orient p q h = orient p h v * orient p q u + orient p u h * orient p q v := by
  unfold orient; ring

private lemma orient_ext_x (x y a b h : P2) :
    orient y a b * orient x a h = orient a b h * orient x a y + orient y a h * orient x a b := by
  unfold orient; ring

private lemma orient_ext_y (x y a b h : P2) :
    orient x a b * orient y b h = orient a b h * orient y b x + orient x h b * orient y b a := by
  unfold orient; ring

private lemma orient_diag_lin (x y a b c d : P2) :
    orient b c d * orient x y a + orient d a b * orient x y c =
      orient c d a * orient x y b + orient a b c * orient x y d := by unfold orient; ring

private lemma orient_quad_O_x' (x y a b c d : P2) :
    orient a b c * (-orient d b x) * orient x y a +
    orient d a b * orient c a x * orient x y b +
    orient a b x * (orient b c d * orient x y a + orient d a b * orient x y c) = 0 := by
  unfold orient; ring

private lemma orient_quad_O_y' (x y a b c d : P2) :
    orient c d a * orient d b y * orient x y c +
    orient b c d * (-orient c a y) * orient x y d +
    orient c d y * (orient b c d * orient x y a + orient d a b * orient x y c) = 0 := by
  unfold orient; ring

private lemma orient_weighted_tri (p q a b c x : P2) :
    orient a b c * orient p q x =
      orient b c x * orient p q a + orient c a x * orient p q b + orient a b x * orient p q c := by
  unfold orient; ring

private lemma tri_bary (p a b c : P2) :
    orient a b c • p = orient b c p • a + orient c a p • b + orient a b p • c := by
  ext i; fin_cases i <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · change orient a b c * p 0 = orient b c p * a 0 + orient c a p * b 0 + orient a b p * c 0
    unfold orient; ring
  · change orient a b c * p 1 = orient b c p * a 1 + orient c a p * b 1 + orient a b p * c 1
    unfold orient; ring

private lemma orient_sum (p q : P2) (s : Finset P2) (w : P2 → ℝ) (hw : ∑ z ∈ s, w z = 1) :
    orient p q (∑ z ∈ s, w z • z) = ∑ z ∈ s, w z * orient p q z := by
  have h0 : (∑ z ∈ s, w z • z) 0 = ∑ z ∈ s, w z * z 0 := by simp [Finset.sum_apply]
  have h1 : (∑ z ∈ s, w z • z) 1 = ∑ z ∈ s, w z * z 1 := by simp [Finset.sum_apply]
  have hsub0 : (∑ z ∈ s, w z * z 0) - p 0 = ∑ z ∈ s, w z * (z 0 - p 0) := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
  have hsub1 : (∑ z ∈ s, w z * z 1) - p 1 = ∑ z ∈ s, w z * (z 1 - p 1) := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
  unfold orient
  rw [h0, h1, hsub0, hsub1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => by ring

private lemma orient_ne_zero_of_not_collinear {a b c : P2}
    (hab : a ≠ b) (hnc : ¬ Collinear ℝ ({a, b, c} : Set P2)) : orient a b c ≠ 0 := by
  intro h0; apply hnc; rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun p hp => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hpa | hpb | hpc
  · rw [hpa]; exact ⟨0, by simp⟩
  · rw [hpb]; exact ⟨1, by simp⟩
  · rw [hpc]; unfold orient at h0
    by_cases hx0 : b 0 - a 0 = 0
    · have hy0 : b 1 - a 1 ≠ 0 := by
        intro hy; apply hab; ext i; fin_cases i
        · exact (sub_eq_zero.mp hx0).symm
        · exact (sub_eq_zero.mp hy).symm
      rw [hx0, zero_mul, zero_sub, neg_eq_zero] at h0
      have hcx : c 0 - a 0 = 0 := (mul_eq_zero.mp h0).resolve_left hy0
      refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i; fin_cases i
      · simp [hx0]; exact sub_eq_zero.mp hcx
      · simp [div_mul_cancel₀ _ hy0]
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      have hdiv : (c 0 - a 0) * (b 1 - a 1) / (b 0 - a 0) = c 1 - a 1 :=
        (div_eq_iff hx0).mpr (by linarith)
      ext i; fin_cases i
      · simp [div_mul_cancel₀ _ hx0]
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        change c 1 = (c 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1
        linarith [show (c 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) =
          (c 0 - a 0) * (b 1 - a 1) / (b 0 - a 0) by ring]

private lemma orient_ne_zero_of_gen {S : Finset P2}
    (hgen : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c → ¬ Collinear ℝ ({a, b, c} : Set P2))
    {a b c : P2} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    orient a b c ≠ 0 :=
  orient_ne_zero_of_not_collinear hab (hgen a ha b hb c hc hab hbc hac)

private lemma not_mem_conv_of_orient_lt {s : Finset P2} {p q x : P2}
    (h : ∀ z ∈ s, orient p q x < orient p q z) : x ∉ convexHull ℝ (s : Set P2) := by
  intro hx; rw [Finset.mem_convexHull'] at hx; obtain ⟨w, hw0, hw1, hsum⟩ := hx
  have hne : ∃ z ∈ s, 0 < w z := by
    by_contra hnone; push Not at hnone
    have : ∑ z ∈ s, w z ≤ 0 := Finset.sum_nonpos fun z hz => hnone z hz
    linarith
  obtain ⟨z0, hz0, hwz0⟩ := hne
  have hlt := Finset.sum_lt_sum (fun z hz => mul_le_mul_of_nonneg_left (le_of_lt (h z hz)) (hw0 z hz))
    ⟨z0, hz0, mul_lt_mul_of_pos_left (h z0 hz0) hwz0⟩
  rw [← Finset.sum_mul, hw1, one_mul, ← orient_sum p q s w hw1, hsum] at hlt
  exact lt_irrefl _ hlt

private lemma not_mem_conv_of_orient_nonneg {s : Finset P2} {p q r x : P2}
    (h0 : orient p q x ≤ 0) (hle : ∀ z ∈ s, 0 ≤ orient p q z)
    (hzero : ∀ z ∈ s, orient p q z = 0 → z = r) (hxr : x ≠ r) :
    x ∉ convexHull ℝ (s : Set P2) := by
  intro hx; rw [Finset.mem_convexHull'] at hx; obtain ⟨w, hw0, hw1, hsum⟩ := hx
  have hsum_eq : ∑ z ∈ s, w z * orient p q z = 0 := by
    have hnn := Finset.sum_nonneg fun z hz => mul_nonneg (hw0 z hz) (hle z hz)
    have hs := orient_sum p q s w hw1; rw [hsum] at hs; linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun z hz =>
    mul_nonneg (hw0 z hz) (hle z hz)).mp hsum_eq
  have hw_other : ∀ z ∈ s, z ≠ r → w z = 0 := fun z hz hzr =>
    (mul_eq_zero.mp (hall z hz)).resolve_right (fun h => hzr (hzero z hz h))
  by_cases hr : r ∈ s
  · have hwr : w r = 1 := by
      rw [← hw1, Finset.sum_eq_single r (fun z hz hzr => hw_other z hz hzr) (fun h => absurd hr h)]
    have hxr' : x = r := by
      rw [← hsum, Finset.sum_eq_single r (fun z hz hzr => by rw [hw_other z hz hzr, zero_smul])
        (fun h => absurd hr h), hwr, one_smul]
    exact hxr hxr'
  · have : ∑ z ∈ s, w z = 0 := Finset.sum_eq_zero fun z hz => hw_other z hz (fun h => hr (h ▸ hz))
    linarith

private lemma orient_pos_of_mem_conv {s : Finset P2} {p q x : P2}
    (hx : x ∈ convexHull ℝ (s : Set P2)) (hle : ∀ z ∈ s, 0 ≤ orient p q z)
    (hne : orient p q x ≠ 0) : 0 < orient p q x := by
  rw [Finset.mem_convexHull'] at hx; obtain ⟨w, hw0, hw1, hsum⟩ := hx
  have hnn : 0 ≤ orient p q x := by
    rw [← hsum, orient_sum p q s w hw1]
    exact Finset.sum_nonneg fun z hz => mul_nonneg (hw0 z hz) (hle z hz)
  exact lt_of_le_of_ne hnn hne.symm

private lemma inTri_mem_conv {p a b c : P2} (h : inTri p a b c) :
    p ∈ convexHull ℝ (({a, b, c} : Finset P2) : Set P2) := by
  have hD : 0 < orient a b c := by linarith [orient_tri_sum p a b c, h.1, h.2.1, h.2.2]
  have hab : a ≠ b := fun heq => by subst heq; linarith [orient_self_left a c]
  have hbc : b ≠ c := fun heq => by subst heq; linarith [orient_self_right a b]
  have hca : c ≠ a := fun heq => by subst heq; linarith [orient_self_mid c b]
  rw [Finset.mem_convexHull']
  refine ⟨fun z => if z = a then orient b c p / orient a b c
    else if z = b then orient c a p / orient a b c else orient a b p / orient a b c, ?_, ?_, ?_⟩
  · intro z _
    dsimp only
    split_ifs
    · exact div_nonneg h.2.1.le hD.le
    · exact div_nonneg h.2.2.le hD.le
    · exact div_nonneg h.1.le hD.le
  · rw [Finset.sum_insert (by simp [hab, hca.symm]), Finset.sum_pair hbc]
    simp only [ite_true, hab.symm, hca, ite_false, hbc.symm]
    have := orient_tri_sum p a b c
    field_simp [hD.ne']; linarith
  · rw [Finset.sum_insert (by simp [hab, hca.symm]), Finset.sum_pair hbc]
    simp only [ite_true, hab.symm, hca, ite_false, hbc.symm]
    have hb := tri_bary p a b c
    apply smul_right_injective P2 hD.ne'
    dsimp only
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      mul_div_cancel₀ _ hD.ne', mul_div_cancel₀ _ hD.ne', mul_div_cancel₀ _ hD.ne', ← add_assoc, ← hb]

private lemma convexIndep_of_forall_not_mem (T : Finset P2)
    (h : ∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P2) : Set P2)) :
    ConvexIndependent ℝ ((↑) : (↑T : Set P2) → P2) := by
  rw [convexIndependent_iff_finset]; intro s i hi; by_contra hns
  apply h i.1 i.2; refine convexHull_mono ?_ hi
  intro y hy; simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_erase] at hy ⊢
  obtain ⟨j, hj, rfl⟩ := hy; exact ⟨fun heq => hns (Subtype.ext heq ▸ hj), j.2⟩

private lemma ext_not_mem_sub {S T : Finset P2} {x : P2} (hx : x ∈ extPts S) (hTS : T ⊆ S) :
    x ∉ convexHull ℝ ((T.erase x : Finset P2) : Set P2) := by
  classical
  simp only [extPts, Finset.mem_filter] at hx
  exact fun h => hx.2 (convexHull_mono (by exact_mod_cast Finset.erase_subset_erase x hTS) h)

private lemma ext_not_inTri {S : Finset P2} {h p q r : P2}
    (hh : h ∈ extPts S) (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (h1 : h ≠ p) (h2 : h ≠ q) (h3 : h ≠ r) : ¬ inTri h p q r := by
  classical
  intro htri
  have hmem := inTri_mem_conv htri
  have hsub : (({p, q, r} : Finset P2) : Set P2) ⊆ (S.erase h : Set P2) := by
    intro z hz; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with e | e | e <;> rw [e]
    · exact ⟨h1.symm, hp⟩
    · exact ⟨h2.symm, hq⟩
    · exact ⟨h3.symm, hr⟩
  exact (Finset.mem_filter.mp hh).2 (convexHull_mono hsub hmem)

private lemma convexHull_extPts_eq (S : Finset P2) :
    convexHull ℝ ((extPts S : Finset P2) : Set P2) = convexHull ℝ (S : Set P2) := by
  classical
  suffices h : ∀ n (A : Finset P2), A.card ≤ n →
      convexHull ℝ ((extPts A : Finset P2) : Set P2) = convexHull ℝ (A : Set P2) from h S.card S le_rfl
  intro n; induction n with
  | zero =>
    intro A hA; have : A = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hA); subst this; simp [extPts]
  | succ k ih =>
    intro A hA
    by_cases hall : extPts A = A
    · rw [hall]
    · have hex : ∃ x ∈ A, x ∈ convexHull ℝ ((A.erase x : Finset P2) : Set P2) := by
        by_contra hnone; push Not at hnone; apply hall; ext x
        simp only [extPts, Finset.mem_filter, and_iff_left_iff_imp]; exact hnone x
      obtain ⟨x, hxA, hxconv⟩ := hex
      have hconv_eq : convexHull ℝ ((A.erase x : Finset P2) : Set P2) = convexHull ℝ (A : Set P2) := by
        apply le_antisymm (convexHull_mono (by exact_mod_cast Finset.erase_subset x A))
        rw [Convex.convexHull_subset_iff (convex_convexHull ℝ _)]
        intro y hy; by_cases hyx : y = x
        · exact hyx ▸ hxconv
        · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hyx, hy⟩))
      have hsub_ext : extPts (A.erase x) ⊆ extPts A := by
        intro y hy; simp only [extPts, Finset.mem_filter] at hy ⊢
        refine ⟨Finset.mem_of_mem_erase hy.1, fun hyconv => hy.2 ?_⟩
        rw [Finset.mem_convexHull'] at hxconv hyconv
        obtain ⟨w, hw0, hw1, hsumw⟩ := hxconv
        obtain ⟨v, hv0, hv1, hsumv⟩ := hyconv
        have hyx : y ≠ x := (Finset.mem_erase.mp hy.1).1
        have hxy : x ∈ A.erase y := Finset.mem_erase.mpr ⟨hyx.symm, hxA⟩
        set B := (A.erase x).erase y
        have hB : (A.erase y).erase x = B := Finset.erase_right_comm
        have hvy_sum : ∑ u ∈ B, v u = 1 - v x := by
          have := Finset.add_sum_erase (A.erase y) v hxy; rw [hB] at this; linarith
        have hwx_sum : ∑ u ∈ B, w u = 1 - w y := by
          have := Finset.add_sum_erase (A.erase x) w hy.1; linarith
        have hvy_vec : v x • x + ∑ u ∈ B, v u • u = y := by
          rw [← hB, Finset.add_sum_erase (A.erase y) (fun u => v u • u) hxy, hsumv]
        have hwx_vec : w y • y + ∑ u ∈ B, w u • u = x := by
          rw [Finset.add_sum_erase (A.erase x) (fun u => w u • u) hy.1, hsumw]
        have hvx_lt : v x < 1 := by
          by_contra hge; push Not at hge
          have hvx1 : v x = 1 := le_antisymm (by
            have := Finset.single_le_sum (fun u hu => hv0 u hu) hxy; linarith) hge
          have hvB0 : ∀ u ∈ B, v u = 0 := fun u hu => by
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr hu)
              (fun z hz _ => hv0 z (Finset.mem_of_mem_erase (hB.symm ▸ hz)))
            simp only [Finset.sum_singleton] at hle; linarith [hv0 u (Finset.mem_of_mem_erase (hB.symm ▸ hu))]
          have : y = x := by
            rw [← hvy_vec, hvx1, one_smul, Finset.sum_eq_zero (fun u hu => by rw [hvB0 u hu, zero_smul]), add_zero]
          exact hyx this
        have hwy_le : w y ≤ 1 := by
          have := Finset.single_le_sum (fun u hu => hw0 u hu) hy.1; linarith
        have hdenom : 0 < 1 - v x * w y := by nlinarith [hv0 x hxy, hw0 y hy.1]
        rw [Finset.mem_convexHull']
        refine ⟨fun u => (v u + v x * w u) / (1 - v x * w y), ?_, ?_, ?_⟩
        · intro u hu
          exact div_nonneg (add_nonneg (hv0 u (Finset.mem_of_mem_erase (hB.symm ▸ hu)))
            (mul_nonneg (hv0 x hxy) (hw0 u (Finset.mem_of_mem_erase hu)))) hdenom.le
        · rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hvy_sum, hwx_sum]
          field_simp [hdenom.ne']; ring
        · have hcomb : ∑ u ∈ B, (v u + v x * w u) • u = (1 - v x * w y) • y := by
            simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
            have h1 : ∑ u ∈ B, v u • u = y - v x • x := eq_sub_of_add_eq' hvy_vec
            have h2 : ∑ u ∈ B, w u • u = x - w y • y := eq_sub_of_add_eq' hwx_vec
            rw [h1, h2, smul_sub, sub_smul, one_smul, mul_smul]; abel
          have hdiv : ∑ u ∈ B, ((v u + v x * w u) / (1 - v x * w y)) • u =
              (1 - v x * w y)⁻¹ • ∑ u ∈ B, (v u + v x * w u) • u := by
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun u _ => by
              rw [div_eq_inv_mul, mul_smul]
          rw [hdiv, hcomb, inv_smul_smul₀ hdenom.ne']
      have hcard_er : (A.erase x).card ≤ k := by have := Finset.card_erase_of_mem hxA; omega
      have hih := ih (A.erase x) hcard_er
      apply le_antisymm (convexHull_mono (by exact_mod_cast Finset.filter_subset _ A))
      rw [← hconv_eq, ← hih]; exact convexHull_mono (by exact_mod_cast hsub_ext)

private lemma card_extPts_ge_three {A : Finset P2} (h3 : 3 ≤ A.card)
    (hgen : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → b ≠ c → a ≠ c → ¬ Collinear ℝ ({a, b, c} : Set P2)) :
    3 ≤ (extPts A).card := by
  classical
  by_contra hlt
  have hle2 : (extPts A).card ≤ 2 := by omega
  have huv : ∃ u v : P2, extPts A ⊆ {u, v} := by
    have hcases : (extPts A).card = 0 ∨ (extPts A).card = 1 ∨ (extPts A).card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0]; exact ⟨0, 0, Finset.empty_subset _⟩
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
      rw [hu]; exact ⟨u, u, by simp⟩
    · obtain ⟨u, v, _, hEq⟩ := Finset.card_eq_two.mp h2
      rw [hEq]; exact ⟨u, v, Finset.Subset.refl _⟩
  obtain ⟨u, v, hsub⟩ := huv
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ :
      ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, p ≠ q ∧ p ≠ r ∧ q ≠ r := by
    obtain ⟨s, hsA, hs3⟩ := Finset.exists_subset_card_eq h3
    obtain ⟨p, s1, hp1, rfl, h1⟩ := Finset.card_eq_succ.mp hs3
    obtain ⟨q, s2, hq2, rfl, h2⟩ := Finset.card_eq_succ.mp h1
    obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp h2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp1 hq2
    exact ⟨p, hsA (by simp), q, hsA (by simp), r, hsA (by simp), hp1.1, hp1.2, hq2⟩
  apply hgen p hp q hq r hr hpq hqr hpr
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨u, v - u, fun z hz => ?_⟩
  have hzA : z ∈ A := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with e | e | e <;> rw [e] <;> assumption
  have hzconv : z ∈ convexHull ℝ (({u, v} : Finset P2) : Set P2) := by
    have h1 : z ∈ convexHull ℝ ((extPts A : Finset P2) : Set P2) := by
      rw [convexHull_extPts_eq]; exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hzA)
    exact convexHull_mono (by exact_mod_cast hsub) h1
  rw [Finset.mem_convexHull'] at hzconv
  obtain ⟨w, _, hw1, hsum⟩ := hzconv
  by_cases huv_eq : u = v
  · subst huv_eq
    simp only [Finset.pair_eq_singleton, Finset.sum_singleton] at hw1 hsum
    exact ⟨0, by rw [← hsum, hw1, one_smul]; simp⟩
  · rw [Finset.sum_pair huv_eq] at hw1 hsum
    refine ⟨w v, ?_⟩
    rw [← hsum, vadd_eq_add, smul_sub, show w u = 1 - w v by linarith, sub_smul, one_smul]
    abel

private lemma card_five {a b c d e : P2}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ({a, b, c, d, e} : Finset P2).card = 5 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
      Finset.card_insert_of_notMem (by simp [hcd, hce]),
      Finset.card_insert_of_notMem (by simp [hde]), Finset.card_singleton]

private lemma not_mem_conv_five_edge {p q r x a b c d e : P2}
    (h0 : orient p q x ≤ 0) (hxr : x ≠ r) (hr0 : orient p q r = 0)
    (h1 : a = x ∨ a = r ∨ 0 < orient p q a)
    (h2 : b = x ∨ b = r ∨ 0 < orient p q b)
    (h3 : c = x ∨ c = r ∨ 0 < orient p q c)
    (h4 : d = x ∨ d = r ∨ 0 < orient p q d)
    (h5 : e = x ∨ e = r ∨ 0 < orient p q e) :
    x ∉ convexHull ℝ ((({a, b, c, d, e} : Finset P2).erase x : Finset P2) : Set P2) := by
  classical
  have hle_pt : ∀ z : P2, z ≠ x → (z = x ∨ z = r ∨ 0 < orient p q z) → 0 ≤ orient p q z := by
    intro z hzx hz; rcases hz with h | h | h
    · exact absurd h hzx
    · rw [h, hr0]
    · exact h.le
  have hze_pt : ∀ z : P2, z ≠ x → (z = x ∨ z = r ∨ 0 < orient p q z) → orient p q z = 0 → z = r := by
    intro z hzx hz h0'; rcases hz with h | h | h
    · exact absurd h hzx
    · exact h
    · linarith
  apply not_mem_conv_of_orient_nonneg (p := p) (q := q) (r := r) h0 _ _ hxr
  · intro u hu; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu.2 with e' | e' | e' | e' | e' <;> rw [e'] at hu ⊢
    · exact hle_pt a hu.1 h1
    · exact hle_pt b hu.1 h2
    · exact hle_pt c hu.1 h3
    · exact hle_pt d hu.1 h4
    · exact hle_pt e hu.1 h5
  · intro u hu h0'; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu.2 with e' | e' | e' | e' | e' <;> rw [e'] at hu h0' ⊢
    · exact hze_pt a hu.1 h1 h0'
    · exact hze_pt b hu.1 h2 h0'
    · exact hze_pt c hu.1 h3 h0'
    · exact hze_pt d hu.1 h4 h0'
    · exact hze_pt e hu.1 h5 h0'

private lemma cone_pentagon {S : Finset P2} {p u v h1 h2 : P2}
    (hpS : p ∈ S) (huS : u ∈ S) (hvS : v ∈ S)
    (hh1 : h1 ∈ extPts S) (hh2 : h2 ∈ extPts S) (h12 : h1 ≠ h2)
    (hpuv : 0 < orient p u v) (hc1 : inCone h1 p u v) (hc2 : inCone h2 p u v) :
    ∃ T ⊆ S, T.card = 5 ∧ ConvexIndependent ℝ ((↑) : (↑T : Set P2) → P2) := by
  classical
  have hh1S : h1 ∈ S := (Finset.mem_filter.mp hh1).1
  have hh2S : h2 ∈ S := (Finset.mem_filter.mp hh2).1
  have hpu : p ≠ u := fun h => by rw [h] at hpuv; linarith [orient_self_left u v]
  have hpv : p ≠ v := fun h => by rw [h] at hpuv; linarith [orient_self_mid v u]
  have huv : u ≠ v := fun h => by rw [h] at hpuv; linarith [orient_self_right p v]
  have hph1 : p ≠ h1 := fun h => by rw [h] at hc1; linarith [orient_self_mid h1 u, hc1.1]
  have hph2 : p ≠ h2 := fun h => by rw [h] at hc2; linarith [orient_self_mid h2 u, hc2.1]
  have huh1 : u ≠ h1 := fun h => by rw [h] at hc1; linarith [orient_self_right p h1, hc1.1]
  have huh2 : u ≠ h2 := fun h => by rw [h] at hc2; linarith [orient_self_right p h2, hc2.1]
  have hvh1 : v ≠ h1 := fun h => by rw [h] at hc1; linarith [orient_self_right p h1, hc1.2]
  have hvh2 : v ≠ h2 := fun h => by rw [h] at hc2; linarith [orient_self_right p h2, hc2.2]
  let T : Finset P2 := {p, u, v, h1, h2}
  have hTS : T ⊆ S := by
    intro z hz; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h | h | h <;> rw [h] <;> assumption
  refine ⟨T, hTS, card_five hpu hpv hph1 hph2 huv huh1 huh2 hvh1 hvh2 h12,
    convexIndep_of_forall_not_mem T ?_⟩
  intro x hx; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h | h | h | h <;> rw [h]
  · apply not_mem_conv_of_orient_lt (p := v) (q := u)
    intro z hz; simp only [T, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz.2 with h' | h' | h' | h' | h' <;> rw [h']
    · exact absurd h' hz.1
    · linarith [orient_self_right v u, orient_swap12 u v p, orient_cycle p u v]
    · linarith [orient_self_mid v u, orient_swap12 u v p, orient_cycle p u v]
    · linarith [orient_cone_diff p u v h1, hc1.1, hc1.2]
    · linarith [orient_cone_diff p u v h2, hc2.1, hc2.2]
  · exact not_mem_conv_five_edge (p := p) (q := u) (r := p) (by rw [orient_self_right]) hpu.symm (orient_self_mid p u)
      (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr hpuv)) (Or.inr (Or.inr hc1.1)) (Or.inr (Or.inr hc2.1))
  · exact not_mem_conv_five_edge (p := v) (q := p) (r := p) (by rw [orient_self_mid]) hpv.symm (orient_self_right v p)
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (by linarith [orient_cycle2 p u v])))
      (Or.inl rfl) (Or.inr (Or.inr (by linarith [orient_cycle2 p h1 v, hc1.2])))
      (Or.inr (Or.inr (by linarith [orient_cycle2 p h2 v, hc2.2])))
  · exact ext_not_mem_sub hh1 hTS
  · exact ext_not_mem_sub hh2 hTS

private lemma shared_cone_pentagon {S : Finset P2} {x y a b h : P2}
    (hxS : x ∈ S) (hyS : y ∈ S) (haS : a ∈ S) (hbS : b ∈ S) (hh : h ∈ extPts S)
    (hxya : 0 < orient x y a) (hxyb : 0 < orient x y b)
    (hxab : 0 < orient x a b) (hyab : 0 < orient y a b)
    (hcx : inCone h x a b) (hcy : inCone h y a b) :
    ∃ T ⊆ S, T.card = 5 ∧ ConvexIndependent ℝ ((↑) : (↑T : Set P2) → P2) := by
  classical
  have hhS : h ∈ S := (Finset.mem_filter.mp hh).1
  have hxyh : 0 < orient x y h := by nlinarith [orient_cone_lin x y a b h, hcx.1, hcx.2]
  have hxy : x ≠ y := fun e => by rw [e] at hxya; linarith [orient_self_left y a]
  have hxa : x ≠ a := fun e => by rw [e] at hxya; linarith [orient_self_mid a y]
  have hxb : x ≠ b := fun e => by rw [e] at hxyb; linarith [orient_self_mid b y]
  have hxh : x ≠ h := fun e => by rw [e] at hxyh; linarith [orient_self_mid h y]
  have hya : y ≠ a := fun e => by rw [e] at hxya; linarith [orient_self_right x a]
  have hyb : y ≠ b := fun e => by rw [e] at hxyb; linarith [orient_self_right x b]
  have hyh : y ≠ h := fun e => by rw [e] at hxyh; linarith [orient_self_right x h]
  have hab : a ≠ b := fun e => by rw [e] at hxab; linarith [orient_self_right x b]
  have hah : a ≠ h := fun e => by rw [e] at hcx; linarith [orient_self_right x h, hcx.1]
  have hbh : b ≠ h := fun e => by rw [e] at hcx; linarith [orient_self_right x h, hcx.2]
  let T : Finset P2 := {x, y, a, b, h}
  have hTS : T ⊆ S := by
    intro z hz; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with e | e | e | e | e <;> rw [e] <;> assumption
  refine ⟨T, hTS, card_five hxy hxa hxb hxh hya hyb hyh hab hah hbh,
    convexIndep_of_forall_not_mem T ?_⟩
  intro z hz; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with e | e | e | e | e <;> rw [e]
  · exact not_mem_conv_five_edge (p := x) (q := y) (r := y) (by rw [orient_self_mid]) hxy (orient_self_right x y)
      (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr hxya)) (Or.inr (Or.inr hxyb)) (Or.inr (Or.inr hxyh))
  · exact not_mem_conv_five_edge (p := x) (q := y) (r := x) (by rw [orient_self_right]) hxy.symm (orient_self_mid x y)
      (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr hxya)) (Or.inr (Or.inr hxyb)) (Or.inr (Or.inr hxyh))
  · exact not_mem_conv_five_edge (p := y) (q := a) (r := y) (by rw [orient_self_right]) hya.symm (orient_self_mid y a)
      (Or.inr (Or.inr (by linarith [orient_cycle x y a]))) (Or.inr (Or.inl rfl)) (Or.inl rfl)
      (Or.inr (Or.inr hyab)) (Or.inr (Or.inr hcy.1))
  · exact not_mem_conv_five_edge (p := b) (q := x) (r := x) (by rw [orient_self_mid]) hxb.symm (orient_self_right b x)
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (by linarith [orient_cycle2 x y b])))
      (Or.inr (Or.inr (by linarith [orient_cycle2 x a b]))) (Or.inl rfl)
      (Or.inr (Or.inr (by linarith [orient_cycle2 x h b, hcx.2])))
  · exact ext_not_mem_sub hh hTS

private lemma three_one_quad_pentagon {S I : Finset P2} {x y a b c : P2}
    (hIS : I ⊆ S) (hxI : x ∈ I) (hyI : y ∈ I)
    (ha : a ∈ extPts I) (hb : b ∈ extPts I) (hc : c ∈ extPts I)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hxy : x ≠ y) (ha_pos : 0 < orient x y a) (hb_pos : 0 < orient x y b) (hc_pos : 0 < orient x y c) :
    ∃ T ⊆ S, T.card = 5 ∧ ConvexIndependent ℝ ((↑) : (↑T : Set P2) → P2) := by
  classical
  have haI : a ∈ I := (Finset.mem_filter.mp ha).1
  have hbI : b ∈ I := (Finset.mem_filter.mp hb).1
  have hcI : c ∈ I := (Finset.mem_filter.mp hc).1
  have hxa : x ≠ a := fun e => by rw [e] at ha_pos; linarith [orient_self_mid a y]
  have hxb : x ≠ b := fun e => by rw [e] at hb_pos; linarith [orient_self_mid b y]
  have hxc : x ≠ c := fun e => by rw [e] at hc_pos; linarith [orient_self_mid c y]
  have hya : y ≠ a := fun e => by rw [e] at ha_pos; linarith [orient_self_right x a]
  have hyb : y ≠ b := fun e => by rw [e] at hb_pos; linarith [orient_self_right x b]
  have hyc : y ≠ c := fun e => by rw [e] at hc_pos; linarith [orient_self_right x c]
  let T : Finset P2 := {x, y, a, b, c}
  have hTI : T ⊆ I := by
    intro z hz; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with e | e | e | e | e <;> rw [e] <;> assumption
  refine ⟨T, hTI.trans hIS, card_five hxy hxa hxb hxc hya hyb hyc hab hac hbc,
    convexIndep_of_forall_not_mem T ?_⟩
  intro z hz; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with e | e | e | e | e <;> rw [e]
  · exact not_mem_conv_five_edge (p := x) (q := y) (r := y) (by rw [orient_self_mid]) hxy (orient_self_right x y)
      (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr ha_pos)) (Or.inr (Or.inr hb_pos)) (Or.inr (Or.inr hc_pos))
  · exact not_mem_conv_five_edge (p := x) (q := y) (r := x) (by rw [orient_self_right]) hxy.symm (orient_self_mid x y)
      (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr ha_pos)) (Or.inr (Or.inr hb_pos)) (Or.inr (Or.inr hc_pos))
  · exact ext_not_mem_sub ha hTI
  · exact ext_not_mem_sub hb hTI
  · exact ext_not_mem_sub hc hTI

private lemma cone_partition {p a b c h : P2} (hp : inTri p a b c)
    (ha : orient p a h ≠ 0) (hb : orient p b h ≠ 0) (hc : orient p c h ≠ 0) :
    inCone h p a b ∨ inCone h p b c ∨ inCone h p c a := by
  have hsum : orient b c p * orient p a h + orient c a p * orient p b h +
      orient a b p * orient p c h = 0 := by
    have h1 := orient_weighted_tri p h a b c p
    rw [orient_self_mid, orient_swap23 p a h, orient_swap23 p b h, orient_swap23 p c h] at h1
    linarith
  rcases lt_or_gt_of_ne ha with ha' | ha' <;>
  rcases lt_or_gt_of_ne hb with hb' | hb' <;>
  rcases lt_or_gt_of_ne hc with hc' | hc'
  · nlinarith [hp.1, hp.2.1, hp.2.2]
  · exact Or.inr (Or.inr ⟨hc', by linarith [orient_swap23 p a h]⟩)
  · exact Or.inr (Or.inl ⟨hb', by linarith [orient_swap23 p c h]⟩)
  · exact Or.inr (Or.inr ⟨hc', by linarith [orient_swap23 p a h]⟩)
  · exact Or.inl ⟨ha', by linarith [orient_swap23 p b h]⟩
  · exact Or.inl ⟨ha', by linarith [orient_swap23 p b h]⟩
  · exact Or.inr (Or.inl ⟨hb', by linarith [orient_swap23 p c h]⟩)
  · nlinarith [hp.1, hp.2.1, hp.2.2]

private lemma quad_ccw_order {Q : Finset P2} (hcard : Q.card = 4)
    (hext : ∀ q ∈ Q, q ∉ convexHull ℝ ((Q.erase q : Finset P2) : Set P2))
    (hgen : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a ≠ b → b ≠ c → a ≠ c → ¬ Collinear ℝ ({a, b, c} : Set P2)) :
    ∃ a b c d : P2, Q = {a, b, c, d} ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      0 < orient a b c ∧ 0 < orient b c d ∧ 0 < orient c d a ∧ 0 < orient d a b := by
  classical
  have hQ4 : ∃ x y z w : P2, x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ Q = {x, y, z, w} := by
    obtain ⟨x, s1, hx, rfl, hQ1⟩ := Finset.card_eq_succ.mp hcard
    obtain ⟨y, s2, hy, rfl, hQ2⟩ := Finset.card_eq_succ.mp hQ1
    obtain ⟨z, s3, hz, rfl, hQ3⟩ := Finset.card_eq_succ.mp hQ2
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hQ3
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy hz
    exact ⟨x, y, z, w, hx.1, hx.2.1, hx.2.2, hy.1, hy.2, hz, rfl⟩
  obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, hQeq⟩ := hQ4
  have step : ∀ p q r u : P2, Q = {p, q, r, u} →
      p ≠ q → p ≠ r → p ≠ u → q ≠ r → q ≠ u → r ≠ u → 0 < orient p q r →
      ∃ a b c d : P2, Q = {a, b, c, d} ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        0 < orient a b c ∧ 0 < orient b c d ∧ 0 < orient c d a ∧ 0 < orient d a b := by
    intro p q r u hEq hpq hpr hpu hqr hqu hru hpqr
    have hpQ : p ∈ Q := by rw [hEq]; simp
    have hqQ : q ∈ Q := by rw [hEq]; simp
    have hrQ : r ∈ Q := by rw [hEq]; simp
    have huQ : u ∈ Q := by rw [hEq]; simp
    have h1 := orient_ne_zero_of_gen hgen hpQ hqQ huQ hpq hqu hpu
    have h2 := orient_ne_zero_of_gen hgen hqQ hrQ huQ hqr hru hqu
    have h3 := orient_ne_zero_of_gen hgen hrQ hpQ huQ hpr.symm hpu hru
    have hnot : ∀ a b c d : P2, Q = {a, b, c, d} → a ≠ b → a ≠ c → a ≠ d → inTri a b c d → False := by
      intro a b c d hE hab' hac' had' htri
      have haQ : a ∈ Q := by rw [hE]; simp
      have hsub : (({b, c, d} : Finset P2) : Set P2) ⊆ (Q.erase a : Set P2) := by
        intro v hv; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rw [hE]; rcases hv with hv | hv | hv <;> rw [hv]
        · exact ⟨hab'.symm, by simp⟩
        · exact ⟨hac'.symm, by simp⟩
        · exact ⟨had'.symm, by simp⟩
      exact hext a haQ (convexHull_mono hsub (inTri_mem_conv htri))
    rcases lt_or_gt_of_ne h1 with h1' | h1' <;>
    rcases lt_or_gt_of_ne h2 with h2' | h2' <;>
    rcases lt_or_gt_of_ne h3 with h3' | h3'
    · linarith [orient_tri_sum u p q r]
    · exact absurd ⟨by linarith [orient_cycle2 p q r], by linarith [orient_swap23 p q u],
        by linarith [orient_swap13 q r u]⟩
        (hnot q r p u (by rw [hEq]; ext v; simp; tauto) hqr hpq.symm hqu)
    · exact absurd ⟨by linarith [orient_cycle p q r], by linarith [orient_swap23 r p u],
        by linarith [orient_swap13 p q u]⟩
        (hnot p q r u hEq hpq hpr hpu)
    · refine ⟨p, u, q, r, ?_, hpu, hpq, hpr, hqu.symm, hru.symm, hqr,
        by linarith [orient_swap23 p q u], by linarith [orient_cycle2 q r u],
        by linarith [orient_cycle p q r], h3'⟩
      rw [hEq]; ext v; simp; tauto
    · exact absurd ⟨hpqr, by linarith [orient_swap23 q r u],
        by linarith [orient_swap13 r p u]⟩
        (hnot r p q u (by rw [hEq]; ext v; simp; tauto) hpr.symm hqr.symm hru)
    · refine ⟨p, q, u, r, ?_, hpq, hpu, hpr, hqu, hqr, hru.symm,
        h1', by linarith [orient_swap23 q r u], by linarith [orient_cycle2 r p u],
        by linarith [orient_cycle2 p q r]⟩
      rw [hEq]; ext v; simp; tauto
    · refine ⟨p, q, r, u, hEq, hpq, hpr, hpu, hqr, hqu, hru,
        hpqr, h2', by linarith [orient_swap23 r p u], by linarith [orient_cycle2 p q u]⟩
    · exact absurd ⟨h1', h2', h3'⟩
        (hnot u p q r (by rw [hEq]; ext v; simp; tauto) hpu.symm hqu.symm hru.symm)
  have hxQ : x ∈ Q := by rw [hQeq]; simp
  have hyQ : y ∈ Q := by rw [hQeq]; simp
  have hzQ : z ∈ Q := by rw [hQeq]; simp
  rcases lt_or_gt_of_ne (orient_ne_zero_of_gen hgen hxQ hyQ hzQ hxy hyz hxz) with h | h
  · exact step x z y w (by rw [hQeq]; ext v; simp; tauto) hxz hxy hxw hyz.symm hzw hyw
      (by linarith [orient_swap23 x y z])
  · exact step x y z w hQeq hxy hxz hxw hyz hyw hzw h

private lemma three_cones_bij {S : Finset P2} {p a b c h1 h2 h3 : P2}
    (hgen : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → v ≠ w → u ≠ w → ¬ Collinear ℝ ({u, v, w} : Set P2))
    (hpS : p ∈ S) (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S)
    (hh1 : h1 ∈ extPts S) (hh2 : h2 ∈ extPts S) (hh3 : h3 ∈ extPts S)
    (h12 : h1 ≠ h2) (h13 : h1 ≠ h3) (h23 : h2 ≠ h3)
    (hp_nh1 : p ≠ h1) (hp_nh2 : p ≠ h2) (hp_nh3 : p ≠ h3)
    (ha_nh1 : a ≠ h1) (ha_nh2 : a ≠ h2) (ha_nh3 : a ≠ h3)
    (hb_nh1 : b ≠ h1) (hb_nh2 : b ≠ h2) (hb_nh3 : b ≠ h3)
    (hc_nh1 : c ≠ h1) (hc_nh2 : c ≠ h2) (hc_nh3 : c ≠ h3)
    (hptri : inTri p a b c) :
    (∃ T ⊆ S, T.card = 5 ∧ ConvexIndependent ℝ ((↑) : (↑T : Set P2) → P2)) ∨
    (∃ u ∈ ({h1, h2, h3} : Finset P2), inCone u p a b ∧
      ∀ v ∈ ({h1, h2, h3} : Finset P2), inCone v p a b → v = u) ∧
    (∃ u ∈ ({h1, h2, h3} : Finset P2), inCone u p b c ∧
      ∀ v ∈ ({h1, h2, h3} : Finset P2), inCone v p b c → v = u) ∧
    (∃ u ∈ ({h1, h2, h3} : Finset P2), inCone u p c a ∧
      ∀ v ∈ ({h1, h2, h3} : Finset P2), inCone v p c a → v = u) := by
  classical
  have hh1S : h1 ∈ S := (Finset.mem_filter.mp hh1).1
  have hh2S : h2 ∈ S := (Finset.mem_filter.mp hh2).1
  have hh3S : h3 ∈ S := (Finset.mem_filter.mp hh3).1
  have hpab : 0 < orient p a b := by linarith [orient_cycle a b p, orient_cycle b p a, hptri.1]
  have hpbc : 0 < orient p b c := by linarith [orient_cycle b c p, orient_cycle c p b, hptri.2.1]
  have hpca : 0 < orient p c a := by linarith [orient_cycle c a p, orient_cycle a p c, hptri.2.2]
  have hpa : p ≠ a := fun e => by rw [e] at hpab; linarith [orient_self_left a b]
  have hpb : p ≠ b := fun e => by rw [e] at hpbc; linarith [orient_self_left b c]
  have hpc : p ≠ c := fun e => by rw [e] at hpca; linarith [orient_self_left c a]
  have hc1 := cone_partition hptri
    (orient_ne_zero_of_gen hgen hpS haS hh1S hpa ha_nh1 hp_nh1)
    (orient_ne_zero_of_gen hgen hpS hbS hh1S hpb hb_nh1 hp_nh1)
    (orient_ne_zero_of_gen hgen hpS hcS hh1S hpc hc_nh1 hp_nh1)
  have hc2 := cone_partition hptri
    (orient_ne_zero_of_gen hgen hpS haS hh2S hpa ha_nh2 hp_nh2)
    (orient_ne_zero_of_gen hgen hpS hbS hh2S hpb hb_nh2 hp_nh2)
    (orient_ne_zero_of_gen hgen hpS hcS hh2S hpc hc_nh2 hp_nh2)
  have hc3 := cone_partition hptri
    (orient_ne_zero_of_gen hgen hpS haS hh3S hpa ha_nh3 hp_nh3)
    (orient_ne_zero_of_gen hgen hpS hbS hh3S hpb hb_nh3 hp_nh3)
    (orient_ne_zero_of_gen hgen hpS hcS hh3S hpc hc_nh3 hp_nh3)
  have hdisj12 : ∀ h, inCone h p a b → inCone h p b c → False := fun h ha hb => by
    linarith [ha.2, hb.1, orient_swap23 p b h]
  have hdisj23 : ∀ h, inCone h p b c → inCone h p c a → False := fun h hb hc => by
    linarith [hb.2, hc.1, orient_swap23 p c h]
  have hdisj31 : ∀ h, inCone h p c a → inCone h p a b → False := fun h hc ha => by
    linarith [hc.2, ha.1, orient_swap23 p a h]
  rcases hc1 with h1a | h1b | h1c <;> rcases hc2 with h2a | h2b | h2c <;> rcases hc3 with h3a | h3b | h3c
  · exact Or.inl (cone_pentagon hpS haS hbS hh1 hh2 h12 hpab h1a h2a)
  · exact Or.inl (cone_pentagon hpS haS hbS hh1 hh2 h12 hpab h1a h2a)
  · exact Or.inl (cone_pentagon hpS haS hbS hh1 hh2 h12 hpab h1a h2a)
  · exact Or.inl (cone_pentagon hpS haS hbS hh1 hh3 h13 hpab h1a h3a)
  · exact Or.inl (cone_pentagon hpS hbS hcS hh2 hh3 h23 hpbc h2b h3b)
  · exact Or.inr ⟨⟨h1, by simp, h1a, fun v hv hvc => by simp at hv; rcases hv with rfl|rfl|rfl; rfl; exact (hdisj12 _ hvc h2b).elim; exact (hdisj31 _ h3c hvc).elim⟩,
      ⟨h2, by simp, h2b, fun v hv hvc => by simp at hv; rcases hv with rfl|rfl|rfl; exact (hdisj12 _ h1a hvc).elim; rfl; exact (hdisj23 _ hvc h3c).elim⟩,
      ⟨h3, by simp, h3c, fun v hv hvc => by simp at hv; rcases hv with rfl|rfl|rfl; exact (hdisj31 _ hvc h1a).elim; exact (hdisj23 _ h2b hvc).elim; rfl⟩⟩
  · exact Or.inl (cone_pentagon hpS haS hbS hh1 hh3 h13 hpab h1a h3a)
  · exact Or.inr ⟨⟨h1, by simp, h1a, fun v hv hvc => by simp at hv; rcases hv with rfl|rfl|rfl; rfl; exact (hdisj31 _ h2c hvc).elim; exact (hdisj12 _ hvc h3b).elim⟩,
      ⟨h3, by simp, h3b, fun v hv hvc => by simp at hv; rcases hv with rfl|rfl|rfl; exact (hdisj12 _ h1a hvc).elim; exact (hdisj23 _ hvc h2c).elim; rfl⟩,
      ⟨h2, by simp, h2c, fun v hv hvc => by simp at hv; rcases hv with rfl|rfl|rfl; exact (hdisj31 _ hvc h1a).elim; rfl; exact (hdisj23 _ h3b hvc).elim⟩⟩
  · exact Or.inl (cone_pentagon hpS hcS haS hh2 hh3 h23 hpca h2c h3c)
  · exact Or.inl (cone_pentagon hpS haS hbS hh2 hh3 h23 hpab h2a h3a)
  · exact Or.inl (cone_pentagon hpS hbS hcS hh1 hh3 h13 hpbc h1b h3b)
  · exact Or.inr ⟨⟨h2, by simp, h2a, fun v hv hvc => by simp at hv; rcases hv with rfl|rfl|rfl; exact (hdisj12 _ hvc h1b).elim; rfl; exact (hdisj31 _ h3c hvc).elim⟩,
      ⟨h1, by simp, h1b, fun v hv hvc => by simp at hv; rcases hv with rfl|rfl|rfl; rfl; exact (hdisj12 _ h2a hvc).elim; exact (hdisj23 _ hvc h3c).elim⟩,
      ⟨h3, by simp, h3c, fun v hv hvc => by simp at hv; rcases hv with rfl|rfl|rfl; exact (hdisj23 _ h1b hvc).elim; exact (hdisj31 _ hvc h2a).elim; rfl⟩⟩
  · exact Or.inl (cone_pentagon hpS hbS hcS hh1 hh2 h12 hpbc h1b h2b)
  · exact Or.inl (cone_pentagon hpS hbS hcS hh1 hh2 h12 hpbc h1b h2b)
  · exact Or.inl (cone_pentagon hpS hbS hcS hh1 hh2 h12 hpbc h1b h2b)
  · exact Or.inr ⟨⟨h3, by simp, h3a, fun v hv hvc => by simp at hv; rcases hv with rfl|rfl|rfl; exact (hdisj12 _ hvc h1b).elim; exact (hdisj31 _ h2c hvc).elim; rfl⟩,
      ⟨h1, by simp, h1b, fun v hv hvc => by simp at hv; rcases hv with rfl|rfl|rfl; rfl; exact (hdisj23 _ hvc h2c).elim; exact (hdisj12 _ h3a hvc).elim⟩,
      ⟨h2, by simp, h2c, fun v hv hvc => by simp at hv; rcases hv with rfl|rfl|rfl; exact (hdisj23 _ h1b hvc).elim; rfl; exact (hdisj31 _ hvc h3a).elim⟩⟩
  · exact Or.inl (cone_pentagon hpS hbS hcS hh1 hh3 h13 hpbc h1b h3b)
  · exact Or.inl (cone_pentagon hpS hcS haS hh2 hh3 h23 hpca h2c h3c)
  · exact Or.inl (cone_pentagon hpS haS hbS hh2 hh3 h23 hpab h2a h3a)
  · exact Or.inr ⟨⟨h2, by simp, h2a, fun v hv hvc => by simp at hv; rcases hv with rfl|rfl|rfl; exact (hdisj31 _ h1c hvc).elim; rfl; exact (hdisj12 _ hvc h3b).elim⟩,
      ⟨h3, by simp, h3b, fun v hv hvc => by simp at hv; rcases hv with rfl|rfl|rfl; exact (hdisj23 _ hvc h1c).elim; exact (hdisj12 _ h2a hvc).elim; rfl⟩,
      ⟨h1, by simp, h1c, fun v hv hvc => by simp at hv; rcases hv with rfl|rfl|rfl; rfl; exact (hdisj31 _ hvc h2a).elim; exact (hdisj23 _ h3b hvc).elim⟩⟩
  · exact Or.inl (cone_pentagon hpS hcS haS hh1 hh3 h13 hpca h1c h3c)
  · exact Or.inr ⟨⟨h3, by simp, h3a, fun v hv hvc => by simp at hv; rcases hv with rfl|rfl|rfl; exact (hdisj31 _ h1c hvc).elim; exact (hdisj12 _ hvc h2b).elim; rfl⟩,
      ⟨h2, by simp, h2b, fun v hv hvc => by simp at hv; rcases hv with rfl|rfl|rfl; exact (hdisj23 _ hvc h1c).elim; rfl; exact (hdisj12 _ h3a hvc).elim⟩,
      ⟨h1, by simp, h1c, fun v hv hvc => by simp at hv; rcases hv with rfl|rfl|rfl; rfl; exact (hdisj23 _ h2b hvc).elim; exact (hdisj31 _ hvc h3a).elim⟩⟩
  · exact Or.inl (cone_pentagon hpS hbS hcS hh2 hh3 h23 hpbc h2b h3b)
  · exact Or.inl (cone_pentagon hpS hcS haS hh1 hh3 h13 hpca h1c h3c)
  · exact Or.inl (cone_pentagon hpS hcS haS hh1 hh2 h12 hpca h1c h2c)
  · exact Or.inl (cone_pentagon hpS hcS haS hh1 hh2 h12 hpca h1c h2c)
  · exact Or.inl (cone_pentagon hpS hcS haS hh1 hh2 h12 hpca h1c h2c)

private lemma four_ext_pentagon {S : Finset P2} {p a b c : P2}
    (hgen : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → v ≠ w → u ≠ w → ¬ Collinear ℝ ({u, v, w} : Set P2))
    (hH1 : (extPts S).card = 4)
    (hpS : p ∈ S) (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S)
    (hpH : p ∉ extPts S) (haH : a ∉ extPts S) (hbH : b ∉ extPts S) (hcH : c ∉ extPts S)
    (hptri : inTri p a b c) :
    ∃ T ⊆ S, T.card = 5 ∧ ConvexIndependent ℝ ((↑) : (↑T : Set P2) → P2) := by
  classical
  have hpab : 0 < orient p a b := by linarith [orient_cycle2 a b p, hptri.1]
  have hpbc : 0 < orient p b c := by linarith [orient_cycle2 b c p, hptri.2.1]
  have hpca : 0 < orient p c a := by linarith [orient_cycle2 c a p, hptri.2.2]
  have hpa : p ≠ a := fun e => by rw [e] at hpab; linarith [orient_self_left a b]
  have hpb : p ≠ b := fun e => by rw [e] at hpbc; linarith [orient_self_left b c]
  have hpc : p ≠ c := fun e => by rw [e] at hpca; linarith [orient_self_left c a]
  set C1 := (extPts S).filter fun h => inCone h p a b
  set C2 := (extPts S).filter fun h => inCone h p b c
  set C3 := (extPts S).filter fun h => inCone h p c a
  have hcov : extPts S ⊆ C1 ∪ (C2 ∪ C3) := by
    intro h hh
    have hhS : h ∈ S := (Finset.mem_filter.mp hh).1
    have hph : p ≠ h := fun e => hpH (e ▸ hh)
    have hah : a ≠ h := fun e => haH (e ▸ hh)
    have hbh : b ≠ h := fun e => hbH (e ▸ hh)
    have hch : c ≠ h := fun e => hcH (e ▸ hh)
    rcases cone_partition hptri
      (orient_ne_zero_of_gen hgen hpS haS hhS hpa hah hph)
      (orient_ne_zero_of_gen hgen hpS hbS hhS hpb hbh hph)
      (orient_ne_zero_of_gen hgen hpS hcS hhS hpc hch hph) with hc | hc | hc
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hh, hc⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hh, hc⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hh, hc⟩))
  have hle := (Finset.card_le_card hcov).trans
    ((Finset.card_union_le C1 (C2 ∪ C3)).trans (Nat.add_le_add_left (Finset.card_union_le C2 C3) _))
  have hbig : 2 ≤ C1.card ∨ 2 ≤ C2.card ∨ 2 ≤ C3.card := by omega
  rcases hbig with h1 | h2 | h3
  · obtain ⟨h1', hh1', h2', hh2', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < C1.card)
    have h1f := Finset.mem_filter.mp hh1'; have h2f := Finset.mem_filter.mp hh2'
    exact cone_pentagon hpS haS hbS h1f.1 h2f.1 hne hpab h1f.2 h2f.2
  · obtain ⟨h1', hh1', h2', hh2', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < C2.card)
    have h1f := Finset.mem_filter.mp hh1'; have h2f := Finset.mem_filter.mp hh2'
    exact cone_pentagon hpS hbS hcS h1f.1 h2f.1 hne hpbc h1f.2 h2f.2
  · obtain ⟨h1', hh1', h2', hh2', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < C3.card)
    have h1f := Finset.mem_filter.mp hh1'; have h2f := Finset.mem_filter.mp hh2'
    exact cone_pentagon hpS hcS haS h1f.1 h2f.1 hne hpca h1f.2 h2f.2

private lemma tri_two_interior_oriented {S : Finset P2} {a b c x y h1 h2 h3 : P2}
    (hgen : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → v ≠ w → u ≠ w → ¬ Collinear ℝ ({u, v, w} : Set P2))
    (hH1 : extPts S = {h1, h2, h3}) (h12 : h1 ≠ h2) (h13 : h1 ≠ h3) (h23 : h2 ≠ h3)
    (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S) (hxS : x ∈ S) (hyS : y ∈ S)
    (haH : a ∉ extPts S) (hbH : b ∉ extPts S) (hcH : c ∉ extPts S)
    (hxH : x ∉ extPts S) (hyH : y ∉ extPts S)
    (hxtri : inTri x a b c) (hytri : inTri y a b c)
    (hxya : 0 < orient x y a) (hxyb : 0 < orient x y b) (hxyc : orient x y c < 0) :
    ∃ T ⊆ S, T.card = 5 ∧ ConvexIndependent ℝ ((↑) : (↑T : Set P2) → P2) := by
  classical
  have hh1 : h1 ∈ extPts S := by rw [hH1]; simp
  have hh2 : h2 ∈ extPts S := by rw [hH1]; simp
  have hh3 : h3 ∈ extPts S := by rw [hH1]; simp
  have hneH : ∀ p ∈ S, p ∉ extPts S → ∀ h ∈ extPts S, p ≠ h := fun p _ hp h hh e => hp (e ▸ hh)
  have hbij_x := three_cones_bij hgen hxS haS hbS hcS hh1 hh2 hh3 h12 h13 h23
    (hneH x hxS hxH h1 hh1) (hneH x hxS hxH h2 hh2) (hneH x hxS hxH h3 hh3)
    (hneH a haS haH h1 hh1) (hneH a haS haH h2 hh2) (hneH a haS haH h3 hh3)
    (hneH b hbS hbH h1 hh1) (hneH b hbS hbH h2 hh2) (hneH b hbS hbH h3 hh3)
    (hneH c hcS hcH h1 hh1) (hneH c hcS hcH h2 hh2) (hneH c hcS hcH h3 hh3) hxtri
  rcases hbij_x with hpent | ⟨⟨u1, hu1, hu1_xab, hu1_uniq⟩, ⟨u2, hu2, hu2_xbc, hu2_uniq⟩, ⟨u3, hu3, hu3_xca, _⟩⟩
  · exact hpent
  have hbij_y := three_cones_bij hgen hyS haS hbS hcS hh1 hh2 hh3 h12 h13 h23
    (hneH y hyS hyH h1 hh1) (hneH y hyS hyH h2 hh2) (hneH y hyS hyH h3 hh3)
    (hneH a haS haH h1 hh1) (hneH a haS haH h2 hh2) (hneH a haS haH h3 hh3)
    (hneH b hbS hbH h1 hh1) (hneH b hbS hbH h2 hh2) (hneH b hbS hbH h3 hh3)
    (hneH c hcS hcH h1 hh1) (hneH c hcS hcH h2 hh2) (hneH c hcS hcH h3 hh3) hytri
  rcases hbij_y with hpent | ⟨⟨v1, hv1, hv1_yab, hv1_uniq⟩, ⟨_, _, _, _⟩, ⟨v3, _, _, hv3_uniq⟩⟩
  · exact hpent
  have hxab : 0 < orient x a b := by linarith [orient_cycle2 a b x, hxtri.1]
  have hyab : 0 < orient y a b := by linarith [orient_cycle2 a b y, hytri.1]
  have hu1E : u1 ∈ extPts S := by rw [hH1]; exact hu1
  have hv1E : v1 ∈ extPts S := by rw [hH1]; exact hv1
  by_cases huv : u1 = v1
  · exact shared_cone_pentagon hxS hyS haS hbS hu1E hxya hxyb hxab hyab hu1_xab (huv ▸ hv1_yab)
  · exfalso
    have hxy : x ≠ y := fun e => by rw [e] at hxya; linarith [orient_self_left y a]
    have hu1S : u1 ∈ S := (Finset.mem_filter.mp hu1E).1
    have hv1S : v1 ∈ S := (Finset.mem_filter.mp hv1E).1
    have hab : a ≠ b := fun e => by rw [e] at hxab; linarith [orient_self_right x b]
    have hv1_ab : orient a b v1 < 0 := by
      have hne := orient_ne_zero_of_gen hgen haS hbS hv1S hab (hneH b hbS hbH v1 hv1E) (hneH a haS haH v1 hv1E)
      rcases lt_or_gt_of_ne hne with h | h
      · exact h
      · exfalso; apply ext_not_inTri hv1E hyS haS hbS
          (hneH y hyS hyH v1 hv1E).symm (hneH a haS haH v1 hv1E).symm (hneH b hbS hbH v1 hv1E).symm
        exact ⟨hv1_yab.1, h, by linarith [orient_cycle2 y v1 b, hv1_yab.2]⟩
    have hu1_ab : orient a b u1 < 0 := by
      have hne := orient_ne_zero_of_gen hgen haS hbS hu1S hab (hneH b hbS hbH u1 hu1E) (hneH a haS haH u1 hu1E)
      rcases lt_or_gt_of_ne hne with h | h
      · exact h
      · exfalso; apply ext_not_inTri hu1E hxS haS hbS
          (hneH x hxS hxH u1 hu1E).symm (hneH a haS haH u1 hu1E).symm (hneH b hbS hbH u1 hu1E).symm
        exact ⟨hu1_xab.1, h, by linarith [orient_cycle2 x u1 b, hu1_xab.2]⟩
    have hxav1 : 0 < orient x a v1 := by
      have h1 := orient_ext_x x y a b v1
      have hxay : orient x a y < 0 := by linarith [orient_swap23 x y a]
      nlinarith [hv1_yab.1]
    have hxa : x ≠ a := fun e => by rw [e] at hxab; linarith [orient_self_left a b]
    have hxb : x ≠ b := fun e => by rw [e] at hxab; linarith [orient_self_mid b a]
    have hxc : x ≠ c := fun e => by rw [e] at hxtri; linarith [orient_self_right b c, hxtri.2.1]
    have hya : y ≠ a := fun e => by rw [e] at hyab; linarith [orient_self_left a b]
    have hyb : y ≠ b := fun e => by rw [e] at hyab; linarith [orient_self_mid b a]
    have hyc : y ≠ c := fun e => by rw [e] at hytri; linarith [orient_self_right b c, hytri.2.1]
    have hv1_x : inCone v1 x b c := by
      rcases cone_partition hxtri
        (orient_ne_zero_of_gen hgen hxS haS hv1S hxa (hneH a haS haH v1 hv1E) (hneH x hxS hxH v1 hv1E))
        (orient_ne_zero_of_gen hgen hxS hbS hv1S hxb (hneH b hbS hbH v1 hv1E) (hneH x hxS hxH v1 hv1E))
        (orient_ne_zero_of_gen hgen hxS hcS hv1S hxc (hneH c hcS hcH v1 hv1E) (hneH x hxS hxH v1 hv1E)) with h | h | h
      · exact absurd (hu1_uniq v1 hv1 h).symm huv
      · exact h
      · exfalso; linarith [h.2, orient_swap23 x a v1]
    have hu1_y : inCone u1 y c a := by
      rcases cone_partition hytri
        (orient_ne_zero_of_gen hgen hyS haS hu1S hya (hneH a haS haH u1 hu1E) (hneH y hyS hyH u1 hu1E))
        (orient_ne_zero_of_gen hgen hyS hbS hu1S hyb (hneH b hbS hbH u1 hu1E) (hneH y hyS hyH u1 hu1E))
        (orient_ne_zero_of_gen hgen hyS hcS hu1S hyc (hneH c hcS hcH u1 hu1E) (hneH y hyS hyH u1 hu1E)) with h | h | h
      · exact absurd (hv1_uniq u1 hu1 h) huv
      · exfalso
        have hybu1 : orient y b u1 < 0 := by
          have h1 := orient_ext_y x y a b u1
          have hybx : 0 < orient y b x := by linarith [orient_cycle x y b]
          have hyba : orient y b a < 0 := by linarith [orient_swap23 y a b]
          nlinarith [hu1_xab.2]
        linarith [h.1]
      · exact h
    have hv1_eq_u2 : v1 = u2 := hu2_uniq v1 hv1 hv1_x
    have hu1_eq_v3 : u1 = v3 := hv3_uniq u1 hu1 hu1_y
    have hu3_ne_u1 : u3 ≠ u1 := fun e => by linarith [hu1_xab.1, (e ▸ hu3_xca).2, orient_swap23 x a u1]
    have hu3_ne_v1 : u3 ≠ v1 := fun e => by rw [hv1_eq_u2] at e; linarith [hu2_xbc.2, (e ▸ hu3_xca).1, orient_swap23 x c u2]
    have hu3E : u3 ∈ extPts S := by rw [hH1]; exact hu3
    have hu3S : u3 ∈ S := (Finset.mem_filter.mp hu3E).1
    have hu3_ybc : inCone u3 y b c := by
      rcases cone_partition hytri
        (orient_ne_zero_of_gen hgen hyS haS hu3S hya (hneH a haS haH u3 hu3E) (hneH y hyS hyH u3 hu3E))
        (orient_ne_zero_of_gen hgen hyS hbS hu3S hyb (hneH b hbS hbH u3 hu3E) (hneH y hyS hyH u3 hu3E))
        (orient_ne_zero_of_gen hgen hyS hcS hu3S hyc (hneH c hcS hcH u3 hu3E) (hneH y hyS hyH u3 hu3E)) with h | h | h
      · exact absurd (hv1_uniq u3 hu3 h) hu3_ne_v1
      · exact h
      · exact absurd ((hv3_uniq u3 hu3 h).trans hu1_eq_v3.symm) hu3_ne_u1
    have hxyu1 : 0 < orient x y u1 := by nlinarith [orient_cone_lin x y a b u1, hu1_xab.1, hu1_xab.2]
    have hxyv1 : 0 < orient x y v1 := by
      have hlin := orient_cone_lin y x a b v1
      have hyxa : orient y x a < 0 := by linarith [orient_swap12 x y a]
      have hyxb : orient y x b < 0 := by linarith [orient_swap12 x y b]
      have hyxv1 : orient y x v1 < 0 := by nlinarith [hv1_yab.1, hv1_yab.2]
      linarith [orient_swap12 x y v1]
    have hH1_eq : extPts S = {u1, v1, u3} := by
      have hsub : ({u1, v1, u3} : Finset P2) ⊆ {h1, h2, h3} := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with e | e | e <;> rw [e] <;> assumption
      have hc3 : ({u1, v1, u3} : Finset P2).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huv, hu3_ne_u1.symm]),
            Finset.card_insert_of_notMem (by simp [hu3_ne_v1.symm]), Finset.card_singleton]
      have hh3c : ({h1, h2, h3} : Finset P2).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
            Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      rw [hH1]; exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hxyu3 : orient x y u3 < 0 := by
      have hne := orient_ne_zero_of_gen hgen hxS hyS hu3S hxy (hneH y hyS hyH u3 hu3E) (hneH x hxS hxH u3 hu3E)
      rcases lt_or_gt_of_ne hne with h | h
      · exact h
      · exfalso
        have hc_conv : c ∈ convexHull ℝ (({u1, v1, u3} : Finset P2) : Set P2) := by
          rw [← hH1_eq, convexHull_extPts_eq]; exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hcS)
        apply not_mem_conv_of_orient_lt (p := x) (q := y) _ hc_conv
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with e | e | e <;> rw [e] <;> linarith
    apply ext_not_inTri hu3E hyS hxS hcS
      (hneH y hyS hyH u3 hu3E).symm (hneH x hxS hxH u3 hu3E).symm (hneH c hcS hcH u3 hu3E).symm
    exact ⟨by linarith [orient_swap12 x y u3], hu3_xca.1, by linarith [orient_cycle2 y u3 c, hu3_ybc.2]⟩

private lemma tri_two_interior_pentagon {S : Finset P2} {a b c x y h1 h2 h3 : P2}
    (hgen : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → v ≠ w → u ≠ w → ¬ Collinear ℝ ({u, v, w} : Set P2))
    (hH1 : extPts S = {h1, h2, h3}) (h12 : h1 ≠ h2) (h13 : h1 ≠ h3) (h23 : h2 ≠ h3)
    (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S) (hxS : x ∈ S) (hyS : y ∈ S)
    (haH : a ∉ extPts S) (hbH : b ∉ extPts S) (hcH : c ∉ extPts S)
    (hxH : x ∉ extPts S) (hyH : y ∉ extPts S)
    (hxy : x ≠ y) (hxtri : inTri x a b c) (hytri : inTri y a b c) :
    ∃ T ⊆ S, T.card = 5 ∧ ConvexIndependent ℝ ((↑) : (↑T : Set P2) → P2) := by
  have hxa : x ≠ a := fun e => by rw [e] at hxtri; linarith [orient_self_mid a b, hxtri.1]
  have hxb : x ≠ b := fun e => by rw [e] at hxtri; linarith [orient_self_right a b, hxtri.1]
  have hxc : x ≠ c := fun e => by rw [e] at hxtri; linarith [orient_self_right b c, hxtri.2.1]
  have hya : y ≠ a := fun e => by rw [e] at hytri; linarith [orient_self_mid a b, hytri.1]
  have hyb : y ≠ b := fun e => by rw [e] at hytri; linarith [orient_self_right a b, hytri.1]
  have hyc : y ≠ c := fun e => by rw [e] at hytri; linarith [orient_self_right b c, hytri.2.1]
  have ha := orient_ne_zero_of_gen hgen hxS hyS haS hxy hya hxa
  have hb := orient_ne_zero_of_gen hgen hxS hyS hbS hxy hyb hxb
  have hc := orient_ne_zero_of_gen hgen hxS hyS hcS hxy hyc hxc
  have hwt : orient a b c * orient x y x =
      orient b c x * orient x y a + orient c a x * orient x y b + orient a b x * orient x y c :=
    orient_weighted_tri x y a b c x
  rw [orient_self_mid, mul_zero] at hwt
  rcases lt_or_gt_of_ne ha with ha' | ha' <;>
  rcases lt_or_gt_of_ne hb with hb' | hb' <;>
  rcases lt_or_gt_of_ne hc with hc' | hc'
  · exfalso; nlinarith [hxtri.1, hxtri.2.1, hxtri.2.2]
  · exact tri_two_interior_oriented hgen hH1 h12 h13 h23 haS hbS hcS hyS hxS
      haH hbH hcH hyH hxH hytri hxtri
      (by linarith [orient_swap12 x y a]) (by linarith [orient_swap12 x y b]) (by linarith [orient_swap12 x y c])
  · exact tri_two_interior_oriented hgen hH1 h12 h13 h23 hcS haS hbS hyS hxS
      hcH haH hbH hyH hxH ⟨hytri.2.2, hytri.1, hytri.2.1⟩ ⟨hxtri.2.2, hxtri.1, hxtri.2.1⟩
      (by linarith [orient_swap12 x y c]) (by linarith [orient_swap12 x y a]) (by linarith [orient_swap12 x y b])
  · exact tri_two_interior_oriented hgen hH1 h12 h13 h23 hbS hcS haS hxS hyS
      hbH hcH haH hxH hyH ⟨hxtri.2.1, hxtri.2.2, hxtri.1⟩ ⟨hytri.2.1, hytri.2.2, hytri.1⟩
      hb' hc' ha'
  · exact tri_two_interior_oriented hgen hH1 h12 h13 h23 hbS hcS haS hyS hxS
      hbH hcH haH hyH hxH ⟨hytri.2.1, hytri.2.2, hytri.1⟩ ⟨hxtri.2.1, hxtri.2.2, hxtri.1⟩
      (by linarith [orient_swap12 x y b]) (by linarith [orient_swap12 x y c]) (by linarith [orient_swap12 x y a])
  · exact tri_two_interior_oriented hgen hH1 h12 h13 h23 hcS haS hbS hxS hyS
      hcH haH hbH hxH hyH ⟨hxtri.2.2, hxtri.1, hxtri.2.1⟩ ⟨hytri.2.2, hytri.1, hytri.2.1⟩
      hc' ha' hb'
  · exact tri_two_interior_oriented hgen hH1 h12 h13 h23 haS hbS hcS hxS hyS
      haH hbH hcH hxH hyH hxtri hytri ha' hb' hc'
  · exfalso; nlinarith [hxtri.1, hxtri.2.1, hxtri.2.2]

private lemma quad_bc_da_split {S : Finset P2} {a b c d x y h1 h2 h3 : P2}
    (hgen : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → v ≠ w → u ≠ w → ¬ Collinear ℝ ({u, v, w} : Set P2))
    (hH1 : extPts S = {h1, h2, h3}) (h12 : h1 ≠ h2) (h13 : h1 ≠ h3) (h23 : h2 ≠ h3)
    (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S) (hdS : d ∈ S) (hxS : x ∈ S) (hyS : y ∈ S)
    (haH : a ∉ extPts S) (hbH : b ∉ extPts S) (hcH : c ∉ extPts S) (hdH : d ∉ extPts S)
    (hxH : x ∉ extPts S) (hyH : y ∉ extPts S)
    (hx_abc : inTri x a b c) (hx_dab : inTri x d a b)
    (hy_bcd : inTri y b c d) (hy_cda : inTri y c d a)
    (hsplit : (0 < orient x y b ∧ 0 < orient x y c ∧ orient x y d < 0 ∧ orient x y a < 0) ∨
              (orient x y b < 0 ∧ orient x y c < 0 ∧ 0 < orient x y d ∧ 0 < orient x y a)) :
    ∃ T ⊆ S, T.card = 5 ∧ ConvexIndependent ℝ ((↑) : (↑T : Set P2) → P2) := by
  classical
  have hh1 : h1 ∈ extPts S := by rw [hH1]; simp
  have hh2 : h2 ∈ extPts S := by rw [hH1]; simp
  have hh3 : h3 ∈ extPts S := by rw [hH1]; simp
  have hneH : ∀ p ∈ S, p ∉ extPts S → ∀ h ∈ extPts S, p ≠ h := fun p _ hp h hh e => hp (e ▸ hh)
  rcases three_cones_bij hgen hxS haS hbS hcS hh1 hh2 hh3 h12 h13 h23
    (hneH x hxS hxH h1 hh1) (hneH x hxS hxH h2 hh2) (hneH x hxS hxH h3 hh3)
    (hneH a haS haH h1 hh1) (hneH a haS haH h2 hh2) (hneH a haS haH h3 hh3)
    (hneH b hbS hbH h1 hh1) (hneH b hbS hbH h2 hh2) (hneH b hbS hbH h3 hh3)
    (hneH c hcS hcH h1 hh1) (hneH c hcS hcH h2 hh2) (hneH c hcS hcH h3 hh3) hx_abc with hp | ⟨_, ⟨ux, hux, hux_bc, _⟩, _⟩
  · exact hp
  rcases three_cones_bij hgen hxS hdS haS hbS hh1 hh2 hh3 h12 h13 h23
    (hneH x hxS hxH h1 hh1) (hneH x hxS hxH h2 hh2) (hneH x hxS hxH h3 hh3)
    (hneH d hdS hdH h1 hh1) (hneH d hdS hdH h2 hh2) (hneH d hdS hdH h3 hh3)
    (hneH a haS haH h1 hh1) (hneH a haS haH h2 hh2) (hneH a haS haH h3 hh3)
    (hneH b hbS hbH h1 hh1) (hneH b hbS hbH h2 hh2) (hneH b hbS hbH h3 hh3) hx_dab with hp | ⟨⟨vx, hvx, hvx_da, _⟩, _, _⟩
  · exact hp
  rcases three_cones_bij hgen hyS hbS hcS hdS hh1 hh2 hh3 h12 h13 h23
    (hneH y hyS hyH h1 hh1) (hneH y hyS hyH h2 hh2) (hneH y hyS hyH h3 hh3)
    (hneH b hbS hbH h1 hh1) (hneH b hbS hbH h2 hh2) (hneH b hbS hbH h3 hh3)
    (hneH c hcS hcH h1 hh1) (hneH c hcS hcH h2 hh2) (hneH c hcS hcH h3 hh3)
    (hneH d hdS hdH h1 hh1) (hneH d hdS hdH h2 hh2) (hneH d hdS hdH h3 hh3) hy_bcd with hp | ⟨⟨uy, huy, huy_bc, _⟩, _, _⟩
  · exact hp
  rcases three_cones_bij hgen hyS hcS hdS haS hh1 hh2 hh3 h12 h13 h23
    (hneH y hyS hyH h1 hh1) (hneH y hyS hyH h2 hh2) (hneH y hyS hyH h3 hh3)
    (hneH c hcS hcH h1 hh1) (hneH c hcS hcH h2 hh2) (hneH c hcS hcH h3 hh3)
    (hneH d hdS hdH h1 hh1) (hneH d hdS hdH h2 hh2) (hneH d hdS hdH h3 hh3)
    (hneH a haS haH h1 hh1) (hneH a haS haH h2 hh2) (hneH a haS haH h3 hh3) hy_cda with hp | ⟨_, ⟨vy, hvy, hvy_da, _⟩, _⟩
  · exact hp
  have hxbc : 0 < orient x b c := by linarith [orient_cycle2 b c x, hx_abc.2.1]
  have hybc : 0 < orient y b c := by linarith [orient_cycle2 b c y, hy_bcd.1]
  have hxda : 0 < orient x d a := by linarith [orient_cycle2 d a x, hx_dab.1]
  have hyda : 0 < orient y d a := by linarith [orient_cycle2 d a y, hy_cda.2.1]
  rcases hsplit with ⟨hxyb, hxyc, hxyd, hxya⟩ | ⟨hxyb, hxyc, hxyd, hxya⟩
  · have hpos_ux : 0 < orient x y ux := by nlinarith [orient_cone_lin x y b c ux, hux_bc.1, hux_bc.2]
    have hneg_vx : orient x y vx < 0 := by nlinarith [orient_cone_lin x y d a vx, hvx_da.1, hvx_da.2]
    have hpos_uy : 0 < orient x y uy := by
      have h1 := orient_cone_lin y x b c uy
      have : orient y x b < 0 := by linarith [orient_swap12 x y b]
      have : orient y x c < 0 := by linarith [orient_swap12 x y c]
      have : orient y x uy < 0 := by nlinarith [huy_bc.1, huy_bc.2]
      linarith [orient_swap12 x y uy]
    have hneg_vy : orient x y vy < 0 := by
      have h1 := orient_cone_lin y x d a vy
      have : 0 < orient y x d := by linarith [orient_swap12 x y d]
      have : 0 < orient y x a := by linarith [orient_swap12 x y a]
      have : 0 < orient y x vy := by nlinarith [hvy_da.1, hvy_da.2]
      linarith [orient_swap12 x y vy]
    by_cases heq_u : ux = uy
    · exact shared_cone_pentagon hxS hyS hbS hcS (by rw [hH1]; exact hux)
        hxyb hxyc hxbc hybc hux_bc (heq_u ▸ huy_bc)
    · by_cases heq_v : vx = vy
      · exact shared_cone_pentagon hyS hxS hdS haS (by rw [hH1]; exact hvx)
          (by linarith [orient_swap12 x y d]) (by linarith [orient_swap12 x y a])
          hyda hxda (heq_v ▸ hvy_da) hvx_da
      · exfalso
        have hsub : ({ux, uy, vx, vy} : Finset P2) ⊆ {h1, h2, h3} := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with e | e | e | e <;> rw [e] <;> assumption
        have h1' : ux ≠ vx := fun e => by linarith [e ▸ hpos_ux]
        have h2' : ux ≠ vy := fun e => by linarith [e ▸ hpos_ux]
        have h3' : uy ≠ vx := fun e => by linarith [e ▸ hpos_uy]
        have h4' : uy ≠ vy := fun e => by linarith [e ▸ hpos_uy]
        have hc4 : ({ux, uy, vx, vy} : Finset P2).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [heq_u, h1', h2']),
              Finset.card_insert_of_notMem (by simp [h3', h4']),
              Finset.card_insert_of_notMem (by simp [heq_v]), Finset.card_singleton]
        have hc3 : ({h1, h2, h3} : Finset P2).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
        have hle := Finset.card_le_card hsub
        omega
  · have hneg_ux : orient x y ux < 0 := by nlinarith [orient_cone_lin x y b c ux, hux_bc.1, hux_bc.2]
    have hpos_vx : 0 < orient x y vx := by nlinarith [orient_cone_lin x y d a vx, hvx_da.1, hvx_da.2]
    have hneg_uy : orient x y uy < 0 := by
      have h1 := orient_cone_lin y x b c uy
      have : 0 < orient y x b := by linarith [orient_swap12 x y b]
      have : 0 < orient y x c := by linarith [orient_swap12 x y c]
      have : 0 < orient y x uy := by nlinarith [huy_bc.1, huy_bc.2]
      linarith [orient_swap12 x y uy]
    have hpos_vy : 0 < orient x y vy := by
      have h1 := orient_cone_lin y x d a vy
      have : orient y x d < 0 := by linarith [orient_swap12 x y d]
      have : orient y x a < 0 := by linarith [orient_swap12 x y a]
      have : orient y x vy < 0 := by nlinarith [hvy_da.1, hvy_da.2]
      linarith [orient_swap12 x y vy]
    by_cases heq_u : ux = uy
    · exact shared_cone_pentagon hyS hxS hbS hcS (by rw [hH1]; exact hux)
        (by linarith [orient_swap12 x y b]) (by linarith [orient_swap12 x y c])
        hybc hxbc (heq_u ▸ huy_bc) hux_bc
    · by_cases heq_v : vx = vy
      · exact shared_cone_pentagon hxS hyS hdS haS (by rw [hH1]; exact hvx)
          hxyd hxya hxda hyda hvx_da (heq_v ▸ hvy_da)
      · exfalso
        have hsub : ({ux, uy, vx, vy} : Finset P2) ⊆ {h1, h2, h3} := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with e | e | e | e <;> rw [e] <;> assumption
        have h1' : ux ≠ vx := fun e => by linarith [e ▸ hneg_ux]
        have h2' : ux ≠ vy := fun e => by linarith [e ▸ hneg_ux]
        have h3' : uy ≠ vx := fun e => by linarith [e ▸ hneg_uy]
        have h4' : uy ≠ vy := fun e => by linarith [e ▸ hneg_uy]
        have hc4 : ({ux, uy, vx, vy} : Finset P2).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [heq_u, h1', h2']),
              Finset.card_insert_of_notMem (by simp [h3', h4']),
              Finset.card_insert_of_notMem (by simp [heq_v]), Finset.card_singleton]
        have hc3 : ({h1, h2, h3} : Finset P2).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
        have hle := Finset.card_le_card hsub
        omega

private lemma quad_cross_oriented {S I : Finset P2} {a b c d x y h1 h2 h3 : P2}
    (hgen : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → v ≠ w → u ≠ w → ¬ Collinear ℝ ({u, v, w} : Set P2))
    (hH1 : extPts S = {h1, h2, h3}) (h12 : h1 ≠ h2) (h13 : h1 ≠ h3) (h23 : h2 ≠ h3)
    (hIS : I ⊆ S) (hxI : x ∈ I) (hyI : y ∈ I)
    (haE : a ∈ extPts I) (hbE : b ∈ extPts I) (hcE : c ∈ extPts I) (hdE : d ∈ extPts I)
    (haH : a ∉ extPts S) (hbH : b ∉ extPts S) (hcH : c ∉ extPts S) (hdH : d ∉ extPts S)
    (hxH : x ∉ extPts S) (hyH : y ∉ extPts S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (habc : 0 < orient a b c) (hbcd : 0 < orient b c d) (hcda : 0 < orient c d a) (hdab : 0 < orient d a b)
    (hxy : x ≠ y)
    (hx_abc : inTri x a b c) (hx_dab : inTri x d a b)
    (hy_bcd : inTri y b c d) (hy_cda : inTri y c d a) :
    ∃ T ⊆ S, T.card = 5 ∧ ConvexIndependent ℝ ((↑) : (↑T : Set P2) → P2) := by
  classical
  have haI : a ∈ I := (Finset.mem_filter.mp haE).1
  have hbI : b ∈ I := (Finset.mem_filter.mp hbE).1
  have hcI : c ∈ I := (Finset.mem_filter.mp hcE).1
  have hdI : d ∈ I := (Finset.mem_filter.mp hdE).1
  have haS : a ∈ S := hIS haI; have hbS : b ∈ S := hIS hbI
  have hcS : c ∈ S := hIS hcI; have hdS : d ∈ S := hIS hdI
  have hxS : x ∈ S := hIS hxI; have hyS : y ∈ S := hIS hyI
  have hxa : x ≠ a := fun e => by rw [e] at hx_abc; linarith [orient_self_mid a b, hx_abc.1]
  have hxb : x ≠ b := fun e => by rw [e] at hx_abc; linarith [orient_self_right a b, hx_abc.1]
  have hxc : x ≠ c := fun e => by rw [e] at hx_abc; linarith [orient_self_right b c, hx_abc.2.1]
  have hxd : x ≠ d := fun e => by rw [e] at hx_dab; linarith [orient_self_mid d a, hx_dab.1]
  have hya : y ≠ a := fun e => by rw [e] at hy_cda; linarith [orient_self_right d a, hy_cda.2.1]
  have hyb : y ≠ b := fun e => by rw [e] at hy_bcd; linarith [orient_self_mid b c, hy_bcd.1]
  have hyc : y ≠ c := fun e => by rw [e] at hy_bcd; linarith [orient_self_right b c, hy_bcd.1]
  have hyd : y ≠ d := fun e => by rw [e] at hy_bcd; linarith [orient_self_right c d, hy_bcd.2.1]
  have ha := orient_ne_zero_of_gen hgen hxS hyS haS hxy hya hxa
  have hb := orient_ne_zero_of_gen hgen hxS hyS hbS hxy hyb hxb
  have hc := orient_ne_zero_of_gen hgen hxS hyS hcS hxy hyc hxc
  have hd := orient_ne_zero_of_gen hgen hxS hyS hdS hxy hyd hxd
  have hwt : orient a b c * orient x y x =
      orient b c x * orient x y a + orient c a x * orient x y b + orient a b x * orient x y c :=
    orient_weighted_tri x y a b c x
  rw [orient_self_mid, mul_zero] at hwt
  have hdiag := orient_diag_lin x y a b c d
  have hOx := orient_quad_O_x' x y a b c d
  have hOy := orient_quad_O_y' x y a b c d
  rcases lt_or_gt_of_ne ha with ha' | ha' <;>
  rcases lt_or_gt_of_ne hb with hb' | hb' <;>
  rcases lt_or_gt_of_ne hc with hc' | hc' <;>
  rcases lt_or_gt_of_ne hd with hd' | hd'
  · exfalso; nlinarith [hx_abc.1, hx_abc.2.1, hx_abc.2.2]
  · exact three_one_quad_pentagon hIS hyI hxI haE hbE hcE hab hbc hac hxy.symm
      (by linarith [orient_swap12 x y a]) (by linarith [orient_swap12 x y b]) (by linarith [orient_swap12 x y c])
  · exact three_one_quad_pentagon hIS hyI hxI hdE haE hbE had.symm hab hbd.symm hxy.symm
      (by linarith [orient_swap12 x y d]) (by linarith [orient_swap12 x y a]) (by linarith [orient_swap12 x y b])
  · exfalso
    have hcx1 : orient a b c * (-orient d b x) * orient x y a < 0 :=
      mul_neg_of_pos_of_neg (mul_pos habc (by linarith [hx_dab.2.2, orient_swap12 d b x])) ha'
    have hcx2 : orient d a b * orient c a x * orient x y b < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hdab hx_abc.2.2) hb'
    have hcy1 : 0 < orient c d a * orient d b y * orient x y c :=
      mul_pos (mul_pos hcda hy_bcd.2.2) hc'
    have hcy2 : 0 < orient b c d * (-orient c a y) * orient x y d :=
      mul_pos (mul_pos hbcd (by linarith [hy_cda.2.2, orient_swap12 c a y])) hd'
    have hD1 : 0 < orient b c d * orient x y a + orient d a b * orient x y c := by nlinarith [hx_abc.1]
    have hD2 : orient b c d * orient x y a + orient d a b * orient x y c < 0 := by nlinarith [hy_cda.1]
    linarith
  · exact three_one_quad_pentagon hIS hyI hxI hcE hdE haE hcd had.symm hac.symm hxy.symm
      (by linarith [orient_swap12 x y c]) (by linarith [orient_swap12 x y d]) (by linarith [orient_swap12 x y a])
  · exfalso; nlinarith [hbcd, hdab, hcda, habc]
  · exact quad_bc_da_split hgen hH1 h12 h13 h23 haS hbS hcS hdS hxS hyS
      haH hbH hcH hdH hxH hyH hx_abc hx_dab hy_bcd hy_cda (Or.inl ⟨hb', hc', hd', ha'⟩)
  · exact three_one_quad_pentagon hIS hxI hyI hbE hcE hdE hbc hcd hbd hxy hb' hc' hd'
  · exact three_one_quad_pentagon hIS hyI hxI hbE hcE hdE hbc hcd hbd hxy.symm
      (by linarith [orient_swap12 x y b]) (by linarith [orient_swap12 x y c]) (by linarith [orient_swap12 x y d])
  · exact quad_bc_da_split hgen hH1 h12 h13 h23 haS hbS hcS hdS hxS hyS
      haH hbH hcH hdH hxH hyH hx_abc hx_dab hy_bcd hy_cda (Or.inr ⟨hb', hc', hd', ha'⟩)
  · exfalso; nlinarith [hbcd, hdab, hcda, habc]
  · exact three_one_quad_pentagon hIS hxI hyI hcE hdE haE hcd had.symm hac.symm hxy hc' hd' ha'
  · exfalso
    have hcx1 : 0 < orient a b c * (-orient d b x) * orient x y a :=
      mul_pos (mul_pos habc (by linarith [hx_dab.2.2, orient_swap12 d b x])) ha'
    have hcx2 : 0 < orient d a b * orient c a x * orient x y b :=
      mul_pos (mul_pos hdab hx_abc.2.2) hb'
    have hcy1 : orient c d a * orient d b y * orient x y c < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hcda hy_bcd.2.2) hc'
    have hcy2 : orient b c d * (-orient c a y) * orient x y d < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hbcd (by linarith [hy_cda.2.2, orient_swap12 c a y])) hd'
    have hD1 : 0 < orient b c d * orient x y a + orient d a b * orient x y c := by nlinarith [hy_cda.1]
    have hD2 : orient b c d * orient x y a + orient d a b * orient x y c < 0 := by nlinarith [hx_abc.1]
    linarith
  · exact three_one_quad_pentagon hIS hxI hyI hdE haE hbE had.symm hab hbd.symm hxy hd' ha' hb'
  · exact three_one_quad_pentagon hIS hxI hyI haE hbE hcE hab hbc hac hxy ha' hb' hc'
  · exfalso; nlinarith [hx_abc.1, hx_abc.2.1, hx_abc.2.2]

private lemma quad_two_interior_pentagon {S I : Finset P2} {a b c d x y h1 h2 h3 : P2}
    (hgen : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → v ≠ w → u ≠ w → ¬ Collinear ℝ ({u, v, w} : Set P2))
    (hH1 : extPts S = {h1, h2, h3}) (h12 : h1 ≠ h2) (h13 : h1 ≠ h3) (h23 : h2 ≠ h3)
    (hIS : I ⊆ S) (hH2 : extPts I = {a, b, c, d})
    (haH : a ∉ extPts S) (hbH : b ∉ extPts S) (hcH : c ∉ extPts S) (hdH : d ∉ extPts S)
    (hxI : x ∈ I) (hyI : y ∈ I) (hxH2 : x ∉ extPts I) (hyH2 : y ∉ extPts I)
    (hxH : x ∉ extPts S) (hyH : y ∉ extPts S) (hxy : x ≠ y)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (habc : 0 < orient a b c) (hbcd : 0 < orient b c d) (hcda : 0 < orient c d a) (hdab : 0 < orient d a b) :
    ∃ T ⊆ S, T.card = 5 ∧ ConvexIndependent ℝ ((↑) : (↑T : Set P2) → P2) := by
  classical
  have haE : a ∈ extPts I := by rw [hH2]; simp
  have hbE : b ∈ extPts I := by rw [hH2]; simp
  have hcE : c ∈ extPts I := by rw [hH2]; simp
  have hdE : d ∈ extPts I := by rw [hH2]; simp
  have haI : a ∈ I := (Finset.mem_filter.mp haE).1
  have hbI : b ∈ I := (Finset.mem_filter.mp hbE).1
  have hcI : c ∈ I := (Finset.mem_filter.mp hcE).1
  have hdI : d ∈ I := (Finset.mem_filter.mp hdE).1
  have haS : a ∈ S := hIS haI; have hbS : b ∈ S := hIS hbI
  have hcS : c ∈ S := hIS hcI; have hdS : d ∈ S := hIS hdI
  have hxS : x ∈ S := hIS hxI; have hyS : y ∈ S := hIS hyI
  have hxconv : x ∈ convexHull ℝ (({a, b, c, d} : Finset P2) : Set P2) := by
    rw [← hH2, convexHull_extPts_eq]; exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hxI)
  have hyconv : y ∈ convexHull ℝ (({a, b, c, d} : Finset P2) : Set P2) := by
    rw [← hH2, convexHull_extPts_eq]; exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hyI)
  have hneH2 : ∀ p ∈ I, p ∉ extPts I → ∀ q ∈ extPts I, p ≠ q := fun p _ hp q hq e => hp (e ▸ hq)
  have hxa := hneH2 x hxI hxH2 a haE; have hxb := hneH2 x hxI hxH2 b hbE
  have hxc := hneH2 x hxI hxH2 c hcE; have hxd := hneH2 x hxI hxH2 d hdE
  have hya := hneH2 y hyI hyH2 a haE; have hyb := hneH2 y hyI hyH2 b hbE
  have hyc := hneH2 y hyI hyH2 c hcE; have hyd := hneH2 y hyI hyH2 d hdE
  have habx : 0 < orient a b x := orient_pos_of_mem_conv hxconv (fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h'|h'|h'|h' <;> rw [h']
    · rw [orient_self_mid]
    · rw [orient_self_right]
    · exact habc.le
    · linarith [orient_cycle d a b]) (orient_ne_zero_of_gen hgen haS hbS hxS hab hxb.symm hxa.symm)
  have hbcx : 0 < orient b c x := orient_pos_of_mem_conv hxconv (fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h'|h'|h'|h' <;> rw [h']
    · linarith [orient_cycle a b c]
    · rw [orient_self_mid]
    · rw [orient_self_right]
    · exact hbcd.le) (orient_ne_zero_of_gen hgen hbS hcS hxS hbc hxc.symm hxb.symm)
  have hcdx : 0 < orient c d x := orient_pos_of_mem_conv hxconv (fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h'|h'|h'|h' <;> rw [h']
    · exact hcda.le
    · linarith [orient_cycle b c d]
    · rw [orient_self_mid]
    · rw [orient_self_right]) (orient_ne_zero_of_gen hgen hcS hdS hxS hcd hxd.symm hxc.symm)
  have hdax : 0 < orient d a x := orient_pos_of_mem_conv hxconv (fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h'|h'|h'|h' <;> rw [h']
    · rw [orient_self_right]
    · exact hdab.le
    · linarith [orient_cycle c d a]
    · rw [orient_self_mid]) (orient_ne_zero_of_gen hgen hdS haS hxS had.symm hxa.symm hxd.symm)
  have haby : 0 < orient a b y := orient_pos_of_mem_conv hyconv (fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h'|h'|h'|h' <;> rw [h']
    · rw [orient_self_mid]
    · rw [orient_self_right]
    · exact habc.le
    · linarith [orient_cycle d a b]) (orient_ne_zero_of_gen hgen haS hbS hyS hab hyb.symm hya.symm)
  have hbcy : 0 < orient b c y := orient_pos_of_mem_conv hyconv (fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h'|h'|h'|h' <;> rw [h']
    · linarith [orient_cycle a b c]
    · rw [orient_self_mid]
    · rw [orient_self_right]
    · exact hbcd.le) (orient_ne_zero_of_gen hgen hbS hcS hyS hbc hyc.symm hyb.symm)
  have hcdy : 0 < orient c d y := orient_pos_of_mem_conv hyconv (fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h'|h'|h'|h' <;> rw [h']
    · exact hcda.le
    · linarith [orient_cycle b c d]
    · rw [orient_self_mid]
    · rw [orient_self_right]) (orient_ne_zero_of_gen hgen hcS hdS hyS hcd hyd.symm hyc.symm)
  have hday : 0 < orient d a y := orient_pos_of_mem_conv hyconv (fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h'|h'|h'|h' <;> rw [h']
    · rw [orient_self_right]
    · exact hdab.le
    · linarith [orient_cycle c d a]
    · rw [orient_self_mid]) (orient_ne_zero_of_gen hgen hdS haS hyS had.symm hya.symm hyd.symm)
  have hcax := orient_ne_zero_of_gen hgen hcS haS hxS hac.symm hxa.symm hxc.symm
  have hcay := orient_ne_zero_of_gen hgen hcS haS hyS hac.symm hya.symm hyc.symm
  have hdbx := orient_ne_zero_of_gen hgen hdS hbS hxS hbd.symm hxb.symm hxd.symm
  have hdby := orient_ne_zero_of_gen hgen hdS hbS hyS hbd.symm hyb.symm hyd.symm
  rcases lt_or_gt_of_ne hcax with hcax' | hcax' <;>
  rcases lt_or_gt_of_ne hcay with hcay' | hcay' <;>
  rcases lt_or_gt_of_ne hdbx with hdbx' | hdbx' <;>
  rcases lt_or_gt_of_ne hdby with hdby' | hdby'
  · exact tri_two_interior_pentagon hgen hH1 h12 h13 h23 hcS hdS haS hxS hyS hcH hdH haH hxH hyH hxy
      ⟨hcdx, hdax, by linarith [orient_swap12 c a x]⟩ ⟨hcdy, hday, by linarith [orient_swap12 c a y]⟩
  · exact tri_two_interior_pentagon hgen hH1 h12 h13 h23 hcS hdS haS hxS hyS hcH hdH haH hxH hyH hxy
      ⟨hcdx, hdax, by linarith [orient_swap12 c a x]⟩ ⟨hcdy, hday, by linarith [orient_swap12 c a y]⟩
  · exact tri_two_interior_pentagon hgen hH1 h12 h13 h23 hcS hdS haS hxS hyS hcH hdH haH hxH hyH hxy
      ⟨hcdx, hdax, by linarith [orient_swap12 c a x]⟩ ⟨hcdy, hday, by linarith [orient_swap12 c a y]⟩
  · exact tri_two_interior_pentagon hgen hH1 h12 h13 h23 hcS hdS haS hxS hyS hcH hdH haH hxH hyH hxy
      ⟨hcdx, hdax, by linarith [orient_swap12 c a x]⟩ ⟨hcdy, hday, by linarith [orient_swap12 c a y]⟩
  · exact tri_two_interior_pentagon hgen hH1 h12 h13 h23 hdS haS hbS hxS hyS hdH haH hbH hxH hyH hxy
      ⟨hdax, habx, by linarith [orient_swap12 d b x]⟩ ⟨hday, haby, by linarith [orient_swap12 d b y]⟩
  · exact quad_cross_oriented hgen hH1 h12 h13 h23 hIS hyI hxI hbE hcE hdE haE
      hbH hcH hdH haH hyH hxH hbc hbd hab.symm hcd hac.symm had.symm hbcd hcda hdab habc hxy.symm
      ⟨hbcy, hcdy, hdby'⟩ ⟨haby, hbcy, hcay'⟩
      ⟨hcdx, hdax, by linarith [orient_swap12 c a x]⟩ ⟨hdax, habx, by linarith [orient_swap12 d b x]⟩
  · exact quad_cross_oriented hgen hH1 h12 h13 h23 hIS hyI hxI haE hbE hcE hdE
      haH hbH hcH hdH hyH hxH hab hac had hbc hbd hcd habc hbcd hcda hdab hxy.symm
      ⟨haby, hbcy, hcay'⟩ ⟨hday, haby, by linarith [orient_swap12 d b y]⟩
      ⟨hbcx, hcdx, hdbx'⟩ ⟨hcdx, hdax, by linarith [orient_swap12 c a x]⟩
  · exact tri_two_interior_pentagon hgen hH1 h12 h13 h23 hbS hcS hdS hxS hyS hbH hcH hdH hxH hyH hxy
      ⟨hbcx, hcdx, hdbx'⟩ ⟨hbcy, hcdy, hdby'⟩
  · exact tri_two_interior_pentagon hgen hH1 h12 h13 h23 hdS haS hbS hxS hyS hdH haH hbH hxH hyH hxy
      ⟨hdax, habx, by linarith [orient_swap12 d b x]⟩ ⟨hday, haby, by linarith [orient_swap12 d b y]⟩
  · exact quad_cross_oriented hgen hH1 h12 h13 h23 hIS hxI hyI haE hbE hcE hdE
      haH hbH hcH hdH hxH hyH hab hac had hbc hbd hcd habc hbcd hcda hdab hxy
      ⟨habx, hbcx, hcax'⟩ ⟨hdax, habx, by linarith [orient_swap12 d b x]⟩
      ⟨hbcy, hcdy, hdby'⟩ ⟨hcdy, hday, by linarith [orient_swap12 c a y]⟩
  · exact quad_cross_oriented hgen hH1 h12 h13 h23 hIS hxI hyI hbE hcE hdE haE
      hbH hcH hdH haH hxH hyH hbc hbd hab.symm hcd hac.symm had.symm hbcd hcda hdab habc hxy
      ⟨hbcx, hcdx, hdbx'⟩ ⟨habx, hbcx, hcax'⟩
      ⟨hcdy, hday, by linarith [orient_swap12 c a y]⟩ ⟨hday, haby, by linarith [orient_swap12 d b y]⟩
  · exact tri_two_interior_pentagon hgen hH1 h12 h13 h23 hbS hcS hdS hxS hyS hbH hcH hdH hxH hyH hxy
      ⟨hbcx, hcdx, hdbx'⟩ ⟨hbcy, hcdy, hdby'⟩
  · exact tri_two_interior_pentagon hgen hH1 h12 h13 h23 haS hbS hcS hxS hyS haH hbH hcH hxH hyH hxy
      ⟨habx, hbcx, hcax'⟩ ⟨haby, hbcy, hcay'⟩
  · exact tri_two_interior_pentagon hgen hH1 h12 h13 h23 haS hbS hcS hxS hyS haH hbH hcH hxH hyH hxy
      ⟨habx, hbcx, hcax'⟩ ⟨haby, hbcy, hcay'⟩
  · exact tri_two_interior_pentagon hgen hH1 h12 h13 h23 haS hbS hcS hxS hyS haH hbH hcH hxH hyH hxy
      ⟨habx, hbcx, hcax'⟩ ⟨haby, hbcy, hcay'⟩
  · exact tri_two_interior_pentagon hgen hH1 h12 h13 h23 haS hbS hcS hxS hyS haH hbH hcH hxH hyH hxy
      ⟨habx, hbcx, hcax'⟩ ⟨haby, hbcy, hcay'⟩

private lemma subset_ext_pentagon {S A : Finset P2} (hAS : A ⊆ S) (h5 : 5 ≤ (extPts A).card) :
    ∃ T ⊆ S, T.card = 5 ∧ ConvexIndependent ℝ ((↑) : (↑T : Set P2) → P2) := by
  classical
  obtain ⟨T, hTA, hT5⟩ := Finset.exists_subset_card_eq h5
  have hTS : T ⊆ S := (hTA.trans (Finset.filter_subset _ A)).trans hAS
  refine ⟨T, hTS, hT5, convexIndep_of_forall_not_mem T fun x hx => ?_⟩
  exact ext_not_mem_sub (hTA hx) (hTA.trans (Finset.filter_subset _ A))

end ES5Helpers

theorem solution (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hcard : S.card = 9)
    (hgen : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c →
      ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ T ⊆ S, T.card = 5 ∧
      ConvexIndependent ℝ ((↑) : (↑T : Set (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2)) := by
  classical
  let H1 := extPts S
  let I := S \ H1
  let H2 := extPts I
  let J := I \ H2
  have hH1S : H1 ⊆ S := Finset.filter_subset _ S
  have hIS : I ⊆ S := Finset.sdiff_subset
  have hH2I : H2 ⊆ I := Finset.filter_subset _ I
  have hgenI : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, a ≠ b → b ≠ c → a ≠ c → ¬ Collinear ℝ ({a, b, c} : Set P2) :=
    fun a ha b hb c hc hab hbc hac => hgen a (hIS ha) b (hIS hb) c (hIS hc) hab hbc hac
  by_cases h51 : 5 ≤ H1.card
  · exact subset_ext_pentagon (Finset.Subset.refl _) h51
  by_cases h52 : 5 ≤ H2.card
  · exact subset_ext_pentagon hIS h52
  have h31 : 3 ≤ H1.card := card_extPts_ge_three (by omega) hgen
  have hIcard : I.card = 9 - H1.card := by rw [Finset.card_sdiff_of_subset hH1S, hcard]
  have h32 : 3 ≤ H2.card := card_extPts_ge_three (by omega) hgenI
  have hJcard : J.card = I.card - H2.card := Finset.card_sdiff_of_subset hH2I
  have hH1_range : H1.card = 3 ∨ H1.card = 4 := by omega
  have hH2_range : H2.card = 3 ∨ H2.card = 4 := by omega
  rcases hH1_range with hH1_3 | hH1_4
  · -- |H1| = 3, |J| >= 2
    have hJ2 : 2 ≤ J.card := by omega
    obtain ⟨h1, s1, hh1, hEq1, hs1c⟩ := Finset.card_eq_succ.mp hH1_3
    obtain ⟨h2, s2, hh2, hEq2, hs2c⟩ := Finset.card_eq_succ.mp hs1c
    obtain ⟨h3, hEq3⟩ := Finset.card_eq_one.mp hs2c
    subst hEq3; subst hEq2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh1 hh2
    obtain ⟨x, hxJ, y, hyJ, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
    have hxI : x ∈ I := (Finset.mem_sdiff.mp hxJ).1
    have hxH2 : x ∉ H2 := (Finset.mem_sdiff.mp hxJ).2
    have hyI : y ∈ I := (Finset.mem_sdiff.mp hyJ).1
    have hyH2 : y ∉ H2 := (Finset.mem_sdiff.mp hyJ).2
    have hxH : x ∉ H1 := (Finset.mem_sdiff.mp hxI).2
    have hyH : y ∉ H1 := (Finset.mem_sdiff.mp hyI).2
    rcases hH2_range with hH2_3 | hH2_4
    · obtain ⟨a, t1, ha1, hEqA, ht1c⟩ := Finset.card_eq_succ.mp hH2_3
      obtain ⟨b, t2, hb1, hEqB, ht2c⟩ := Finset.card_eq_succ.mp ht1c
      obtain ⟨c, hEqC⟩ := Finset.card_eq_one.mp ht2c
      subst hEqC; subst hEqB
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha1 hb1
      have haE : a ∈ H2 := by rw [← hEqA]; simp
      have hbE : b ∈ H2 := by rw [← hEqA]; simp
      have hcE : c ∈ H2 := by rw [← hEqA]; simp
      have haI : a ∈ I := hH2I haE; have hbI : b ∈ I := hH2I hbE; have hcI : c ∈ I := hH2I hcE
      have haS : a ∈ S := hIS haI; have hbS : b ∈ S := hIS hbI; have hcS : c ∈ S := hIS hcI
      have hxS : x ∈ S := hIS hxI; have hyS : y ∈ S := hIS hyI
      have haH : a ∉ H1 := (Finset.mem_sdiff.mp haI).2
      have hbH : b ∉ H1 := (Finset.mem_sdiff.mp hbI).2
      have hcH : c ∉ H1 := (Finset.mem_sdiff.mp hcI).2
      have hneH2 : ∀ p ∈ I, p ∉ H2 → ∀ q ∈ H2, p ≠ q := fun p _ hp q hq e => hp (e ▸ hq)
      have hxa := hneH2 x hxI hxH2 a haE; have hxb := hneH2 x hxI hxH2 b hbE; have hxc := hneH2 x hxI hxH2 c hcE
      have hya := hneH2 y hyI hyH2 a haE; have hyb := hneH2 y hyI hyH2 b hbE; have hyc := hneH2 y hyI hyH2 c hcE
      have hxconv : x ∈ convexHull ℝ (({a, b, c} : Finset P2) : Set P2) := by
        rw [hEqA, convexHull_extPts_eq]; exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hxI)
      have hyconv : y ∈ convexHull ℝ (({a, b, c} : Finset P2) : Set P2) := by
        rw [hEqA, convexHull_extPts_eq]; exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hyI)
      rcases lt_or_gt_of_ne (orient_ne_zero_of_gen hgen haS hbS hcS ha1.1 hb1 ha1.2) with habc | habc
      · have habc' : 0 < orient a c b := by linarith [orient_swap23 a b c]
        have hx_tri : inTri x a c b :=
          ⟨orient_pos_of_mem_conv hxconv (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with h'|h'|h' <;> rw [h']
            · rw [orient_self_mid]
            · exact habc'.le
            · rw [orient_self_right]) (orient_ne_zero_of_gen hgen haS hcS hxS ha1.2 hxc.symm hxa.symm),
           orient_pos_of_mem_conv hxconv (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with h'|h'|h' <;> rw [h']
            · linarith [orient_cycle a c b]
            · rw [orient_self_right]
            · rw [orient_self_mid]) (orient_ne_zero_of_gen hgen hcS hbS hxS (Ne.symm hb1) hxb.symm hxc.symm),
           orient_pos_of_mem_conv hxconv (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with h'|h'|h' <;> rw [h']
            · rw [orient_self_right]
            · rw [orient_self_mid]
            · linarith [orient_cycle2 a c b]) (orient_ne_zero_of_gen hgen hbS haS hxS (Ne.symm ha1.1) hxa.symm hxb.symm)⟩
        have hy_tri : inTri y a c b :=
          ⟨orient_pos_of_mem_conv hyconv (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with h'|h'|h' <;> rw [h']
            · rw [orient_self_mid]
            · exact habc'.le
            · rw [orient_self_right]) (orient_ne_zero_of_gen hgen haS hcS hyS ha1.2 hyc.symm hya.symm),
           orient_pos_of_mem_conv hyconv (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with h'|h'|h' <;> rw [h']
            · linarith [orient_cycle a c b]
            · rw [orient_self_right]
            · rw [orient_self_mid]) (orient_ne_zero_of_gen hgen hcS hbS hyS (Ne.symm hb1) hyb.symm hyc.symm),
           orient_pos_of_mem_conv hyconv (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with h'|h'|h' <;> rw [h']
            · rw [orient_self_right]
            · rw [orient_self_mid]
            · linarith [orient_cycle2 a c b]) (orient_ne_zero_of_gen hgen hbS haS hyS (Ne.symm ha1.1) hya.symm hyb.symm)⟩
        exact tri_two_interior_pentagon hgen hEq1.symm hh1.1 hh1.2 hh2 haS hcS hbS hxS hyS
          haH hcH hbH hxH hyH hxy hx_tri hy_tri
      · have hx_tri : inTri x a b c :=
          ⟨orient_pos_of_mem_conv hxconv (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with h'|h'|h' <;> rw [h']
            · rw [orient_self_mid]
            · rw [orient_self_right]
            · exact habc.le) (orient_ne_zero_of_gen hgen haS hbS hxS ha1.1 hxb.symm hxa.symm),
           orient_pos_of_mem_conv hxconv (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with h'|h'|h' <;> rw [h']
            · linarith [orient_cycle a b c]
            · rw [orient_self_mid]
            · rw [orient_self_right]) (orient_ne_zero_of_gen hgen hbS hcS hxS hb1 hxc.symm hxb.symm),
           orient_pos_of_mem_conv hxconv (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with h'|h'|h' <;> rw [h']
            · rw [orient_self_right]
            · linarith [orient_cycle2 a b c]
            · rw [orient_self_mid]) (orient_ne_zero_of_gen hgen hcS haS hxS (Ne.symm ha1.2) hxa.symm hxc.symm)⟩
        have hy_tri : inTri y a b c :=
          ⟨orient_pos_of_mem_conv hyconv (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with h'|h'|h' <;> rw [h']
            · rw [orient_self_mid]
            · rw [orient_self_right]
            · exact habc.le) (orient_ne_zero_of_gen hgen haS hbS hyS ha1.1 hyb.symm hya.symm),
           orient_pos_of_mem_conv hyconv (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with h'|h'|h' <;> rw [h']
            · linarith [orient_cycle a b c]
            · rw [orient_self_mid]
            · rw [orient_self_right]) (orient_ne_zero_of_gen hgen hbS hcS hyS hb1 hyc.symm hyb.symm),
           orient_pos_of_mem_conv hyconv (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with h'|h'|h' <;> rw [h']
            · rw [orient_self_right]
            · linarith [orient_cycle2 a b c]
            · rw [orient_self_mid]) (orient_ne_zero_of_gen hgen hcS haS hyS (Ne.symm ha1.2) hya.symm hyc.symm)⟩
        exact tri_two_interior_pentagon hgen hEq1.symm hh1.1 hh1.2 hh2 haS hbS hcS hxS hyS
          haH hbH hcH hxH hyH hxy hx_tri hy_tri
    · have hhext : ∀ q ∈ H2, q ∉ convexHull ℝ ((H2.erase q : Finset P2) : Set P2) :=
        fun q hq => ext_not_mem_sub hq hH2I
      have hgenH2 : ∀ a ∈ H2, ∀ b ∈ H2, ∀ c ∈ H2, a ≠ b → b ≠ c → a ≠ c → ¬ Collinear ℝ ({a, b, c} : Set P2) :=
        fun a ha b hb c hc hab hbc hac => hgenI a (hH2I ha) b (hH2I hb) c (hH2I hc) hab hbc hac
      obtain ⟨a, b, c, d, hH2eq, hab, hac, had, hbc, hbd, hcd, habc, hbcd, hcda, hdab⟩ :=
        quad_ccw_order hH2_4 hhext hgenH2
      have haI : a ∈ I := hH2I (by rw [hH2eq]; simp)
      have hbI : b ∈ I := hH2I (by rw [hH2eq]; simp)
      have hcI : c ∈ I := hH2I (by rw [hH2eq]; simp)
      have hdI : d ∈ I := hH2I (by rw [hH2eq]; simp)
      exact quad_two_interior_pentagon hgen hEq1.symm hh1.1 hh1.2 hh2 hIS hH2eq
        (Finset.mem_sdiff.mp haI).2 (Finset.mem_sdiff.mp hbI).2 (Finset.mem_sdiff.mp hcI).2 (Finset.mem_sdiff.mp hdI).2
        hxI hyI hxH2 hyH2 hxH hyH hxy hab hac had hbc hbd hcd habc hbcd hcda hdab
  · -- |H1| = 4, |J| >= 1
    have hJ1 : 0 < J.card := by omega
    obtain ⟨p, hpJ⟩ := Finset.card_pos.mp hJ1
    have hpI : p ∈ I := (Finset.mem_sdiff.mp hpJ).1
    have hpH2 : p ∉ H2 := (Finset.mem_sdiff.mp hpJ).2
    have hpS : p ∈ S := hIS hpI
    have hpH : p ∉ H1 := (Finset.mem_sdiff.mp hpI).2
    rcases hH2_range with hH2_3 | hH2_4
    · obtain ⟨a, t1, ha1, hEqA, ht1c⟩ := Finset.card_eq_succ.mp hH2_3
      obtain ⟨b, t2, hb1, hEqB, ht2c⟩ := Finset.card_eq_succ.mp ht1c
      obtain ⟨c, hEqC⟩ := Finset.card_eq_one.mp ht2c
      subst hEqC; subst hEqB
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha1 hb1
      have haE : a ∈ H2 := by rw [← hEqA]; simp
      have hbE : b ∈ H2 := by rw [← hEqA]; simp
      have hcE : c ∈ H2 := by rw [← hEqA]; simp
      have haI : a ∈ I := hH2I haE; have hbI : b ∈ I := hH2I hbE; have hcI : c ∈ I := hH2I hcE
      have haS : a ∈ S := hIS haI; have hbS : b ∈ S := hIS hbI; have hcS : c ∈ S := hIS hcI
      have hneH2 : ∀ q ∈ H2, p ≠ q := fun q hq e => hpH2 (e ▸ hq)
      have hpa := hneH2 a haE; have hpb := hneH2 b hbE; have hpc := hneH2 c hcE
      have hpconv : p ∈ convexHull ℝ (({a, b, c} : Finset P2) : Set P2) := by
        rw [hEqA, convexHull_extPts_eq]; exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hpI)
      rcases lt_or_gt_of_ne (orient_ne_zero_of_gen hgen haS hbS hcS ha1.1 hb1 ha1.2) with habc | habc
      · have habc' : 0 < orient a c b := by linarith [orient_swap23 a b c]
        have htri : inTri p a c b :=
          ⟨orient_pos_of_mem_conv hpconv (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with h'|h'|h' <;> rw [h']
            · rw [orient_self_mid]
            · exact habc'.le
            · rw [orient_self_right]) (orient_ne_zero_of_gen hgen haS hcS hpS ha1.2 hpc.symm hpa.symm),
           orient_pos_of_mem_conv hpconv (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with h'|h'|h' <;> rw [h']
            · linarith [orient_cycle a c b]
            · rw [orient_self_right]
            · rw [orient_self_mid]) (orient_ne_zero_of_gen hgen hcS hbS hpS (Ne.symm hb1) hpb.symm hpc.symm),
           orient_pos_of_mem_conv hpconv (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with h'|h'|h' <;> rw [h']
            · rw [orient_self_right]
            · rw [orient_self_mid]
            · linarith [orient_cycle2 a c b]) (orient_ne_zero_of_gen hgen hbS haS hpS (Ne.symm ha1.1) hpa.symm hpb.symm)⟩
        exact four_ext_pentagon hgen hH1_4 hpS haS hcS hbS hpH
          (Finset.mem_sdiff.mp haI).2 (Finset.mem_sdiff.mp hcI).2 (Finset.mem_sdiff.mp hbI).2 htri
      · have htri : inTri p a b c :=
          ⟨orient_pos_of_mem_conv hpconv (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with h'|h'|h' <;> rw [h']
            · rw [orient_self_mid]
            · rw [orient_self_right]
            · exact habc.le) (orient_ne_zero_of_gen hgen haS hbS hpS ha1.1 hpb.symm hpa.symm),
           orient_pos_of_mem_conv hpconv (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with h'|h'|h' <;> rw [h']
            · linarith [orient_cycle a b c]
            · rw [orient_self_mid]
            · rw [orient_self_right]) (orient_ne_zero_of_gen hgen hbS hcS hpS hb1 hpc.symm hpb.symm),
           orient_pos_of_mem_conv hpconv (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with h'|h'|h' <;> rw [h']
            · rw [orient_self_right]
            · linarith [orient_cycle2 a b c]
            · rw [orient_self_mid]) (orient_ne_zero_of_gen hgen hcS haS hpS (Ne.symm ha1.2) hpa.symm hpc.symm)⟩
        exact four_ext_pentagon hgen hH1_4 hpS haS hbS hcS hpH
          (Finset.mem_sdiff.mp haI).2 (Finset.mem_sdiff.mp hbI).2 (Finset.mem_sdiff.mp hcI).2 htri
    · have hhext : ∀ q ∈ H2, q ∉ convexHull ℝ ((H2.erase q : Finset P2) : Set P2) :=
        fun q hq => ext_not_mem_sub hq hH2I
      have hgenH2 : ∀ a ∈ H2, ∀ b ∈ H2, ∀ c ∈ H2, a ≠ b → b ≠ c → a ≠ c → ¬ Collinear ℝ ({a, b, c} : Set P2) :=
        fun a ha b hb c hc hab hbc hac => hgenI a (hH2I ha) b (hH2I hb) c (hH2I hc) hab hbc hac
      obtain ⟨a, b, c, d, hH2eq, hab, hac, had, hbc, hbd, hcd, habc, hbcd, hcda, hdab⟩ :=
        quad_ccw_order hH2_4 hhext hgenH2
      have haE : a ∈ H2 := by rw [hH2eq]; simp
      have hbE : b ∈ H2 := by rw [hH2eq]; simp
      have hcE : c ∈ H2 := by rw [hH2eq]; simp
      have hdE : d ∈ H2 := by rw [hH2eq]; simp
      have haI : a ∈ I := hH2I haE; have hbI : b ∈ I := hH2I hbE
      have hcI : c ∈ I := hH2I hcE; have hdI : d ∈ I := hH2I hdE
      have haS : a ∈ S := hIS haI; have hbS : b ∈ S := hIS hbI
      have hcS : c ∈ S := hIS hcI; have hdS : d ∈ S := hIS hdI
      have haH : a ∉ H1 := (Finset.mem_sdiff.mp haI).2
      have hbH : b ∉ H1 := (Finset.mem_sdiff.mp hbI).2
      have hcH : c ∉ H1 := (Finset.mem_sdiff.mp hcI).2
      have hdH : d ∉ H1 := (Finset.mem_sdiff.mp hdI).2
      have hneH2 : ∀ q ∈ H2, p ≠ q := fun q hq e => hpH2 (e ▸ hq)
      have hpa := hneH2 a haE; have hpb := hneH2 b hbE; have hpc := hneH2 c hcE; have hpd := hneH2 d hdE
      have hpconv : p ∈ convexHull ℝ (({a, b, c, d} : Finset P2) : Set P2) := by
        rw [← hH2eq, convexHull_extPts_eq]; exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hpI)
      have habp : 0 < orient a b p := orient_pos_of_mem_conv hpconv (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with h'|h'|h'|h' <;> rw [h']
        · rw [orient_self_mid]
        · rw [orient_self_right]
        · exact habc.le
        · linarith [orient_cycle d a b]) (orient_ne_zero_of_gen hgen haS hbS hpS hab hpb.symm hpa.symm)
      have hbcp : 0 < orient b c p := orient_pos_of_mem_conv hpconv (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with h'|h'|h'|h' <;> rw [h']
        · linarith [orient_cycle a b c]
        · rw [orient_self_mid]
        · rw [orient_self_right]
        · exact hbcd.le) (orient_ne_zero_of_gen hgen hbS hcS hpS hbc hpc.symm hpb.symm)
      have hcdp : 0 < orient c d p := orient_pos_of_mem_conv hpconv (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with h'|h'|h'|h' <;> rw [h']
        · exact hcda.le
        · linarith [orient_cycle b c d]
        · rw [orient_self_mid]
        · rw [orient_self_right]) (orient_ne_zero_of_gen hgen hcS hdS hpS hcd hpd.symm hpc.symm)
      have hdap : 0 < orient d a p := orient_pos_of_mem_conv hpconv (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with h'|h'|h'|h' <;> rw [h']
        · rw [orient_self_right]
        · exact hdab.le
        · linarith [orient_cycle c d a]
        · rw [orient_self_mid]) (orient_ne_zero_of_gen hgen hdS haS hpS had.symm hpa.symm hpd.symm)
      rcases lt_or_gt_of_ne (orient_ne_zero_of_gen hgen hcS haS hpS hac.symm hpa.symm hpc.symm) with hcap | hcap
      · exact four_ext_pentagon hgen hH1_4 hpS hcS hdS haS hpH hcH hdH haH
          ⟨hcdp, hdap, by linarith [orient_swap12 c a p]⟩
      · exact four_ext_pentagon hgen hH1_4 hpS haS hbS hcS hpH haH hbH hcH
          ⟨habp, hbcp, hcap⟩
