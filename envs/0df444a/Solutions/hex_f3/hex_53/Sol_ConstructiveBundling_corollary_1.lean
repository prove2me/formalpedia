-- Prove2me | solution 1 for ConstructiveBundling.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:59:05.579113+00:00
-- url     : https://prove2.me/submissions/b6b40426-41d2-4fde-84bb-555db6c16811

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_c8.hex_a1.Def_ConstructiveBundling_Dominance

open ConstructiveBundling

variable {n : ℕ} {L H : ℝ} {f : ℝ → ℝ} {v : Bundle n → ℝ → ℝ}

private lemma pm (b : Bundle n) : pointMass b ∈ stdSimplex ℝ (Bundle n) := by
  constructor
  · intro i
    simp only [pointMass]
    split <;> norm_num
  · simp [pointMass]

@[simp] private lemma pmV (b : Bundle n) (t : ℝ) :
    lotteryVirtualValue L H f v (pointMass b) t = virtualValue L H f v b t := by
  simp [lotteryVirtualValue, pointMass]

private lemma mixV (a d : Bundle n → ℝ) (p q t : ℝ) :
    lotteryVirtualValue L H f v (p • a + q • d) t =
      p * lotteryVirtualValue L H f v a t + q * lotteryVirtualValue L H f v d t := by
  simp [lotteryVirtualValue, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

private lemma signMono : Monotone Real.sign := by
  intro x y h
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_neg hy]
    · norm_num
    · rw [Real.sign_of_pos hy]; norm_num
  · rcases h.eq_or_lt with rfl | hy
    · exact le_rfl
    · rw [Real.sign_of_pos hy]; norm_num
  · rw [Real.sign_of_pos hx, Real.sign_of_pos (hx.trans_le h)]

private lemma signLe {a b : ℝ} : Real.sign (a - b) ≤ 0 ↔ a ≤ b := by
  constructor
  · intro h
    by_contra! h'
    rw [Real.sign_of_pos (sub_pos.mpr h')] at h
    norm_num at h
  · intro h
    simpa using signMono (sub_nonpos.mpr h)

private lemma ends {a b : ℝ → ℝ} (h : SingleCrossingOn (fun t => a t - b t) (typeSpace L H))
    (hl : a L ≤ b L) (hh : a H ≤ b H) {t : ℝ} (ht : t ∈ typeSpace L H) : a t ≤ b t := by
  apply signLe.mp
  rcases h with h | h
  · exact (h ht (Set.right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2).trans (signLe.mpr hh)
  · exact (h (Set.left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1).trans (signLe.mpr hl)

private lemma pairMix {b c d : Bundle n} (hbc : c ≠ b) (hdc : c ≠ d)
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1)
    (h : ∀ t ∈ typeSpace L H, virtualValue L H f v c t ≤
      p * virtualValue L H f v b t + q * virtualValue L H f v d t) :
    VeryWeaklyDominatedBy L H f v {b, d} (pointMass c) := by
  refine ⟨_, convex_stdSimplex ℝ _ (pm b) (pm d) hp hq hs, ?_, ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [pointMass, hi.1, hi.2]
  · intro he
    have hh := congrFun he c
    simp [pointMass, hbc, hdc] at hh
  · intro t ht
    simpa only [pmV, mixV] using h t ht

private lemma bothBeat {b c d : Bundle n} (hbc : c ≠ b) (hdc : c ≠ d)
    (hsc : ∀ a ∈ stdSimplex ℝ (Bundle n), SingleCrossingOn
      (fun t => virtualValue L H f v c t - lotteryVirtualValue L H f v a t) (typeSpace L H))
    (hl : virtualValue L H f v c L ≤ virtualValue L H f v b L)
    (hh : virtualValue L H f v c H ≤ virtualValue L H f v d H)
    {t : ℝ} (ht : t ∈ typeSpace L H)
    (hb : virtualValue L H f v c t ≤ virtualValue L H f v b t)
    (hd : virtualValue L H f v c t ≤ virtualValue L H f v d t) :
    VeryWeaklyDominatedBy L H f v {b, d} (pointMass c) := by
  let F := virtualValue L H f v
  let A := F b L - F c L
  let B := F c H - F b H
  let C := F c L - F d L
  let D := F d H - F c H
  have ha : 0 ≤ A := sub_nonneg.mpr hl
  have hd' : 0 ≤ D := sub_nonneg.mpr hh
  by_cases hB : F c H ≤ F b H
  · apply pairMix hbc hdc 1 0 zero_le_one le_rfl (by norm_num)
    have h := hsc _ (pm b)
    simp only [pmV] at h
    intro s hs
    simpa using ends h hl hB hs
  by_cases hC : F c L ≤ F d L
  · apply pairMix hbc hdc 0 1 le_rfl zero_le_one (by norm_num)
    have h := hsc _ (pm d)
    simp only [pmV] at h
    intro s hs
    simpa using ends h hC hh hs
  have hbp : 0 < B := sub_pos.mpr (lt_of_not_ge hB)
  have hcp : 0 < C := sub_pos.mpr (lt_of_not_ge hC)
  let p := (C + D) / (A + B + (C + D))
  let q := (A + B) / (A + B + (C + D))
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have he : p + q = 1 := by unfold p q; field_simp <;> ring
  have heq : p * (A + B) = q * (C + D) := by unfold p q; ring
  let G := fun s => p * F b s + q * F d s
  have eq : F c L - G L = F c H - G H := by
    dsimp only [G]
    dsimp only [A, B, C, D] at heq
    linarith only [heq, congrArg (fun r => r * F c L) he, congrArg (fun r => r * F c H) he]
  have hsc' := hsc _ (convex_stdSimplex ℝ _ (pm b) (pm d) hp hq he)
  simp only [mixV, pmV] at hsc'
  change SingleCrossingOn (fun s => F c s - G s) _ at hsc'
  have hmid : F c t ≤ G t := by
    dsimp only [G, F]
    linarith only [mul_le_mul_of_nonneg_left hb hp, mul_le_mul_of_nonneg_left hd hq,
      congrArg (fun r => r * virtualValue L H f v c t) he]
  have hleft : F c L ≤ G L := by
    apply signLe.mp
    rcases hsc' with h | h
    · exact le_trans (h (Set.left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1) (signLe.mpr hmid)
    · rw [eq]
      exact le_trans (h ht (Set.right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2) (signLe.mpr hmid)
  apply pairMix hbc hdc p q hp hq he
  exact fun s hs => ends hsc' hleft (by linarith only [eq, hleft]) hs

private lemma contV (hS : Standing L H f v) (b : Bundle n) :
    ContinuousOn (virtualValue L H f v b) (typeSpace L H) := by
  have hF : ContinuousOn (cdf L f) (typeSpace L H) := by
    apply (intervalIntegral.continuousOn_primitive
      (hS.1.2.1.integrableOn_Icc (μ := MeasureTheory.volume))).congr
    intro x hx
    exact intervalIntegral.integral_of_le hx.1
  exact (hS.2.1.2 b).continuousOn.sub (((continuousOn_const.sub hF).div hS.1.2.1
    (fun x hx => (hS.1.2.2.1 x hx).ne')).mul
    ((hS.2.1.2 b).continuousOn_derivWithin (uniqueDiffOn_Icc hS.1.1) le_rfl))

private lemma coverMix (hS : Standing L H f v) (M : Finset (Bundle n)) (c : Bundle n)
    (hsc : ∀ a ∈ stdSimplex ℝ (Bundle n), SingleCrossingOn
      (fun t => virtualValue L H f v c t - lotteryVirtualValue L H f v a t) (typeSpace L H))
    (hc : ∀ t ∈ typeSpace L H, ∃ b ∈ M, b ≠ c ∧ virtualValue L H f v c t ≤ virtualValue L H f v b t) :
    VeryWeaklyDominatedBy L H f v M (pointMass c) := by
  classical
  let F := virtualValue L H f v
  let T := typeSpace L H
  let winners := fun s => M.filter fun b => b ≠ c ∧ F c s ≤ F b s
  let R := fun b => {t | t ∈ T ∧ F c t ≤ F b t}
  let U := fun s => ⋃ b ∈ winners s, R b
  have hcl (s : ℝ) : IsClosed (U s) := by
    exact isClosed_biUnion_finset (fun b _ => isClosed_Icc.isClosed_le (contV hS c) (contV hS b))
  have hin (s : ℝ) (hs : s ∈ T) : (T ∩ U s).Nonempty := by
    obtain ⟨b, hb, hne, he⟩ := hc s hs
    exact ⟨s, hs, Set.mem_iUnion₂.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hne, he⟩, hs, he⟩⟩
  have hl : L ∈ T := Set.left_mem_Icc.mpr hS.1.1.le
  have hh : H ∈ T := Set.right_mem_Icc.mpr hS.1.1.le
  have hcov : T ⊆ U L ∪ U H := by
    intro t ht
    obtain ⟨b, hb, hne, he⟩ := hc t ht
    have hs := hsc _ (pm b)
    simp only [pmV] at hs
    rcases hs with h | h
    · have e := signLe.mp ((h hl ht ht.1).trans (signLe.mpr he))
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hne, e⟩, ht, he⟩)
    · have e := signLe.mp ((h ht hh ht.2).trans (signLe.mpr he))
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hne, e⟩, ht, he⟩)
  obtain ⟨t, ht, htL, htH⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc _ _
    (hcl L) (hcl H) hcov (hin L hl) (hin H hh)
  obtain ⟨b, hb, _, heb⟩ := Set.mem_iUnion₂.mp htL
  obtain ⟨d, hd, _, hed⟩ := Set.mem_iUnion₂.mp htH
  obtain ⟨hbM, hbc, hbL⟩ := Finset.mem_filter.mp hb
  obtain ⟨hdM, hdc, hdH⟩ := Finset.mem_filter.mp hd
  obtain ⟨a, ha, hs, hne, hdom⟩ := bothBeat hbc.symm hdc.symm hsc hbL hdH ht heb hed
  refine ⟨a, ha, fun i hi => hs i ?_, hne, hdom⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro (rfl | rfl)
  · exact hi hbM
  · exact hi hdM

private lemma offMass {a : Bundle n → ℝ} {b : Bundle n}
    (ha : a ∈ stdSimplex ℝ (Bundle n)) (hne : a ≠ pointMass b) : ∃ i, i ≠ b ∧ 0 < a i := by
  by_contra! h
  have hz (i : Bundle n) (hi : i ≠ b) : a i = 0 := le_antisymm (h i hi) (ha.1 i)
  apply hne
  funext i
  by_cases hi : i = b
  · subst i
    have he := ha.2
    rw [Finset.sum_eq_single b (fun j _ hj => hz j hj) (by simp)] at he
    simp [pointMass, he]
  · simp [pointMass, hi, hz i hi]

private lemma domNever {b : Bundle n} (h : VeryWeaklyDominated L H f v (pointMass b)) :
    NeverStrictBestResponse L H f v b := by
  obtain ⟨a, ha, hne, hdom⟩ := h
  obtain ⟨i, hi, hp⟩ := offMass ha hne
  intro t ht
  by_contra! hn
  specialize hdom t ht
  rw [pmV] at hdom
  apply not_lt.mpr hdom
  calc
    _ < ∑ j, a j * virtualValue L H f v b t := by
      apply Finset.sum_lt_sum
      · intro j _
        apply mul_le_mul_of_nonneg_left _ (ha.1 j)
        by_cases hj : j = b
        · exact hj ▸ le_rfl
        · exact (hn j hj).le
      · exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left (hn i hi) hp⟩
    _ = _ := by rw [← Finset.sum_mul, ha.2, one_mul]

private lemma domIff (hS : Standing L H f v) (b : Bundle n)
    (h : ∀ a ∈ stdSimplex ℝ (Bundle n), SingleCrossingOn
      (fun t => virtualValue L H f v b t - lotteryVirtualValue L H f v a t) (typeSpace L H)) :
    NeverStrictBestResponse L H f v b ↔ VeryWeaklyDominated L H f v (pointMass b) := by
  refine ⟨fun hn => ?_, domNever⟩
  obtain ⟨a, ha, _, hne, hd⟩ := coverMix hS Finset.univ b h (fun t ht => by
    obtain ⟨i, hi, he⟩ := hn t ht
    exact ⟨i, Finset.mem_univ _, hi, he⟩)
  exact ⟨a, ha, hne, hd⟩

private lemma bundleSC (h : Assumption2 L H f v) (b : Bundle n)
    (a : Bundle n → ℝ) (ha : a ∈ stdSimplex ℝ (Bundle n)) :
    SingleCrossingOn (fun t => virtualValue L H f v b t - lotteryVirtualValue L H f v a t)
      (typeSpace L H) := by
  simpa only [pmV] using h _ (pm b) _ ha

theorem solution {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA2 : Assumption2 tlo thi f v) (b : Bundle n) :
    NeverStrictBestResponse tlo thi f v b ↔
      ∃ a ∈ stdSimplex ℝ (Bundle n), a ≠ pointMass b ∧ virtualValue tlo thi f v b thi ≤ lotteryVirtualValue tlo thi f v a thi ∧
        virtualValue tlo thi f v b tlo ≤ lotteryVirtualValue tlo thi f v a tlo := by
  rw [domIff hS b (bundleSC hA2 b)]
  constructor
  · rintro ⟨a, ha, hne, hd⟩
    simp only [pmV] at hd
    exact ⟨a, ha, hne, hd thi (Set.right_mem_Icc.mpr hS.1.1.le), hd tlo (Set.left_mem_Icc.mpr hS.1.1.le)⟩
  · rintro ⟨a, ha, hne, hh, hl⟩
    refine ⟨a, ha, hne, fun t ht => ?_⟩
    rw [pmV]
    exact ends (bundleSC hA2 b a ha) hl hh ht
