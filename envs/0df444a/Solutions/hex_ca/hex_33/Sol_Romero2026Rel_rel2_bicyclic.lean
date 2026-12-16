-- Prove2me | solution 1 for Romero2026Rel.rel2_bicyclic
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T18:44:28.787482+00:00
-- url     : https://prove2.me/submissions/200e15a5-0536-462a-9842-1c951f4e59be

import Definitions.hex_54.hex_13.Def_Romero2026Rel_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

open Set Filter Topology

namespace Romero2026Rel

/-- Proof of Lemma 5: `R_G^Ω(p) = ∑_k c_k(G) (1 - p)^k p^(N(G) - k)`. -/
theorem rel_eq_ck_sum {V : Type*} (S : Finset (Finset (Sym2 V))) (G : SimpleGraph V) (p : ℝ) :
    relΩ S G p = ∑ k ∈ Finset.range (S.card + 1), (ck S G k : ℝ) * (1 - p) ^ k * p ^ (S.card - k) := by
  classical
  unfold relΩ ck
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (S.card + 1)) (g := Finset.card)
    (fun A hA => by
      rw [Finset.mem_powerset] at hA
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_card hA)))]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_congr rfl (g := fun _ => (1 - p) ^ k * p ^ (S.card - k)) (fun A hA => by
      rw [Finset.mem_filter, Finset.mem_filter] at hA
      rw [hA.1.2])]
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  congr 2
  rw [Finset.powersetCard_eq_filter, Finset.filter_filter]

/-- Lemma 5: the `Ω`-reliability `R_G^Ω(p)` is a polynomial in `p`. -/
theorem lemma_rel_polynomial {V : Type*} (S : Finset (Finset (Sym2 V))) (G : SimpleGraph V) :
    ∃ q : Polynomial ℝ, ∀ p : ℝ, relΩ S G p = q.eval p := by
  classical
  refine ⟨∑ A ∈ S.powerset, if (afterShocks G A).Connected then
      (1 - Polynomial.X) ^ A.card * Polynomial.X ^ (S.card - A.card) else 0, fun p => ?_⟩
  unfold relΩ
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  split_ifs <;> simp

/-- Domination near `1` from the left, as a filter statement. -/
def DomNearOne (f g : Polynomial ℝ) : Prop := ∀ᶠ x in 𝓝[<] (1 : ℝ), g.eval x ≤ f.eval x

theorem domNearOne_total (f g : Polynomial ℝ) : DomNearOne f g ∨ DomNearOne g f := by
  by_cases h : f - g = 0
  · left
    have : f = g := sub_eq_zero.1 h
    subst this
    exact Filter.Eventually.of_forall (fun x => le_refl _)
  obtain ⟨q, hq, hdvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (f - g) h 1
  set k := Polynomial.rootMultiplicity 1 (f - g)
  have hq1 : q.eval 1 ≠ 0 := by
    intro h0
    exact hdvd (Polynomial.dvd_iff_isRoot.2 h0)
  -- `c x = (-1)^k q(x)` is continuous and nonzero at `1`
  have hcont : Continuous (fun x : ℝ => (-1) ^ k * q.eval x) :=
    continuous_const.mul (Polynomial.continuous q)
  have hdiff : ∀ x : ℝ, (f - g).eval x = (1 - x) ^ k * ((-1) ^ k * q.eval x) := by
    intro x
    rw [hq]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [← mul_assoc, ← mul_pow]
    ring_nf
  have hpos : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < (1 - x) ^ k := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact pow_pos (sub_pos.2 hx) k
  rcases lt_or_gt_of_ne (mul_ne_zero (pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)) hq1) with hc | hc
  · right
    have hev : ∀ᶠ x in 𝓝 (1 : ℝ), (-1) ^ k * q.eval x < 0 :=
      hcont.continuousAt.eventually (gt_mem_nhds hc)
    filter_upwards [hpos, nhdsWithin_le_nhds hev] with x h1 h2
    have : (f - g).eval x ≤ 0 := by
      rw [hdiff]; exact mul_nonpos_of_nonneg_of_nonpos h1.le h2.le
    simp only [Polynomial.eval_sub] at this
    linarith
  · left
    have hev : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < (-1) ^ k * q.eval x :=
      hcont.continuousAt.eventually (lt_mem_nhds hc)
    filter_upwards [hpos, nhdsWithin_le_nhds hev] with x h1 h2
    have : 0 ≤ (f - g).eval x := by
      rw [hdiff]; exact mul_nonneg h1.le h2.le
    simp only [Polynomial.eval_sub] at this
    linarith

theorem domNearOne_trans {f g h : Polynomial ℝ} (h1 : DomNearOne f g) (h2 : DomNearOne g h) :
    DomNearOne f h := by
  filter_upwards [h1, h2] with x a b
  exact b.trans a

theorem exists_domNearOne_max (P : Finset (Polynomial ℝ)) (hP : P.Nonempty) :
    ∃ f ∈ P, ∀ g ∈ P, DomNearOne f g := by
  induction hP using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨a, Finset.mem_singleton_self a, fun g hg => ?_⟩
    rw [Finset.mem_singleton] at hg
    subst hg
    exact Filter.Eventually.of_forall (fun x => le_refl _)
  | cons a s ha hs ih =>
    obtain ⟨f, hf, hfmax⟩ := ih
    rcases domNearOne_total f a with h | h
    · refine ⟨f, Finset.mem_cons.2 (Or.inr hf), fun g hg => ?_⟩
      rcases Finset.mem_cons.1 hg with rfl | hg
      · exact h
      · exact hfmax g hg
    · refine ⟨a, Finset.mem_cons_self a s, fun g hg => ?_⟩
      rcases Finset.mem_cons.1 hg with rfl | hg
      · exact Filter.Eventually.of_forall (fun x => le_refl _)
      · exact domNearOne_trans h (hfmax g hg)

theorem domNearOne_iff (f g : Polynomial ℝ) (h : DomNearOne f g) :
    ∃ δ > (0 : ℝ), ∀ x ∈ Ioo (1 - δ) 1, g.eval x ≤ f.eval x := by
  obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 h
  refine ⟨1 - l, sub_pos.2 hl, fun x hx => ?_⟩
  have : x ∈ Ioo l 1 := ⟨by linarith [hx.1], hx.2⟩
  exact hsub this

/-- Lemma 4: every nonempty finite set of real polynomials has a polynomial that dominates
every member on some left neighbourhood `(1 - δ, 1)` of `1`. -/
theorem lemma_polynomials (P : Finset (Polynomial ℝ)) (hP : P.Nonempty) :
    ∃ f ∈ P, ∀ g ∈ P, ∃ δ > (0 : ℝ), ∀ x ∈ Ioo (1 - δ) 1, g.eval x ≤ f.eval x := by
  obtain ⟨f, hf, hmax⟩ := exists_domNearOne_max P hP
  exact ⟨f, hf, fun g hg => domNearOne_iff f g (hmax g hg)⟩

/-- Theorem 6: for every nonempty class `𝒞_{n,m}` and every shock model `Ω` there is a locally
most `Ω`-reliable graph near `1` and a locally most `Ω`-reliable graph near `0`. -/
theorem thm_main (n m : ℕ) (Ω : SimpleGraph (Fin n) → Finset (Finset (Sym2 (Fin n))))
    (hne : (ConnClass n m).Nonempty) :
    (∃ G, LocallyMostRelNearOne n m Ω G) ∧ (∃ G, LocallyMostRelNearZero n m Ω G) := by
  classical
  set C := (ConnClass n m).toFinite.toFinset with hC
  have hCne : C.Nonempty := by
    obtain ⟨G, hG⟩ := hne
    exact ⟨G, (Set.Finite.mem_toFinset _).2 hG⟩
  let q : SimpleGraph (Fin n) → Polynomial ℝ := fun H => (lemma_rel_polynomial (Ω H) H).choose
  have hq : ∀ H p, relΩ (Ω H) H p = (q H).eval p := fun H p =>
    (lemma_rel_polynomial (Ω H) H).choose_spec p
  constructor
  · obtain ⟨f, hf, hmax⟩ := lemma_polynomials (C.image q) (hCne.image q)
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hf
    refine ⟨G, (Set.Finite.mem_toFinset _).1 hG, fun H hH => ?_⟩
    obtain ⟨δ, hδ, hle⟩ := hmax (q H)
      (Finset.mem_image.2 ⟨H, (Set.Finite.mem_toFinset _).2 hH, rfl⟩)
    exact ⟨δ, hδ, fun p hp => by rw [hq, hq]; exact hle p hp⟩
  · let r : SimpleGraph (Fin n) → Polynomial ℝ := fun H => (q H).comp (1 - Polynomial.X)
    have hr : ∀ H x, (r H).eval x = (q H).eval (1 - x) := fun H x => by
      simp [r, Polynomial.eval_comp]
    obtain ⟨f, hf, hmax⟩ := lemma_polynomials (C.image r) (hCne.image r)
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hf
    refine ⟨G, (Set.Finite.mem_toFinset _).1 hG, fun H hH => ?_⟩
    obtain ⟨δ, hδ, hle⟩ := hmax (r H)
      (Finset.mem_image.2 ⟨H, (Set.Finite.mem_toFinset _).2 hH, rfl⟩)
    refine ⟨δ, hδ, fun p hp => ?_⟩
    have h1 : 1 - p ∈ Ioo (1 - δ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have := hle (1 - p) h1
    rw [hr, hr, sub_sub_cancel] at this
    rw [hq, hq]
    exact this

/-! ## Counting lemmas for the model `Ω^{(2)}` -/

open Classical

section Counting

variable {n : ℕ}

/-- `Finset.mem_filter` with the decidability instance left to unification. -/
theorem mem_filter' {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p inst s a

/-- `Finset.mem_biUnion` with the decidability instance left to unification. -/
theorem mem_biUnion' {α β : Type*} {inst : DecidableEq β} {s : Finset α} {t : α → Finset β}
    {b : β} : b ∈ @Finset.biUnion α β inst s t ↔ ∃ a ∈ s, b ∈ t a :=
  @Finset.mem_biUnion α β s t inst b

theorem mem_shocks2 {G : SimpleGraph (Fin n)} {S : Finset (Sym2 (Fin n))} (h : S ∈ shocks2 G) :
    S.card = 2 ∧ ∀ x ∈ S, x ∈ G.edgeSet := by
  unfold shocks2 at h
  rw [mem_filter'] at h
  obtain ⟨-, e, f, he, hf, hef, -, rfl⟩ := h
  refine ⟨Finset.card_pair hef, fun x hx => ?_⟩
  rw [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> assumption

theorem not_mem_after {G : SimpleGraph (Fin n)} {A : Finset (Finset (Sym2 (Fin n)))}
    {S : Finset (Sym2 (Fin n))} (hS : S ∈ A) {x : Sym2 (Fin n)} (hx : x ∈ S) :
    x ∉ (afterShocks G A).edgeSet := by
  unfold afterShocks
  rw [SimpleGraph.edgeSet_deleteEdges]
  intro h
  exact h.2 (Finset.mem_coe.2 (mem_biUnion'.2 ⟨S, hS, hx⟩))

theorem after_sub (G : SimpleGraph (Fin n)) (A : Finset (Finset (Sym2 (Fin n)))) :
    (afterShocks G A).edgeSet ⊆ G.edgeSet := by
  intro x hx
  unfold afterShocks at hx
  rw [SimpleGraph.edgeSet_deleteEdges] at hx
  exact hx.1

theorem after_card {G : SimpleGraph (Fin n)} {A : Finset (Finset (Sym2 (Fin n)))}
    (X : Finset (Sym2 (Fin n)))
    (hX : ∀ x ∈ X, x ∈ G.edgeSet ∧ x ∉ (afterShocks G A).edgeSet) :
    (afterShocks G A).edgeSet.ncard + X.card ≤ G.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset X, ← Set.ncard_union_eq]
  · apply Set.ncard_le_ncard _ (Set.toFinite _)
    apply Set.union_subset (after_sub G A)
    intro x hx
    exact (hX x hx).1
  · rw [Set.disjoint_left]
    intro x h1 h2
    exact (hX x h2).2 h1

theorem conn_vert {G : SimpleGraph (Fin n)} {A : Finset (Finset (Sym2 (Fin n)))}
    (hc : (afterShocks G A).Connected) : n ≤ (afterShocks G A).edgeSet.ncard + 1 := by
  have h := hc.card_vert_le_card_edgeSet_add_one
  rwa [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq] at h

/-- A nonempty set of shocks removes at least two edges. -/
theorem disc_one {G : SimpleGraph (Fin n)} {A : Finset (Finset (Sym2 (Fin n)))}
    (hA : A ⊆ shocks2 G) (hne : A.Nonempty) (hc : (afterShocks G A).Connected) :
    n + 2 ≤ G.edgeSet.ncard + 1 := by
  obtain ⟨S, hS⟩ := hne
  have h1 := conn_vert hc
  have h2 := after_card (A := A) S (fun x hx => ⟨(mem_shocks2 (hA hS)).2 x hx, not_mem_after hS hx⟩)
  rw [(mem_shocks2 (hA hS)).1] at h2
  omega

theorem three_le_card_union {S T : Finset (Sym2 (Fin n))} (hS : S.card = 2) (hT : T.card = 2)
    (hST : S ≠ T) : 3 ≤ (S ∪ T).card := by
  by_contra hlt
  push Not at hlt
  have e1 : S = S ∪ T := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
  have e2 : T = S ∪ T := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
  exact hST (e1.trans e2.symm)

/-- Two distinct shocks remove at least three edges. -/
theorem disc_two {G : SimpleGraph (Fin n)} {A : Finset (Finset (Sym2 (Fin n)))}
    (hA : A ⊆ shocks2 G) (h2 : 2 ≤ A.card) (hc : (afterShocks G A).Connected) :
    n + 3 ≤ G.edgeSet.ncard + 1 := by
  obtain ⟨S, hS, T, hT, hST⟩ := Finset.one_lt_card.1 h2
  have h1 := conn_vert hc
  have h3 := after_card (A := A) (S ∪ T) (fun x hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · exact ⟨(mem_shocks2 (hA hS)).2 x hx, not_mem_after hS hx⟩
    · exact ⟨(mem_shocks2 (hA hT)).2 x hx, not_mem_after hT hx⟩)
  have h4 := three_le_card_union (mem_shocks2 (hA hS)).1 (mem_shocks2 (hA hT)).1 hST
  omega

theorem afterShocks_empty (G : SimpleGraph (Fin n)) : afterShocks G ∅ = G := by
  simp [afterShocks]

end Counting

/-- Proof of Theorem 8: for `G` in `𝒞_{n,m}` with `m ≤ n`, every nonempty set of shocks
disconnects `G`, so `R_G^{(2)}(p) = p^{N(G)}`. -/
theorem rel2_small (n m : ℕ) (G : SimpleGraph (Fin n)) (hG : G ∈ ConnClass n m) (hm : m ≤ n)
    (p : ℝ) : relΩ (shocks2 G) G p = p ^ numShocks2 G := by
  unfold relΩ numShocks2
  rw [Finset.sum_eq_single (∅ : Finset (Finset (Sym2 (Fin n))))]
  · rw [if_pos (by rw [afterShocks_empty]; exact hG.1)]
    simp
  · intro A hA hne
    rw [Finset.mem_powerset] at hA
    have hcon : ¬ (afterShocks G A).Connected := by
      intro hc
      have h1 := disc_one hA (Finset.nonempty_iff_ne_empty.2 hne) hc
      have h3 := hG.2
      omega
    rw [if_neg hcon]
  · intro h
    exact absurd (Finset.empty_mem_powerset _) h

/-- Proof of Theorem 8: for `m ≤ n`, a graph is uniformly most `2`-reliable in `𝒞_{n,m}` if and
only if it minimizes `N(G)` there. -/
theorem um2r_small_iff (n m : ℕ) (hm : m ≤ n) (G : SimpleGraph (Fin n)) :
    UniformlyMost2Rel n m G ↔
      G ∈ ConnClass n m ∧ ∀ H ∈ ConnClass n m, numShocks2 G ≤ numShocks2 H := by
  unfold UniformlyMost2Rel UniformlyMostRel
  constructor
  · rintro ⟨hG, h⟩
    refine ⟨hG, fun H hH => ?_⟩
    have := h (1 / 2) ⟨by norm_num, by norm_num⟩ H hH
    rw [rel2_small n m H hH hm, rel2_small n m G hG hm] at this
    exact (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).1 this
  · rintro ⟨hG, h⟩
    refine ⟨hG, fun p hp H hH => ?_⟩
    rw [rel2_small n m H hH hm, rel2_small n m G hG hm]
    exact pow_le_pow_of_le_one hp.1.le hp.2.le (h H hH)

theorem ck_eq_zero_of_two_le (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G ∈ ConnClass n (n + 1))
    (k : ℕ) (hk : 2 ≤ k) : ck (shocks2 G) G k = 0 := by
  unfold ck
  refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem (fun A hA => ?_))
  rw [mem_filter', Finset.mem_powersetCard] at hA
  have h1 := disc_two hA.1.1 (by omega) hA.2
  have h3 := hG.2
  omega

theorem ck_zero_eq_one {n : ℕ} (S : Finset (Finset (Sym2 (Fin n)))) (G : SimpleGraph (Fin n))
    (hc : G.Connected) : ck S G 0 = 1 := by
  unfold ck
  refine Finset.card_eq_one.2 ⟨∅, Finset.ext (fun A => ?_)⟩
  rw [mem_filter', Finset.mem_powersetCard, Finset.mem_singleton, Finset.card_eq_zero]
  constructor
  · exact fun h => h.1.2
  · rintro rfl
    exact ⟨⟨Finset.empty_subset _, rfl⟩, by rw [afterShocks_empty]; exact hc⟩

theorem ck_eq_zero_of_lt {V : Type*} (S : Finset (Finset (Sym2 V))) (G : SimpleGraph V) (k : ℕ)
    (hk : S.card < k) : ck S G k = 0 := by
  unfold ck
  rw [Finset.powersetCard_eq_empty.2 hk]
  rfl

/-- Proof of Theorem 11: for `G` in `𝒞_{n,n+1}`,
`R_G^{(2)}(p) = p^{N(G)} + c_1(G)(1 - p)p^{N(G) - 1}`. -/
theorem rel2_bicyclic_arch (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G ∈ ConnClass n (n + 1)) (p : ℝ) :
    relΩ (shocks2 G) G p = p ^ numShocks2 G + c1 G * (1 - p) * p ^ (numShocks2 G - 1) := by
  rw [rel_eq_ck_sum]
  unfold numShocks2 c1
  have e1 : ∑ k ∈ Finset.range ((shocks2 G).card + 1),
      (ck (shocks2 G) G k : ℝ) * (1 - p) ^ k * p ^ ((shocks2 G).card - k) =
      ∑ k ∈ Finset.range ((shocks2 G).card + 2),
      (ck (shocks2 G) G k : ℝ) * (1 - p) ^ k * p ^ ((shocks2 G).card - k) := by
    rw [Finset.sum_range_succ _ ((shocks2 G).card + 1),
      ck_eq_zero_of_lt (shocks2 G) G _ (by omega)]
    simp
  have e2 : ∑ k ∈ Finset.range 2,
      (ck (shocks2 G) G k : ℝ) * (1 - p) ^ k * p ^ ((shocks2 G).card - k) =
      ∑ k ∈ Finset.range ((shocks2 G).card + 2),
      (ck (shocks2 G) G k : ℝ) * (1 - p) ^ k * p ^ ((shocks2 G).card - k) := by
    apply Finset.sum_subset
    · intro k hk
      rw [Finset.mem_range] at hk ⊢
      omega
    · intro k _ hk
      rw [Finset.mem_range, not_lt] at hk
      rw [ck_eq_zero_of_two_le n G hG k hk]
      simp
  rw [e1, ← e2, Finset.sum_range_succ, Finset.sum_range_one, ck_zero_eq_one _ _ hG.1]
  simp

/-- Section 4: `N(G) = ∑_v C(d_G(v), 2)`. -/
theorem numShocks2_eq_sum_choose (n : ℕ) (G : SimpleGraph (Fin n)) :
    numShocks2 G = ∑ v, (deg G v).choose 2 := by
  have hdeg : ∀ v, deg G v = (G.incidenceFinset v).card := by
    intro v
    rw [SimpleGraph.card_incidenceFinset_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
    unfold deg
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have hset : shocks2 G =
      (Finset.univ : Finset (Fin n)).biUnion (fun v => (G.incidenceFinset v).powersetCard 2) := by
    ext T
    rw [Finset.mem_biUnion]
    constructor
    · intro hT
      unfold shocks2 at hT
      rw [mem_filter'] at hT
      obtain ⟨-, e, f, he, hf, hef, ⟨v, hve, hvf⟩, rfl⟩ := hT
      refine ⟨v, Finset.mem_univ v, ?_⟩
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => ?_, Finset.card_pair hef⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [SimpleGraph.mem_incidenceFinset]
      rcases hx with rfl | rfl
      · exact ⟨he, hve⟩
      · exact ⟨hf, hvf⟩
    · rintro ⟨v, -, hT⟩
      rw [Finset.mem_powersetCard] at hT
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hT.2
      have hx := hT.1 (Finset.mem_insert_self x {y})
      have hy := hT.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      rw [SimpleGraph.mem_incidenceFinset] at hx hy
      unfold shocks2
      rw [mem_filter']
      exact ⟨Finset.mem_univ _, x, y, hx.1, hy.1, hxy, ⟨v, hx.2, hy.2⟩, rfl⟩
  unfold numShocks2
  rw [hset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.card_powersetCard, hdeg]
  · intro v _ w _ hvw
    rw [Function.onFun, Finset.disjoint_left]
    intro T hTv hTw
    rw [Finset.mem_powersetCard] at hTv hTw
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hTv.2
    have hxv := hTv.1 (Finset.mem_insert_self x {y})
    have hyv := hTv.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have hxw := hTw.1 (Finset.mem_insert_self x {y})
    have hyw := hTw.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    rw [SimpleGraph.mem_incidenceFinset] at hxv hyv hxw hyw
    have ex : x = s(v, w) := (Sym2.mem_and_mem_iff hvw).1 ⟨hxv.2, hxw.2⟩
    have ey : y = s(v, w) := (Sym2.mem_and_mem_iff hvw).1 ⟨hyv.2, hyw.2⟩
    exact hxy (ex.trans ey.symm)

theorem choose_two_ge (d : ℕ) (hd : 3 ≤ d) : d ≤ d.choose 2 := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have h := Nat.choose_succ_succ' d 1
    rw [Nat.choose_one_right] at h
    have h2 : (d + 1).choose 2 = d + d.choose 2 := h
    omega

theorem choose_two_aux (d : ℕ) :
    0 ≤ ((d.choose 2 : ℕ) : ℤ) - d + 1 ∧ (((d.choose 2 : ℕ) : ℤ) - d + 1 = 0 ↔ d = 1 ∨ d = 2) := by
  rcases Nat.lt_or_ge d 3 with h | h
  · interval_cases d <;> decide
  · have := choose_two_ge d h
    refine ⟨by omega, ⟨fun h0 => by omega, fun h0 => by omega⟩⟩

/-- Lemma 7: every `G` in `𝒞_{n,m}` has `N(G) ≥ 2m - n`, with equality if and only if every
vertex has degree `1` or `2`. -/
theorem lemma_hand (n m : ℕ) (G : SimpleGraph (Fin n)) (hG : G ∈ ConnClass n m) :
    (2 * m - n : ℤ) ≤ numShocks2 G ∧
      ((numShocks2 G : ℤ) = 2 * m - n ↔ ∀ v, deg G v = 1 ∨ deg G v = 2) := by
  have hdeg : ∀ v, deg G v = G.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborSet_eq_degree]
    unfold deg
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have hsum : ∑ v, deg G v = 2 * m := by
    rw [Finset.sum_congr rfl (fun v _ => hdeg v), SimpleGraph.sum_degrees_eq_twice_card_edges,
      ← hG.2, Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset]
  have hsumZ : ∑ v, ((deg G v : ℕ) : ℤ) = 2 * m := by exact_mod_cast hsum
  have key : (numShocks2 G : ℤ) - (2 * m - n) =
      ∑ v, ((((deg G v).choose 2 : ℕ) : ℤ) - deg G v + 1) := by
    rw [numShocks2_eq_sum_choose, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsumZ]
    push_cast
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have hnn : ∀ v ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (((deg G v).choose 2 : ℕ) : ℤ) - deg G v + 1 :=
    fun v _ => (choose_two_aux (deg G v)).1
  refine ⟨?_, ?_⟩
  · have := Finset.sum_nonneg hnn
    linarith
  · rw [← sub_eq_zero, key, Finset.sum_eq_zero_iff_of_nonneg hnn]
    exact ⟨fun h v => (choose_two_aux (deg G v)).2.1 (h v (Finset.mem_univ v)),
      fun h v _ => (choose_two_aux (deg G v)).2.2 (h v)⟩

end Romero2026Rel

open Set Filter Topology

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Romero2026Rel in
theorem solution (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G ∈ ConnClass n (n + 1)) (p : ℝ) :
    relΩ (shocks2 G) G p = p ^ numShocks2 G + c1 G * (1 - p) * p ^ (numShocks2 G - 1) := by
  apply Romero2026Rel.rel2_bicyclic_arch <;> assumption
