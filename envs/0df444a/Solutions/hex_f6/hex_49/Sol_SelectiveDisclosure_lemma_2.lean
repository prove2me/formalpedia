-- Prove2me | solution 1 for SelectiveDisclosure.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:40:38.738531+00:00
-- url     : https://prove2.me/submissions/7c05146c-4d08-4ce0-ae4a-fd20e4d949d8

import Mathlib
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option warn.classDefReducibility false

namespace SelectiveDisclosure

namespace L2Aux

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-! ### The CPS as a measure on the power set -/

/-- every set of plays is measurable -/
def measPlay (Θ : Type*) : MeasurableSpace (Play Θ) := ⊤

attribute [local instance] measPlay

theorem mset (s : Set (Play Θ)) : MeasurableSet s := MeasurableSpace.measurableSet_top

/-- `ν B` as a measure. -/
noncomputable def cpsM {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    (B : Set (Play Θ)) (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) : Measure (Play Θ) :=
  Measure.ofMeasurable (fun s _ => ν B s) (hν.empty B hB hne)
    (fun f _ hd => hν.iUnion B hB hne f (fun i j hij => hd hij))

theorem cpsM_apply {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) (s : Set (Play Θ)) :
    cpsM hν B hB hne s = ν B s :=
  Measure.ofMeasurable_apply s (mset s)

theorem cps_union {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) {X Y : Set (Play Θ)}
    (hXY : Disjoint X Y) : ν B (X ∪ Y) = ν B X + ν B Y := by
  rw [← cpsM_apply hν hB hne, ← cpsM_apply hν hB hne, ← cpsM_apply hν hB hne]
  exact measure_union hXY (mset Y)

theorem cps_mono {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) {X Y : Set (Play Θ)}
    (hXY : X ⊆ Y) : ν B X ≤ ν B Y := by
  rw [← cpsM_apply hν hB hne, ← cpsM_apply hν hB hne]
  exact measure_mono hXY

theorem cps_le_one {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) (X : Set (Play Θ)) :
    ν B X ≤ 1 := by
  rw [← hν.univ B hB hne]; exact cps_mono hν hB hne (Set.subset_univ X)

theorem cps_eq_one {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) {C : Set (Play Θ)}
    (hBC : B ⊆ C) : ν B C = 1 :=
  le_antisymm (cps_le_one hν hB hne C) (hν.supported B hB hne ▸ cps_mono hν hB hne hBC)

theorem cps_inter {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) (C : Set (Play Θ)) :
    ν B C = ν B (C ∩ B) := by
  have h1 : ν B (C ∩ Bᶜ) = 0 := by
    have h2 : ν B (B ∪ (C ∩ Bᶜ)) = ν B B + ν B (C ∩ Bᶜ) :=
      cps_union hν hB hne (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx)
    have h3 : ν B (B ∪ (C ∩ Bᶜ)) ≤ 1 := cps_le_one hν hB hne _
    rw [h2, hν.supported B hB hne] at h3
    have h4 : ν B (C ∩ Bᶜ) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (cps_le_one hν hB hne _)
    by_contra hc
    have : 1 < 1 + ν B (C ∩ Bᶜ) := ENNReal.lt_add_right ENNReal.one_ne_top hc
    exact absurd h3 (not_le.2 this)
  conv_lhs => rw [← Set.inter_union_compl C B]
  rw [cps_union hν hB hne (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.2), h1, add_zero]

/-! ### Lists -/

theorem length_disclosed (hs : Hist Θ) (D : Finset ℕ) :
    (disclosed hs D).length ≤ hs.length := by
  cases hs with
  | nil => simp [disclosed]
  | cons x rest =>
    simp only [disclosed, List.length_cons, List.length_map, add_le_add_iff_right]
    exact (List.length_filter_le _ _).trans (List.length_zipIdx).le

theorem mem_of_mem_disclosed {hs : Hist Θ} {D : Finset ℕ} {x : Experiment Θ × ℕ}
    (hx : x ∈ disclosed hs D) : x ∈ hs := by
  cases hs with
  | nil => simp [disclosed] at hx
  | cons y rest =>
    simp only [disclosed, List.mem_cons, List.mem_map, List.mem_filter] at hx
    rcases hx with hx | ⟨z, ⟨hz, _⟩, rfl⟩
    · exact hx ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.fst_mem_of_mem_zipIdx hz)

theorem disclosed_eq_of_length {hs : Hist Θ} {D : Finset ℕ}
    (h : (disclosed hs D).length = hs.length) :
    disclosed hs D = hs ∧ ∀ i ∈ Finset.Icc 1 (hs.length - 1), i ∈ D := by
  cases hs with
  | nil => simp [disclosed]
  | cons y rest =>
    simp only [disclosed, List.length_cons, List.length_map, add_left_inj] at h
    have hall := List.length_filter_eq_length_iff.1 (h.trans List.length_zipIdx.symm)
    have hf := List.filter_eq_self.2 hall
    refine ⟨?_, ?_⟩
    · simp only [disclosed, hf, List.zipIdx_map_fst]
    · intro i hi
      simp only [List.length_cons, Nat.add_sub_cancel, Finset.mem_Icc] at hi
      obtain ⟨j, rfl⟩ : ∃ j, i = 1 + j := ⟨i - 1, by omega⟩
      have hmem : (rest[j]'(by omega), 1 + j) ∈ rest.zipIdx 1 := by
        rw [List.mk_add_mem_zipIdx_iff_getElem?]; simp
      simpa using hall _ hmem

/-! ### Positivity -/

theorem pmf_toReal_pos {X : Type*} (q : PMF X) {x : X} (hx : q x ≠ 0) : 0 < (q x).toReal :=
  ENNReal.toReal_pos hx (PMF.apply_ne_top q x)

theorem naiveLik_pos (E : Environment Θ A) (h : Hist Θ) (θ : Θ)
    (hh : ∀ x ∈ h, x.1 θ x.2 ≠ 0) : 0 < naiveLik E h θ := by
  unfold naiveLik Environment.π0
  refine mul_pos (pmf_toReal_pos _ (E.prior_pos θ)) (List.prod_pos ?_)
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨x, hx, rfl⟩ := ha
  exact pmf_toReal_pos _ (hh x hx)

theorem naiveLik_nonneg (E : Environment Θ A) (h : Hist Θ) (θ : Θ) : 0 ≤ naiveLik E h θ := by
  unfold naiveLik
  refine mul_nonneg ENNReal.toReal_nonneg (List.prod_nonneg ?_)
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨x, _, rfl⟩ := ha
  exact ENNReal.toReal_nonneg

/-! ### Odds propagation -/

theorem odds_step {ν : ConditionalLaw (Play Θ)} {X Y X' Y' : Set (Play Θ)}
    {qx qy Qx Qy : ENNReal} (hodd : OddsCond ν X Y X' Y' qx qy)
    (hIH : ν (X ∪ Y) X * Qy = ν (X ∪ Y) Y * Qx)
    (hsum : ν (X ∪ Y) X + ν (X ∪ Y) Y = 1) (hQx : Qx ≠ 0) :
    ν (X' ∪ Y') X' * (Qy * qy) = ν (X' ∪ Y') Y' * (Qx * qx) := by
  unfold OddsCond at hodd
  set a := ν (X ∪ Y) X
  set b := ν (X ∪ Y) Y
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha, zero_mul] at hIH
    have hb : b = 0 := by
      rcases mul_eq_zero.1 hIH.symm with h | h
      · exact h
      · exact absurd h hQx
    rw [ha, hb, add_zero] at hsum
    exact zero_ne_one hsum
  have hat : a ≠ ⊤ := by
    intro ha; rw [ha, top_add] at hsum; exact ENNReal.top_ne_one hsum
  refine (ENNReal.mul_left_inj ha0 hat).1 ?_
  calc ν (X' ∪ Y') X' * (Qy * qy) * a = ν (X' ∪ Y') X' * qy * (a * Qy) := by ring
    _ = ν (X' ∪ Y') X' * qy * (b * Qx) := by rw [hIH]
    _ = (ν (X' ∪ Y') X' * qy * b) * Qx := by ring
    _ = (ν (X' ∪ Y') Y' * qx * a) * Qx := by rw [hodd]
    _ = ν (X' ∪ Y') Y' * (Qx * qx) * a := by ring


/-! ### Node sets along a history -/

/-- `Q l θ = π₀(θ) p(n) Π_{(σ,s) ∈ l} σ(s|θ)` -/
noncomputable def Q (E : Environment Θ A) (p : PMF ℕ) (n : ℕ) (l : Hist Θ) (θ : Θ) : ENNReal :=
  E.prior θ * p n * (l.map fun x => x.1 θ x.2).prod

theorem Q_append (E : Environment Θ A) (p : PMF ℕ) (n : ℕ) (l : Hist Θ) (x : Experiment Θ × ℕ)
    (θ : Θ) : Q E p n (l ++ [x]) θ = Q E p n l θ * x.1 θ x.2 := by
  simp [Q, List.map_append, List.prod_append, mul_assoc]

theorem prod_ne_zero_iff (l : Hist Θ) (θ : Θ) :
    (l.map fun x => x.1 θ x.2).prod ≠ 0 ↔ ∀ x ∈ l, x.1 θ x.2 ≠ 0 := by
  rw [Ne, List.prod_eq_zero_iff]
  simp

theorem Q_ne_zero_iff (E : Environment Θ A) {p : PMF ℕ} {n : ℕ} (hpn : p n ≠ 0) (l : Hist Θ)
    (θ : Θ) : Q E p n l θ ≠ 0 ↔ ∀ x ∈ l, x.1 θ x.2 ≠ 0 := by
  unfold Q
  rw [← prod_ne_zero_iff]
  constructor
  · intro h h0; exact h (by rw [h0, mul_zero])
  · intro h; exact mul_ne_zero (mul_ne_zero (E.prior_pos θ) hpn) h

theorem nodeSet_nonempty_iff (E : Environment Θ A) {p : PMF ℕ} {n : ℕ} (hpn : p n ≠ 0)
    {l : Hist Θ} (hlen : l.length ≤ n + 1) (θ : Θ) :
    (nodeSet p θ n l).Nonempty ↔ Q E p n l θ ≠ 0 := by
  rw [Q_ne_zero_iff E hpn]
  constructor
  · rintro ⟨P, hF, hθ, ht, hpre⟩ x hx
    have := hF.2.2.2.1 x (hpre.subset hx)
    rwa [hθ] at this
  · intro hl
    by_cases hnil : l = []
    · subst hnil
      refine ⟨⟨θ, n, [(fun _ => PMF.pure 0, 0)], ∅⟩, ⟨hpn, by simp, by simp, ?_, by simp⟩,
        rfl, rfl, List.nil_prefix⟩
      intro x hx; simp at hx; subst hx; simp
    · exact ⟨⟨θ, n, l, ∅⟩, ⟨hpn, hnil, hlen, hl, by simp⟩, rfl, rfl, List.prefix_refl l⟩

theorem leafSet_nonempty_iff (E : Environment Θ A) {p : PMF ℕ} {n : ℕ} (hpn : p n ≠ 0)
    {h : Hist Θ} (hlen : h.length = n + 1) (θ : Θ) :
    (leafSet p θ n h (Finset.Icc 1 n)).Nonempty ↔ Q E p n h θ ≠ 0 := by
  rw [Q_ne_zero_iff E hpn]
  constructor
  · rintro ⟨P, hF, hθ, ht, hhs, hD⟩ x hx
    have := hF.2.2.2.1 x (hhs ▸ hx)
    rwa [hθ] at this
  · intro hl
    have hnil : h ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen
    exact ⟨⟨θ, n, h, Finset.Icc 1 n⟩, ⟨hpn, hnil, hlen.le, hl, by rw [hlen]; simp⟩,
      rfl, rfl, rfl, rfl⟩

theorem nodeSet_sub (p : PMF ℕ) (θ : Θ) (t : ℕ) (l : Hist Θ) : nodeSet p θ t l ⊆ feasibleSet p :=
  fun _ hP => hP.1

theorem leafSet_sub (p : PMF ℕ) (θ : Θ) (t : ℕ) (l : Hist Θ) (D : Finset ℕ) :
    leafSet p θ t l D ⊆ feasibleSet p :=
  fun _ hP => hP.1

theorem pair_step {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {X Y X' Y' : Set (Play Θ)} {Qx Qy qx qy : ENNReal}
    (hX : X.Nonempty ↔ Qx ≠ 0) (hX' : X'.Nonempty ↔ Qx * qx ≠ 0)
    (hY' : Y'.Nonempty ↔ Qy * qy ≠ 0)
    (hXs : X ⊆ feasibleSet p) (hYs : Y ⊆ feasibleSet p)
    (hX's : X' ⊆ feasibleSet p) (hY's : Y' ⊆ feasibleSet p)
    (hdisj : Disjoint X Y) (hodd : OddsCond ν X Y X' Y' qx qy)
    (hIH : ν (X ∪ Y) X * Qy = ν (X ∪ Y) Y * Qx) :
    ν (X' ∪ Y') X' * (Qy * qy) = ν (X' ∪ Y') Y' * (Qx * qx) := by
  by_cases h1 : Qx * qx = 0
  · have hXe : X' = ∅ := Set.not_nonempty_iff_eq_empty.1 (fun h => hX'.1 h h1)
    rw [h1, mul_zero, hXe, Set.empty_union]
    by_cases hYn : Y'.Nonempty
    · rw [hν.empty Y' hY's hYn, zero_mul]
    · rw [Set.not_nonempty_iff_eq_empty.1 hYn] at hY' ⊢
      have : Qy * qy = 0 := by
        by_contra hc; exact Set.not_nonempty_empty (hY'.2 hc)
      rw [this, mul_zero]
  by_cases h2 : Qy * qy = 0
  · have hYe : Y' = ∅ := Set.not_nonempty_iff_eq_empty.1 (fun h => hY'.1 h h2)
    have hXn : X'.Nonempty := hX'.2 h1
    rw [h2, mul_zero, hYe, Set.union_empty, hν.empty X' hX's hXn, zero_mul]
  have hQx : Qx ≠ 0 := left_ne_zero_of_mul h1
  have hXn : X.Nonempty := hX.2 hQx
  have hsum : ν (X ∪ Y) X + ν (X ∪ Y) Y = 1 := by
    rw [← cps_union hν (Set.union_subset hXs hYs) (hXn.mono Set.subset_union_left) hdisj,
      hν.supported _ (Set.union_subset hXs hYs) (hXn.mono Set.subset_union_left)]
  exact odds_step hodd hIH hsum hQx

theorem take_succ_eq (h : Hist Θ) (k : ℕ) (hk : k < h.length) :
    h.take (k + 1) = h.take k ++ [(h[k].1, h[k].2)] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl

theorem disclosed_full (hs : Hist Θ) (D : Finset ℕ) (hD : Finset.Icc 1 (hs.length - 1) ⊆ D) :
    disclosed hs D = hs := by
  cases hs with
  | nil => rfl
  | cons y rest =>
    simp only [disclosed, List.cons.injEq, true_and]
    have : (rest.zipIdx 1).filter (fun z => decide (z.2 ∈ D)) = rest.zipIdx 1 := by
      rw [List.filter_eq_self]
      intro z hz
      have h1 := List.le_snd_of_mem_zipIdx hz
      have h2 := List.snd_lt_add_of_mem_zipIdx hz
      simp only [decide_eq_true_eq]
      apply hD
      simp only [List.length_cons, Nat.add_sub_cancel, Finset.mem_Icc]
      omega
    rw [this, List.zipIdx_map_fst]


theorem chain_nodes {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ}
    {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν) (hind : IsInduced E p σs ν) {n : ℕ}
    (hpn : p n ≠ 0) (h : Hist Θ) (hlen : h.length = n + 1) :
    ∀ k ≤ n + 1, ∀ θ θ', ν (nodeSet p θ n (h.take k) ∪ nodeSet p θ' n (h.take k))
        (nodeSet p θ n (h.take k)) * Q E p n (h.take k) θ' =
      ν (nodeSet p θ n (h.take k) ∪ nodeSet p θ' n (h.take k))
        (nodeSet p θ' n (h.take k)) * Q E p n (h.take k) θ := by
  intro k
  induction k with
  | zero =>
    intro _ θ θ'
    by_cases hθ : θ = θ'
    · subst hθ; rfl
    simp only [List.take_zero]
    set X := nodeSet p θ n ([] : Hist Θ)
    set Y := nodeSet p θ' n ([] : Hist Θ)
    have hXn : X.Nonempty := (nodeSet_nonempty_iff E hpn (by simp) θ).2
      ((Q_ne_zero_iff E hpn _ θ).2 (by simp))
    have hΩ : (feasibleSet p : Set (Play Θ)).Nonempty := hXn.mono (nodeSet_sub _ _ _ _)
    have hXY : X ∪ Y ⊆ feasibleSet p := Set.union_subset (nodeSet_sub _ _ _ _) (nodeSet_sub _ _ _ _)
    have hdisj : Disjoint X Y := Set.disjoint_left.2 fun P h1 h2 => hθ (h1.2.1.symm.trans h2.2.1)
    have hc1 := hν.chain X (X ∪ Y) (feasibleSet p) Set.subset_union_left hXY subset_rfl
      (hXn.mono Set.subset_union_left)
    have hc2 := hν.chain Y (X ∪ Y) (feasibleSet p) Set.subset_union_right hXY subset_rfl
      (hXn.mono Set.subset_union_left)
    rw [hind.root] at hc1 hc2
    have hQ : ∀ θ'', Q E p n ([] : Hist Θ) θ'' = E.prior θ'' * p n := by intro; simp [Q]
    rw [hQ, hQ, ← hc1, ← hc2]
    ring
  | succ k ih =>
    intro hk θ θ'
    by_cases hθ : θ = θ'
    · subst hθ; rfl
    have hkl : k < h.length := by omega
    have ih' := ih (by omega) θ θ'
    rw [take_succ_eq h k hkl, Q_append, Q_append]
    have hlenk : (h.take k).length ≤ n + 1 := by simp; omega
    have hlenk' : (h.take k ++ [(h[k].1, h[k].2)]).length ≤ n + 1 := by simp; omega
    refine pair_step hν (nodeSet_nonempty_iff E hpn hlenk θ)
      (by rw [← Q_append]; exact nodeSet_nonempty_iff E hpn hlenk' θ)
      (by rw [← Q_append]; exact nodeSet_nonempty_iff E hpn hlenk' θ')
      (nodeSet_sub _ _ _ _) (nodeSet_sub _ _ _ _) (nodeSet_sub _ _ _ _) (nodeSet_sub _ _ _ _)
      (Set.disjoint_left.2 fun P h1 h2 => hθ (h1.2.1.symm.trans h2.2.1)) ?_ ih'
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      simpa using hind.odds_init θ θ' n n h[0].1 h[0].2
    · refine hind.odds_exp θ θ' n (h.take k) h[k].1 h[k].2 ?_ (by simp; omega)
      intro h0
      rw [List.take_eq_nil_iff] at h0
      rcases h0 with h0 | h0
      · omega
      · rw [h0] at hlen; simp at hlen

theorem nodeSet_eq_discSet (p : PMF ℕ) (θ : Θ) (n : ℕ) (h : Hist Θ) (hlen : h.length = n + 1) :
    nodeSet p θ n h = discSet p θ n h := by
  ext P
  constructor
  · rintro ⟨hF, hθ, ht, hpre⟩
    refine ⟨hF, hθ, ht, (hpre.eq_of_length_le ?_).symm⟩
    have := hF.2.2.1; rw [ht] at this; omega
  · rintro ⟨hF, hθ, ht, hhs⟩
    exact ⟨hF, hθ, ht, hhs ▸ List.prefix_refl _⟩

theorem chain_leaves {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ}
    {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν) (hind : IsInduced E p σs ν) {n : ℕ}
    (hpn : p n ≠ 0) (h : Hist Θ) (hlen : h.length = n + 1) (θ θ' : Θ) :
    ν (leafSet p θ n h (Finset.Icc 1 n) ∪ leafSet p θ' n h (Finset.Icc 1 n))
        (leafSet p θ n h (Finset.Icc 1 n)) * Q E p n h θ' =
      ν (leafSet p θ n h (Finset.Icc 1 n) ∪ leafSet p θ' n h (Finset.Icc 1 n))
        (leafSet p θ' n h (Finset.Icc 1 n)) * Q E p n h θ := by
  by_cases hθ : θ = θ'
  · subst hθ; rfl
  have hc := chain_nodes hν hind hpn h hlen (n + 1) le_rfl θ θ'
  rw [List.take_of_length_le (by omega), nodeSet_eq_discSet p θ n h hlen,
    nodeSet_eq_discSet p θ' n h hlen] at hc
  have := pair_step (qx := 1) (qy := 1) hν
    (by rw [← nodeSet_eq_discSet p θ n h hlen]; exact nodeSet_nonempty_iff E hpn hlen.le θ)
    (by rw [mul_one]; exact leafSet_nonempty_iff E hpn hlen θ)
    (by rw [mul_one]; exact leafSet_nonempty_iff E hpn hlen θ')
    (fun P hP => hP.1) (fun P hP => hP.1) (leafSet_sub _ _ _ _ _) (leafSet_sub _ _ _ _ _)
    (Set.disjoint_left.2 fun P h1 h2 => hθ (h1.2.1.symm.trans h2.2.1))
    (hind.odds_disc θ θ' n h (Finset.Icc 1 n)) hc
  simpa using this


theorem list_prod_le_one (l : List ENNReal) (hl : ∀ x ∈ l, x ≤ 1) : l.prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons]
    exact mul_le_one' (hl a List.mem_cons_self) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

theorem Q_le_one (E : Environment Θ A) (p : PMF ℕ) (n : ℕ) (l : Hist Θ) (θ : Θ) :
    Q E p n l θ ≤ 1 := by
  unfold Q
  refine mul_le_one' (mul_le_one' (PMF.coe_le_one _ _) (PMF.coe_le_one _ _)) ?_
  apply list_prod_le_one
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact PMF.coe_le_one _ _

theorem Q_ne_top (E : Environment Θ A) (p : PMF ℕ) (n : ℕ) (l : Hist Θ) (θ : Θ) :
    Q E p n l θ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (Q_le_one E p n l θ)

theorem Q_toReal (E : Environment Θ A) (p : PMF ℕ) (n : ℕ) (l : Hist Θ) (θ : Θ) :
    (Q E p n l θ).toReal = (p n).toReal * naiveLik E l θ := by
  unfold Q naiveLik Environment.π0
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hl : ∀ l' : List ENNReal, l'.prod.toReal = (l'.map ENNReal.toReal).prod := by
    intro l'; induction l' with
    | nil => simp
    | cons a l' ih => simp [ih]
  have : ((l.map fun x : Experiment Θ × ℕ => x.1 θ x.2).prod).toReal =
      (l.map fun x : Experiment Θ × ℕ => ((x.1 θ) x.2).toReal).prod := by
    rw [hl, List.map_map]; rfl
  rw [this]; ring

end L2Aux

end SelectiveDisclosure

open SelectiveDisclosure SelectiveDisclosure.Play SelectiveDisclosure.L2Aux in
theorem solution {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) (hA1 : E.Assumption1) (hA2 : E.Assumption2)
    (p : PMF ℕ) (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A)
    (ν : ConditionalLaw (Play Θ)) (hpebe : IsPEBE E p σs α ν)
    (h : Hist Θ) (hh : (recvInfo p h).Nonempty) :
    ν (recvInfo p h) {P | h.length - 1 ≤ P.t} = 1 ∧
    ν (recvInfo p h) {P | 0 < naiveBelief E h P.θ} = 1 ∧
    (∀ n : ℕ, p n ≠ 0 → (∀ t, p t ≠ 0 → t ≤ n) → h.length = n + 1 →
      ∀ θ, recvBelief ν p h θ = naiveBelief E h θ) := by
  have hν := hpebe.1
  have hind := hpebe.2.1
  have hR : recvInfo p h ⊆ feasibleSet p := fun P hP => hP.1
  refine ⟨cps_eq_one hν hR hh ?_, cps_eq_one hν hR hh ?_, ?_⟩
  · rintro P ⟨hF, hd⟩
    have h1 := length_disclosed P.hs P.D
    rw [hd] at h1
    have h2 := hF.2.2.1
    show h.length - 1 ≤ P.t
    omega
  · rintro P ⟨hF, hd⟩
    show 0 < naiveBelief E h P.θ
    have hpos : ∀ x ∈ h, x.1 P.θ x.2 ≠ 0 :=
      fun x hx => hF.2.2.2.1 x (mem_of_mem_disclosed (hd ▸ hx))
    unfold naiveBelief
    apply div_pos (naiveLik_pos E h P.θ hpos)
    exact lt_of_lt_of_le (naiveLik_pos E h P.θ hpos)
      (Finset.single_le_sum (fun θ' _ => naiveLik_nonneg E h θ') (Finset.mem_univ P.θ))
  · intro n hpn hmax hlen θ
    set R := recvInfo p h with hRdef
    set L : Θ → Set (Play Θ) := fun θ => leafSet p θ n h (Finset.Icc 1 n) with hLdef
    have hmemR : ∀ P, P ∈ R ↔ P ∈ L P.θ := by
      intro P
      constructor
      · rintro ⟨hF, hd⟩
        have ht : P.t ≤ n := hmax _ hF.1
        have h1 := length_disclosed P.hs P.D
        have h2 := hF.2.2.1
        rw [hd] at h1
        have hl : (disclosed P.hs P.D).length = P.hs.length := by rw [hd]; omega
        obtain ⟨hdeq, hsub⟩ := disclosed_eq_of_length hl
        have hhs : P.hs = h := hdeq.symm.trans hd
        have hD : P.D = Finset.Icc 1 n := by
          apply Finset.Subset.antisymm
          · have := hF.2.2.2.2; rw [hhs, hlen] at this; simpa using this
          · intro i hi; apply hsub; rw [hhs, hlen]; simpa using hi
        exact ⟨hF, rfl, by omega, hhs, hD⟩
      · rintro ⟨hF, _, ht, hhs, hD⟩
        refine ⟨hF, ?_⟩
        rw [hhs, hD]
        exact disclosed_full h _ (by rw [hlen]; simp)
    have hLR : ∀ θ, L θ ⊆ R := fun θ P hP => (hmemR P).2 (by rw [hP.2.1]; exact hP)
    have hθset : {P : Play Θ | P.θ = θ} ∩ R = L θ := by
      ext P
      constructor
      · rintro ⟨hθ, hP⟩; have := (hmemR P).1 hP; rwa [hθ] at this
      · intro hP; exact ⟨hP.2.1, hLR θ hP⟩
    have hrb : recvBelief ν p h θ = (ν R (L θ)).toReal := by
      unfold recvBelief; rw [cps_inter hν hR hh, hθset]
    -- odds at the receiver's information set
    have hrel : ∀ θ₁ θ₂, ν R (L θ₁) * Q E p n h θ₂ = ν R (L θ₂) * Q E p n h θ₁ := by
      intro θ₁ θ₂
      by_cases hne : (L θ₁ ∪ L θ₂).Nonempty
      · have hU : L θ₁ ∪ L θ₂ ⊆ R := Set.union_subset (hLR θ₁) (hLR θ₂)
        have c1 := hν.chain (L θ₁) (L θ₁ ∪ L θ₂) R Set.subset_union_left hU hR hne
        have c2 := hν.chain (L θ₂) (L θ₁ ∪ L θ₂) R Set.subset_union_right hU hR hne
        have hl := chain_leaves hν hind hpn h hlen θ₁ θ₂
        rw [← c1, ← c2]
        calc ν (L θ₁ ∪ L θ₂) (L θ₁) * ν R (L θ₁ ∪ L θ₂) * Q E p n h θ₂
            = ν (L θ₁ ∪ L θ₂) (L θ₁) * Q E p n h θ₂ * ν R (L θ₁ ∪ L θ₂) := by ring
          _ = ν (L θ₁ ∪ L θ₂) (L θ₂) * Q E p n h θ₁ * ν R (L θ₁ ∪ L θ₂) := by rw [hl]
          _ = _ := by ring
      · rw [Set.not_nonempty_iff_eq_empty, Set.union_empty_iff] at hne
        rw [hne.1, hne.2, hν.empty R hR hh, zero_mul, zero_mul]
    -- total mass
    have hsum : ∑ θ', ν R (L θ') = 1 := by
      have hU : R = ⋃ θ', L θ' := by
        ext P; simp only [Set.mem_iUnion]
        exact ⟨fun hP => ⟨P.θ, (hmemR P).1 hP⟩, fun ⟨θ', hP⟩ => hLR θ' hP⟩
      have := measure_iUnion (μ := cpsM hν R hR hh) (f := L)
        (fun i j hij => Set.disjoint_left.2 fun P h1 h2 => hij (h1.2.1.symm.trans h2.2.1))
        (fun i => mset _)
      rw [← hU, cpsM_apply, hν.supported R hR hh, tsum_fintype] at this
      simp only [cpsM_apply] at this
      exact this.symm
    have hQs0 : ∑ θ', Q E p n h θ' ≠ 0 := by
      obtain ⟨P, hP⟩ := hh
      have := (leafSet_nonempty_iff E hpn hlen P.θ).1 ⟨P, (hmemR P).1 hP⟩
      exact fun h0 => this (Finset.sum_eq_zero_iff.1 h0 P.θ (Finset.mem_univ _))
    have hQst : ∑ θ', Q E p n h θ' ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun θ' _ => Q_ne_top E p n h θ'
    have hr : ν R (L θ) = Q E p n h θ / ∑ θ', Q E p n h θ' := by
      rw [ENNReal.eq_div_iff hQs0 hQst, Finset.sum_mul]
      calc ∑ θ', Q E p n h θ' * ν R (L θ) = ∑ θ', Q E p n h θ * ν R (L θ') := by
            refine Finset.sum_congr rfl fun θ' _ => ?_
            rw [mul_comm, hrel θ θ', mul_comm]
        _ = Q E p n h θ := by rw [← Finset.mul_sum, hsum, mul_one]
    rw [hrb, hr, ENNReal.toReal_div, ENNReal.toReal_sum (fun θ' _ => Q_ne_top E p n h θ')]
    simp only [Q_toReal]
    unfold naiveBelief
    rw [← Finset.mul_sum]
    exact mul_div_mul_left _ _ (pmf_toReal_pos p hpn).ne'
