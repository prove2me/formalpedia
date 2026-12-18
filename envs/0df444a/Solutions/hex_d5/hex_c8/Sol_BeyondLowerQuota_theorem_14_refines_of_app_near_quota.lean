-- Prove2me | solution 1 for BeyondLowerQuota.theorem_14_refines_of_app_near_quota
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:41:33.766488+00:00
-- url     : https://prove2.me/submissions/419e007f-9771-470a-90a4-1d06c43a2953

import Mathlib
import Definitions.hex_08.hex_c2.Def_BeyondLowerQuota_Thiele
import Definitions.hex_49.hex_38.Def_BeyondLowerQuota_Apportionment
open BeyondLowerQuota
namespace BLQ_T14R
set_option linter.unusedSectionVars false
section General
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
theorem stage_succ_subset (E : Election V C) (w : ℕ → ℕ → ℝ) (j : ℕ) :
    E.thieleStage w (j+1) ⊆ E.thieleStage w j := fun _ hW => hW.1
theorem stage_antitone (E : Election V C) (w : ℕ → ℕ → ℝ) : Antitone (E.thieleStage w) :=
  antitone_nat_of_succ_le (fun j => stage_succ_subset E w j)
theorem sizeK_nonempty (E : Election V C) : E.sizeKCommittees.Nonempty := by
  obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset C)) (n := E.k)
    (by simpa using E.k_le_card)
  exact ⟨t, ht⟩
theorem stage_nonempty (E : Election V C) (w : ℕ → ℕ → ℝ) : ∀ j, (E.thieleStage w j).Nonempty
  | 0 => sizeK_nonempty E
  | j+1 => by
    obtain ⟨W, hW, hmax⟩ := Set.exists_max_image (E.thieleStage w j) (E.thieleScore (w j))
      (Set.toFinite _) (stage_nonempty E w j)
    exact ⟨W, hW, hmax⟩
theorem stage_stable (E : Election V C) (w : ℕ → ℕ → ℝ) :
    ∃ J, ∀ j, J ≤ j → E.thieleStage w j = E.thieleStage w J := by
  let f : ℕ → ℕ := fun j => (E.thieleStage w j).ncard
  have hne : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
  obtain ⟨J, hJ⟩ := Nat.sInf_mem hne
  refine ⟨J, fun j hj => ?_⟩
  apply Set.eq_of_subset_of_ncard_le (stage_antitone E w hj)
  have := Nat.sInf_le (Set.mem_range_self (f := f) j)
  have h2 : f J ≤ f j := by rw [hJ]; exact this
  exact h2
theorem composite_nonempty (E : Election V C) (len : ℕ∞) (w : ℕ → ℕ → ℝ) :
    (E.compositeThiele len w).Nonempty := by
  obtain ⟨J, hJ⟩ := stage_stable E w
  obtain ⟨W, hW⟩ := stage_nonempty E w J
  refine ⟨W, fun j _ => ?_⟩
  rcases le_total (j+1) J with h | h
  · exact stage_antitone E w h hW
  · rw [hJ _ h]; exact hW
theorem score_zero (E : Election V C) (u : ℕ → ℝ) (hu : ∀ s, 1 ≤ s → u s = 0) (W : Finset C) :
    E.thieleScore u W = 0 := by
  unfold Election.thieleScore weightScore
  refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun s hs => hu s ?_))
  exact (Finset.mem_Icc.1 hs).1
theorem stage_eq_sizeK (E : Election V C) (w : ℕ → ℕ → ℝ) (j0 : ℕ)
    (h : ∀ j < j0, ∀ s, 1 ≤ s → w j s = 0) : ∀ j ≤ j0, E.thieleStage w j = E.sizeKCommittees := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    ext W
    constructor
    · intro hW; rw [← hprev]; exact hW.1
    · intro hW
      refine ⟨by rw [hprev]; exact hW, fun W' _ => ?_⟩
      rw [score_zero E _ (h j (by omega)), score_zero E _ (h j (by omega))]
theorem composite_sub (E : Election V C) (len : ℕ∞) (w : ℕ → ℕ → ℝ) (j0 : ℕ)
    (hj0 : (j0 : ℕ∞) < len) (hz : ∀ j < j0, ∀ s, 1 ≤ s → w j s = 0) :
    E.compositeThiele len w ⊆ argmaxOn E.sizeKCommittees (E.thieleScore (w j0)) := by
  intro W hW
  have h1 := hW j0 hj0
  have h2 := stage_eq_sizeK E w j0 hz j0 le_rfl
  change W ∈ argmaxOn (E.thieleStage w j0) (E.thieleScore (w j0)) at h1
  rw [h2] at h1
  exact h1
theorem wf_anti {u : ℕ → ℝ} (hu : IsWeightFunction u) {x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    u y ≤ u x := by
  induction y, hxy using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (hu.2 n (le_trans hx hn)).trans ih
theorem wf_zero {u : ℕ → ℝ} (hu : IsWeightFunction u) (h1 : u 1 ≤ 0) :
    ∀ s, 1 ≤ s → u s = 0 := by
  intro s hs
  have := wf_anti hu le_rfl hs
  have := hu.1 s hs
  linarith
theorem score_scale (E : Election V C) (u v : ℕ → ℝ) (c : ℝ) (h : ∀ s, 1 ≤ s → u s = c * v s)
    (W : Finset C) : E.thieleScore u W = c * E.thieleScore v W := by
  unfold Election.thieleScore weightScore
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun s hs => h s (Finset.mem_Icc.1 hs).1)
theorem mem_slav (E : Election V C) (W : Finset C)
    (hW : W ∈ argmaxOn E.sizeKCommittees (E.thieleScore slavWeight)) : W ∈ E.slav := by
  intro j hj
  have : j = 0 := by
    have : j < 1 := by exact_mod_cast hj
    omega
  subst this
  exact hW
end General
section Instance
def pt {p q : ℕ} : Fin p ⊕ Fin q → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true
def ballot (t : ℕ) (b : Bool) : Finset (Bool × Fin t) := Finset.univ.filter (fun c => c.1 = b)
theorem mem_ballot {t : ℕ} {b : Bool} {c : Bool × Fin t} : c ∈ ballot t b ↔ c.1 = b := by
  unfold ballot; rw [Finset.mem_filter]; simp
theorem ballot_eq (t : ℕ) (b : Bool) : ballot t b = {b} ×ˢ (Finset.univ : Finset (Fin t)) := by
  ext c; rw [mem_ballot, Finset.mem_product]; simp
theorem ballot_card (t : ℕ) (b : Bool) : (ballot t b).card = t := by
  rw [ballot_eq, Finset.card_product]; simp
theorem ballot_disj (t : ℕ) : Disjoint (ballot t false) (ballot t true) := by
  rw [Finset.disjoint_left]
  intro c h1 h2
  rw [mem_ballot] at h1 h2
  rw [h1] at h2; exact absurd h2 (by decide)
def E2 (p q t : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (ht : 1 ≤ t) :
    Election (Fin p ⊕ Fin q) (Bool × Fin t) where
  A i := ballot t (pt i)
  k := t
  one_le_k := ht
  k_le_card := by simp [Fintype.card_prod]; omega
  supported c := by
    rcases c with ⟨b, j⟩
    cases b
    · exact ⟨Sum.inl ⟨0, hp⟩, by rw [mem_ballot]; rfl⟩
    · exact ⟨Sum.inr ⟨0, hq⟩, by rw [mem_ballot]; rfl⟩
def seats {t : ℕ} (W : Finset (Bool × Fin t)) (b : Bool) : ℕ := (ballot t b ∩ W).card
variable {p q t : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (ht : 1 ≤ t)
theorem seats_card (W : Finset (Bool × Fin t)) : W.card = seats W false + seats W true := by
  have h := Finset.card_filter_add_card_filter_not (s := W) (fun c : Bool × Fin t => c.1 = false)
  have e1 : ballot t false ∩ W = W.filter (fun c => c.1 = false) := by
    ext c; rw [Finset.mem_inter, mem_ballot, Finset.mem_filter]; tauto
  have e2 : ballot t true ∩ W = W.filter (fun c => ¬ c.1 = false) := by
    ext c; rw [Finset.mem_inter, mem_ballot, Finset.mem_filter]; simp; tauto
  unfold seats; rw [e1, e2]; omega
theorem E2_sat (W : Finset (Bool × Fin t)) (i : Fin p ⊕ Fin q) :
    (E2 p q t hp hq ht).sat W i = seats W (pt i) := rfl
theorem E2_score (u : ℕ → ℝ) (W : Finset (Bool × Fin t)) :
    (E2 p q t hp hq ht).thieleScore u W =
      p * weightScore u (seats W false) + q * weightScore u (seats W true) := by
  unfold Election.thieleScore
  rw [Fintype.sum_sum_type]
  simp only [E2_sat, pt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
theorem E2_app : (E2 p q t hp hq ht).IsApportionment := by
  refine ⟨fun i j => ?_, fun i => ballot_card t _⟩
  show ballot t (pt i) = ballot t (pt j) ∨ Disjoint (ballot t (pt i)) (ballot t (pt j))
  rcases i with i | i <;> rcases j with j | j
  · left; rfl
  · right; exact ballot_disj t
  · right; exact (ballot_disj t).symm
  · left; rfl
theorem E2_party_false (x : Fin p) :
    (E2 p q t hp hq ht).party (Sum.inl x) = Finset.univ.map Function.Embedding.inl := by
  ext j
  simp only [Election.party, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  show ballot t (pt j) = ballot t (pt (Sum.inl x : Fin p ⊕ Fin q)) ↔ _
  constructor
  · intro h
    rcases j with j | j
    · exact ⟨j, rfl⟩
    · exfalso
      have hm : ((true, ⟨0, ht⟩) : Bool × Fin t) ∈ ballot t (pt (Sum.inr j : Fin p ⊕ Fin q)) := by
        rw [mem_ballot]; rfl
      rw [h, mem_ballot] at hm; simp [pt] at hm
  · rintro ⟨a, rfl⟩; rfl
theorem E2_party_true (x : Fin q) :
    (E2 p q t hp hq ht).party (Sum.inr x) = Finset.univ.map Function.Embedding.inr := by
  ext j
  simp only [Election.party, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  show ballot t (pt j) = ballot t (pt (Sum.inr x : Fin p ⊕ Fin q)) ↔ _
  constructor
  · intro h
    rcases j with j | j
    · exfalso
      have hm : ((false, ⟨0, ht⟩) : Bool × Fin t) ∈ ballot t (pt (Sum.inl j : Fin p ⊕ Fin q)) := by
        rw [mem_ballot]; rfl
      rw [h, mem_ballot] at hm; simp [pt] at hm
    · exact ⟨j, rfl⟩
  · rintro ⟨a, rfl⟩; rfl
theorem E2_quota_false (x : Fin p) :
    (E2 p q t hp hq ht).quota ((E2 p q t hp hq ht).party (Sum.inl x)) = (t : ℝ) * p / (p + q) := by
  rw [E2_party_false]
  simp [Election.quota, E2]
theorem E2_quota_true (x : Fin q) :
    (E2 p q t hp hq ht).quota ((E2 p q t hp hq ht).party (Sum.inr x)) = (t : ℝ) * q / (p + q) := by
  rw [E2_party_true]
  simp [Election.quota, E2]
theorem E2_sizeK (W : Finset (Bool × Fin t)) :
    W ∈ (E2 p q t hp hq ht).sizeKCommittees ↔ W.card = t := Iff.rfl
theorem exists_committee (a0 a1 : ℕ) (h0 : a0 ≤ t) (h1 : a1 ≤ t) :
    ∃ W : Finset (Bool × Fin t), seats W false = a0 ∧ seats W true = a1 ∧ W.card = a0 + a1 := by
  obtain ⟨S0, hS0, c0⟩ := Finset.exists_subset_card_eq (s := ballot t false) (n := a0)
    (by rw [ballot_card]; exact h0)
  obtain ⟨S1, hS1, c1⟩ := Finset.exists_subset_card_eq (s := ballot t true) (n := a1)
    (by rw [ballot_card]; exact h1)
  have hd : Disjoint S0 S1 := Finset.disjoint_of_subset_left hS0
    (Finset.disjoint_of_subset_right hS1 (ballot_disj t))
  refine ⟨S0 ∪ S1, ?_, ?_, ?_⟩
  · unfold seats
    rw [Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr hS0,
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_right hS1 (ballot_disj t)),
      Finset.union_empty, c0]
  · unfold seats
    rw [Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr hS1,
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_right hS0 (ballot_disj t).symm),
      Finset.empty_union, c1]
  · rw [Finset.card_union_of_disjoint hd, c0, c1]
end Instance
section Real
def F (u : ℕ → ℝ) (p q t a : ℕ) : ℝ := p * weightScore u a + q * weightScore u (t - a)
theorem ws_succ (u : ℕ → ℝ) (n : ℕ) : weightScore u (n+1) = weightScore u n + u (n+1) := by
  unfold weightScore; rw [Finset.sum_Icc_succ_top (by omega)]
theorem fdiff (u : ℕ → ℝ) (p q t a : ℕ) (ha : a < t) :
    F u p q t (a+1) - F u p q t a = p * u (a+1) - q * u (t - a) := by
  unfold F
  have e : t - a = (t - (a+1)) + 1 := by omega
  rw [e, ws_succ u a, ws_succ u (t - (a+1))]; ring
theorem chain (g : ℕ → ℝ) (N : ℕ) (h : ∀ a, a < N → g a < g (a+1)) : ∀ a < N, g a < g N := by
  induction N with
  | zero => intro a ha; omega
  | succ N ih =>
    intro a ha
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h1 | h1
    · exact (ih (fun b hb => h b (by omega)) a h1).trans (h N (by omega))
    · subst h1; exact h a (by omega)
theorem delta_anti {u : ℕ → ℝ} (hu : IsWeightFunction u) (p q t a b : ℕ) (hab : a ≤ b)
    (hb : b < t) :
    (p:ℝ) * u (b+1) - q * u (t - b) ≤ p * u (a+1) - q * u (t - a) := by
  have h1 : u (b+1) ≤ u (a+1) := wf_anti hu (by omega) (by omega)
  have h2 : u (t - a) ≤ u (t - b) := wf_anti hu (by omega) (by omega)
  have hp : (0:ℝ) ≤ p := Nat.cast_nonneg _
  have hq : (0:ℝ) ≤ q := Nat.cast_nonneg _
  nlinarith
theorem case1_F {u : ℕ → ℝ} (hu : IsWeightFunction u) (p q t : ℕ) (ht : 1 ≤ t)
    (hpu : (q:ℝ) * u 1 < p * u t) : ∀ a < t, F u p q t a < F u p q t t := by
  apply chain
  intro a ha
  have h1 := delta_anti hu p q t a (t-1) (by omega) (by omega)
  rw [show t - 1 + 1 = t by omega, show t - (t-1) = 1 by omega] at h1
  have h2 := fdiff u p q t a ha
  linarith
theorem case2_F {u : ℕ → ℝ} (hu : IsWeightFunction u) (p q t : ℕ) (ht : 2 ≤ t)
    (hpu : (p:ℝ) * u t < q * u 1) (hpos : (q:ℝ) * u 2 < p * u (t-1)) :
    ∀ a ≤ t, a ≠ t - 1 → F u p q t a < F u p q t (t-1) := by
  intro a ha hne
  rcases Nat.lt_or_ge a (t-1) with h | h
  · apply chain _ (t-1) _ a h
    intro b hb
    have h1 := delta_anti hu p q t b (t-2) (by omega) (by omega)
    rw [show t - 2 + 1 = t - 1 by omega, show t - (t-2) = 2 by omega] at h1
    have h2 := fdiff u p q t b (by omega)
    linarith
  · have hat : a = t := by omega
    subst hat
    have h2 := fdiff u p q a (a-1) (by omega)
    rw [show a - 1 + 1 = a by omega, show a - (a-1) = 1 by omega] at h2
    linarith
theorem half_lo (x a : ℝ) (h : x < a - 1/2) : |x - (a - 1)| < |x - a| := by
  rw [← sq_lt_sq]; nlinarith
theorem half_hi (x a : ℝ) (h : a + 1/2 < x) : |x - (a + 1)| < |x - a| := by
  rw [← sq_lt_sq]; nlinarith
end Real
section Cases
variable {p q t : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (ht : 1 ≤ t)
theorem E2_score_F (u : ℕ → ℝ) (W : Finset (Bool × Fin t)) (hW : W.card = t) :
    (E2 p q t hp hq ht).thieleScore u W = F u p q t (seats W false) := by
  have hc := seats_card W
  rw [E2_score]; unfold F; rw [show seats W true = t - seats W false by omega]
theorem case1_seats {u : ℕ → ℝ} (hu : IsWeightFunction u) (hpu : (q:ℝ) * u 1 < p * u t)
    (W : Finset (Bool × Fin t))
    (hW : W ∈ argmaxOn (E2 p q t hp hq ht).sizeKCommittees ((E2 p q t hp hq ht).thieleScore u)) :
    seats W false = t ∧ seats W true = 0 := by
  have hcard : W.card = t := hW.1
  have hc := seats_card W
  by_contra hne
  have ha : seats W false < t := by omega
  obtain ⟨W', h0, h1, h2⟩ := exists_committee (t := t) t 0 le_rfl (Nat.zero_le _)
  have hle := hW.2 W' (show W'.card = t by omega)
  rw [E2_score_F hp hq ht u W hcard, E2_score_F hp hq ht u W' (by omega), h0] at hle
  have := case1_F hu p q t ht hpu _ ha
  linarith
theorem case2_seats {u : ℕ → ℝ} (hu : IsWeightFunction u) (ht2 : 2 ≤ t)
    (hpu : (p:ℝ) * u t < q * u 1) (hpos : (q:ℝ) * u 2 < p * u (t-1))
    (W : Finset (Bool × Fin t))
    (hW : W ∈ argmaxOn (E2 p q t hp hq ht).sizeKCommittees ((E2 p q t hp hq ht).thieleScore u)) :
    seats W false + 1 = t ∧ seats W true = 1 := by
  have hcard : W.card = t := hW.1
  have hc := seats_card W
  by_contra hne
  have ha : seats W false ≠ t - 1 := by omega
  obtain ⟨W', h0, h1, h2⟩ := exists_committee (t := t) (t-1) 1 (by omega) (by omega)
  have hle := hW.2 W' (show W'.card = t by omega)
  rw [E2_score_F hp hq ht u W hcard, E2_score_F hp hq ht u W' (by omega), h0] at hle
  have := case2_F hu p q t ht2 hpu hpos _ (by omega) ha
  linarith
theorem viol1 (hpq : (p:ℝ) < (2 * t - 1) * q) (W : Finset (Bool × Fin t))
    (h0 : seats W false = t) (h1 : seats W true = 0) :
    ¬ (E2 p q t hp hq ht).AppNearQuota W := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hpq0 : (0:ℝ) < p + q := by positivity
  intro hN; apply hN
  refine ⟨Sum.inl ⟨0, hp⟩, Sum.inr ⟨0, hq⟩, ?_, ?_⟩
  · rw [E2_quota_false, E2_sat]; simp only [pt]; rw [h0]
    apply half_lo
    rw [div_lt_iff₀ hpq0]; nlinarith
  · rw [E2_quota_true, E2_sat]; simp only [pt]; rw [h1]
    have := half_hi ((t:ℝ) * q / (p + q)) 0 (by rw [lt_div_iff₀ hpq0]; nlinarith)
    simpa using this
theorem viol2 (hpq : (2 * t - 1) * (q:ℝ) < p) (W : Finset (Bool × Fin t))
    (h0 : seats W false + 1 = t) (h1 : seats W true = 1) :
    ¬ (E2 p q t hp hq ht).AppNearQuota W := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hpq0 : (0:ℝ) < p + q := by positivity
  have h0r : ((seats W false : ℕ) : ℝ) + 1 = t := by exact_mod_cast h0
  intro hN; apply hN
  refine ⟨Sum.inr ⟨0, hq⟩, Sum.inl ⟨0, hp⟩, ?_, ?_⟩
  · rw [E2_quota_true, E2_sat]; simp only [pt]; rw [h1]
    have := half_lo ((t:ℝ) * q / (p + q)) 1 (by rw [div_lt_iff₀ hpq0]; nlinarith)
    simpa using this
  · rw [E2_quota_false, E2_sat]; simp only [pt]
    apply half_hi
    rw [lt_div_iff₀ hpq0]; nlinarith
end Cases
section Exist
theorem exist1 (u : ℕ → ℝ) (t : ℕ) (ht : 2 ≤ t) (hu1 : 0 < u 1)
    (hgt : u 1 * slavWeight t < u t) :
    ∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ (p:ℝ) < (2 * t - 1) * q ∧ (q:ℝ) * u 1 < p * u t := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 2 := ⟨t - 2, by omega⟩
  have hd : (0:ℝ) < 2 * ((t' + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith [(Nat.cast_nonneg t' : (0:ℝ) ≤ t')]
  have hgt' : u 1 < (2 * ((t' + 2 : ℕ) : ℝ) - 1) * u (t'+2) := by
    unfold slavWeight at hgt
    rw [mul_one_div, div_lt_iff₀ hd] at hgt; linarith
  set c := (2 * ((t' + 2 : ℕ) : ℝ) - 1) * u (t'+2) - u 1 with hc
  have hc0 : 0 < c := by linarith
  have hut : 0 < u (t'+2) := by
    by_contra hh; push Not at hh; nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (u (t'+2) / c)
  refine ⟨(2 * t' + 2) * (N + 1) + N, N + 1, by have := Nat.mul_le_mul (show 2 ≤ 2*t'+2 by omega) (show 1 ≤ N+1 by omega); omega, by omega, ?_, ?_⟩
  · push_cast; nlinarith
  · rw [div_lt_iff₀ hc0] at hN
    have hNr : (0:ℝ) ≤ N := Nat.cast_nonneg _
    push_cast at hc ⊢
    nlinarith
theorem exist2 (u : ℕ → ℝ) (t : ℕ) (ht : 2 ≤ t) (hut0 : 0 ≤ u t)
    (hlt : u t < u 1 * slavWeight t) :
    ∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ (2 * t - 1) * (q:ℝ) < p ∧ (p:ℝ) * u t < q * u 1 := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 2 := ⟨t - 2, by omega⟩
  have hd : (0:ℝ) < 2 * ((t' + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith [(Nat.cast_nonneg t' : (0:ℝ) ≤ t')]
  have hlt' : (2 * ((t' + 2 : ℕ) : ℝ) - 1) * u (t'+2) < u 1 := by
    unfold slavWeight at hlt
    rw [mul_one_div, lt_div_iff₀ hd] at hlt; linarith
  set c := u 1 - (2 * ((t' + 2 : ℕ) : ℝ) - 1) * u (t'+2) with hc
  have hc0 : 0 < c := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (u (t'+2) / c)
  refine ⟨(2 * t' + 3) * (N + 1) + 1, N + 1, by omega, by omega, ?_, ?_⟩
  · push_cast; nlinarith
  · rw [div_lt_iff₀ hc0] at hN
    have hNr : (0:ℝ) ≤ N := Nat.cast_nonneg _
    push_cast at hc ⊢
    nlinarith
end Exist
theorem case2_hpos {u : ℕ → ℝ} (hu : IsWeightFunction u) (t p q : ℕ) (ht : 2 ≤ t) (hu1 : 0 < u 1)
    (hag : u (t-1) = u 1 * slavWeight (t-1)) (hpq : (2 * t - 1) * (q:ℝ) < p) :
    (q:ℝ) * u 2 < p * u (t-1) := by
  have h2 : u 2 ≤ u 1 := wf_anti hu le_rfl (by norm_num)
  have hs : ((t - 1 : ℕ) : ℝ) = (t:ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have htr : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hd : (0:ℝ) < 2 * ((t:ℝ) - 1) - 1 := by linarith
  rw [hag]; unfold slavWeight; rw [hs]
  have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg _
  have key : (q:ℝ) * u 1 * (2 * ((t:ℝ) - 1) - 1) < p * u 1 := by nlinarith
  have : (q:ℝ) * u 1 < p * (u 1 * (1 / (2 * ((t:ℝ) - 1) - 1))) := by
    rw [mul_one_div, mul_div_assoc', lt_div_iff₀ hd]; linarith
  nlinarith
theorem main (len : ℕ∞) (w : ℕ → ℕ → ℝ) (hw : IsCompositeThieleSeq len w)
    (h : SatisfiesAppNearQuota (compositeThieleRule len w)) :
    Refines (compositeThieleRule len w) slavRule := by
  intro V C _ _ _ _ E W hW
  change W ∈ E.compositeThiele len w at hW
  change W ∈ E.slav
  classical
  by_cases hposx : ∃ j : ℕ, (j : ℕ∞) < len ∧ 0 < w j 1
  · let j0 := Nat.find hposx
    have hj0 : (j0 : ℕ∞) < len ∧ 0 < w j0 1 := Nat.find_spec hposx
    have hz : ∀ j < j0, ∀ s, 1 ≤ s → w j s = 0 := by
      intro j hj s hs
      have hjlen : (j : ℕ∞) < len := lt_trans (by exact_mod_cast hj) hj0.1
      have hnot := Nat.find_min hposx hj
      have h1 : w j 1 ≤ 0 := by
        by_contra hc; exact hnot ⟨hjlen, by linarith⟩
      exact wf_zero (hw.2 j hjlen) h1 s hs
    have hwf : IsWeightFunction (w j0) := hw.2 j0 hj0.1
    have hu1 : 0 < w j0 1 := hj0.2
    by_cases hall : ∀ s, 1 ≤ s → w j0 s = w j0 1 * slavWeight s
    · have hWa := composite_sub E len w j0 hj0.1 hz hW
      apply mem_slav
      refine ⟨hWa.1, fun W' hW' => ?_⟩
      have := hWa.2 W' hW'
      rw [score_scale E _ _ _ hall, score_scale E _ _ _ hall] at this
      exact le_of_mul_le_mul_left this hu1
    · exfalso
      have hex : ∃ s, 1 ≤ s ∧ w j0 s ≠ w j0 1 * slavWeight s := by
        push Not at hall; exact hall
      let t := Nat.find hex
      have htspec : 1 ≤ t ∧ w j0 t ≠ w j0 1 * slavWeight t := Nat.find_spec hex
      have hag : ∀ s, 1 ≤ s → s < t → w j0 s = w j0 1 * slavWeight s := by
        intro s hs hst
        have := Nat.find_min hex hst
        by_contra hc; exact this ⟨hs, hc⟩
      have ht2 : 2 ≤ t := by
        by_contra hc
        have h1 : t = 1 := by have := htspec.1; omega
        apply htspec.2; rw [h1]; simp [slavWeight]; norm_num
      have ht1 : 1 ≤ t := by omega
      rcases lt_or_gt_of_ne htspec.2 with hlt | hgt
      · obtain ⟨p, q, hp, hq, hpq, hpu⟩ := exist2 (w j0) t ht2 (hwf.1 t ht1) hlt
        let E' := E2 p q t hp hq ht1
        obtain ⟨W', hW'⟩ := composite_nonempty E' len w
        have hWa := composite_sub E' len w j0 hj0.1 hz hW'
        have hpos := case2_hpos hwf t p q ht2 hu1 (hag (t-1) (by omega) (by omega)) hpq
        obtain ⟨h0, h1⟩ := case2_seats hp hq ht1 hwf ht2 hpu hpos W' hWa
        exact viol2 hp hq ht1 hpq W' h0 h1 (h _ _ E' (E2_app hp hq ht1) W' hW')
      · obtain ⟨p, q, hp, hq, hpq, hpu⟩ := exist1 (w j0) t ht2 hu1 hgt
        let E' := E2 p q t hp hq ht1
        obtain ⟨W', hW'⟩ := composite_nonempty E' len w
        have hWa := composite_sub E' len w j0 hj0.1 hz hW'
        obtain ⟨h0, h1⟩ := case1_seats hp hq ht1 hwf hpu W' hWa
        exact viol1 hp hq ht1 hpq W' h0 h1 (h _ _ E' (E2_app hp hq ht1) W' hW')
  · exfalso
    have hz : ∀ j : ℕ, (j : ℕ∞) < len → ∀ s, 1 ≤ s → w j s = 0 := by
      intro j hj s hs
      have h1 : w j 1 ≤ 0 := by
        by_contra hc; exact hposx ⟨j, hj, by linarith⟩
      exact wf_zero (hw.2 j hj) h1 s hs
    let E' := E2 1 1 2 le_rfl le_rfl (by norm_num)
    obtain ⟨W', h0, h1, h2⟩ := exists_committee (t := 2) 2 0 le_rfl (Nat.zero_le _)
    have hW' : W' ∈ E'.compositeThiele len w := by
      intro j hj
      rw [stage_eq_sizeK E' w (j+1) (fun i hi s hs => hz i
        (lt_of_le_of_lt (by exact_mod_cast (show i ≤ j by omega)) hj) s hs) (j+1) le_rfl]
      show W'.card = 2; omega
    exact viol1 le_rfl le_rfl (by norm_num) (by norm_num) W' h0 h1
      (h _ _ E' (E2_app _ _ _) W' hW')
end BLQ_T14R
open BLQ_T14R in
theorem solution (len : ℕ∞) (w : ℕ → ℕ → ℝ)
    (hw : IsCompositeThieleSeq len w)
    (h : SatisfiesAppNearQuota (compositeThieleRule len w)) :
    Refines (compositeThieleRule len w) slavRule := main len w hw h
