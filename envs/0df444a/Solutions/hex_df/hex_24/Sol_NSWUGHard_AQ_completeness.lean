-- Prove2me | solution 1 for NSWUGHard.AQ.completeness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:26:03.618486+00:00
-- url     : https://prove2.me/submissions/b0a60060-1a3d-44ea-8de9-79ce7ebec374

import Mathlib
import Definitions.hex_10.hex_5b.Def_NSWUGHard_Family3
import Theorems.hex_cd.hex_f2.Thm_NSWUGHard_AQ_eta_facts

noncomputable section
open Classical

namespace NSWUGHard.AQ.Common_pf
open Finset

lemma sum_prod_univ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (g : ι → κ → ℝ) :
    ∑ x : ι → κ, ∏ i, g i (x i) = ∏ i, ∑ j, g i j := by
  have := Finset.sum_prod_piFinset (Finset.univ : Finset κ) g
  rwa [Fintype.piFinset_univ] at this

lemma prod_two {k : ℕ} {j1 j2 : Fin k} (h : j1 ≠ j2) (F : Fin k → ℝ) :
    ∏ j, F j = F j1 * F j2 * ∏ j ∈ (univ.erase j1).erase j2, F j := by
  rw [← mul_prod_erase univ F (mem_univ j1),
    ← mul_prod_erase (univ.erase j1) F (mem_erase.2 ⟨h.symm, mem_univ j2⟩)]
  ring

lemma card_rest {k : ℕ} {j1 j2 : Fin k} (h : j1 ≠ j2) : ((univ.erase j1).erase j2).card = k - 2 := by
  rw [card_erase_of_mem (mem_erase.2 ⟨h.symm, mem_univ j2⟩), card_erase_of_mem (mem_univ j1),
    card_univ, Fintype.card_fin]
  omega

lemma mem_rest {k : ℕ} {j1 j2 j : Fin k} (hj : j ∈ (univ.erase j1).erase j2) : j ≠ j1 ∧ j ≠ j2 := by
  simp only [mem_erase, mem_univ, and_true] at hj
  exact ⟨hj.2, hj.1⟩

lemma card_pair {k m : ℕ} {j1 j2 : Fin k} (h : j1 ≠ j2) (s t : Fin m) :
    ((univ.filter (fun w : Fin k → Fin m => w j1 = s ∧ w j2 = t)).card : ℝ) = (m : ℝ) ^ (k - 2) := by
  rw [card_filter]; push_cast
  let φ : Fin k → Fin m → ℝ := fun j x =>
    if j = j1 then (if x = s then 1 else 0) else if j = j2 then (if x = t then 1 else 0) else 1
  have e : ∀ w : Fin k → Fin m, (if w j1 = s ∧ w j2 = t then (1 : ℝ) else 0) = ∏ j, φ j (w j) := by
    intro w
    rw [prod_two h, prod_eq_one (fun j hj => by
      obtain ⟨h1, h2⟩ := mem_rest hj; simp [φ, h1, h2])]
    simp only [φ, if_true, if_neg (Ne.symm h)]
    split_ifs <;> simp_all
  simp_rw [e]
  rw [sum_prod_univ, prod_two h]
  have r : ∀ j ∈ (univ.erase j1).erase j2, ∑ x, φ j x = (m : ℝ) := by
    intro j hj; obtain ⟨h1, h2⟩ := mem_rest hj; simp [φ, h1, h2]
  rw [prod_congr rfl r, prod_const, card_rest h]
  simp [φ, Ne.symm h]

/-- Single marginal of a law with constant pair marginals. -/
lemma pair_single {k m : ℕ} {j1 j2 : Fin k} (h : j1 ≠ j2) (P : (Fin k → Fin m) → ℝ) (c : ℝ)
    (hp : ∀ s t : Fin m, ∑ w ∈ univ.filter (fun w : Fin k → Fin m => w j1 = s ∧ w j2 = t), P w = c)
    (s : Fin m) :
    ∑ w ∈ univ.filter (fun w : Fin k → Fin m => w j1 = s), P w = (m : ℝ) * c := by
  rw [← Finset.sum_fiberwise (univ.filter (fun w : Fin k → Fin m => w j1 = s)) (fun w => w j2) P]
  have : ∀ t : Fin m, ∑ w ∈ (univ.filter (fun w : Fin k → Fin m => w j1 = s)).filter
      (fun w => w j2 = t), P w = c := by
    intro t; rw [filter_filter]; exact hp s t
  simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma pair_total {k m : ℕ} {j1 j2 : Fin k} (h : j1 ≠ j2) (P : (Fin k → Fin m) → ℝ) (c : ℝ)
    (hp : ∀ s t : Fin m, ∑ w ∈ univ.filter (fun w : Fin k → Fin m => w j1 = s ∧ w j2 = t), P w = c) :
    ∑ w, P w = (m : ℝ) ^ 2 * c := by
  rw [← Finset.sum_fiberwise univ (fun w : Fin k → Fin m => w j1) P]
  simp only [pair_single h P c hp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma two_indices {k : ℕ} (hk : 2 ≤ k) : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
  intro h; simp [Fin.ext_iff] at h

lemma other_index {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : ∃ j : Fin k, i ≠ j := by
  by_cases h : (i : ℕ) = 0
  · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff, h] at e⟩
  · exact ⟨⟨0, by omega⟩, fun e => h (by simp [Fin.ext_iff] at e; exact e)⟩

end NSWUGHard.AQ.Common_pf

namespace NSWUGHard.AQ.CompQ_pf
open NSWUGHard NSWUGHard.AQ.Common_pf

lemma etaPrime_pair (q : ℕ) (hprime : (q + 1).Prime) (ε : ℝ) {j1 j2 : Fin (q + 2)} (h : j1 ≠ j2)
    (s t : Fin (q + 1)) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin (q + 2) → Fin (q + 1) => w j1 = s ∧ w j2 = t),
      etaPrimeQ q ε w = 1 / ((q : ℝ) + 1) ^ 2 := by
  obtain ⟨_, hp, _⟩ := NSWUGHard.AQ.eta_facts q hprime
  unfold etaPrimeQ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp j1 j2 h s t, Finset.sum_const, nsmul_eq_mul,
    card_pair h s t]
  push_cast
  have hq : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  rw [pow_add]
  field_simp
  ring

lemma sum_single (q : ℕ) (hprime : (q + 1).Prime) (ε : ℝ) (c : Fin (q + 2)) (s : Fin (q + 1)) :
    ∑ w, etaPrimeQ q ε w * (if w c = s then 1 else 0) = 1 / ((q : ℝ) + 1) := by
  obtain ⟨c', hc'⟩ := other_index (by omega : 2 ≤ q + 2) c
  have := pair_single hc' (etaPrimeQ q ε) _ (etaPrime_pair q hprime ε hc') s
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, this]
  push_cast
  have hq : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  field_simp

lemma eta_sum (q : ℕ) (hprime : (q + 1).Prime) : ∑ w, etaQ q w = 1 := by
  obtain ⟨_, hp, _⟩ := NSWUGHard.AQ.eta_facts q hprime
  have h01 := two_indices (by omega : 2 ≤ q + 2)
  rw [pair_total h01 (etaQ q) _ (hp _ _ h01)]
  push_cast
  have hq : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  field_simp

def pos {q : ℕ} (w : Fin (q + 2) → Fin (q + 1)) : Option (Fin (q + 2)) :=
  if h : ∃ j, w j = 0 then some (Classical.choose h) else none

lemma pos_spec {q : ℕ} (w : Fin (q + 2) → Fin (q + 1)) (c : Fin (q + 2)) (h : pos w = some c) :
    w c = 0 := by
  unfold pos at h
  split_ifs at h with h1
  · cases h; exact Classical.choose_spec h1

lemma pos_isSome {q : ℕ} (w : Fin (q + 2) → Fin (q + 1)) : (pos w).isSome = true ↔ ∃ t, w t = 0 := by
  unfold pos; split_ifs with h <;> simp [h]

lemma sum_zero_ge (q : ℕ) (hprime : (q + 1).Prime) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - ε ≤ ∑ w, etaPrimeQ q ε w * (if (pos w).isSome then 1 else 0) := by
  obtain ⟨h0, _, hz⟩ := NSWUGHard.AQ.eta_facts q hprime
  have hpt : ∀ w, (1 - ε) * etaQ q w ≤ etaPrimeQ q ε w * (if (pos w).isSome then 1 else 0) := by
    intro w
    by_cases hs : (pos w).isSome = true
    · rw [if_pos hs, mul_one]; unfold etaPrimeQ
      have : 0 ≤ ε * (1 / ((q : ℝ) + 1) ^ (q + 2)) := by positivity
      linarith
    · rw [if_neg hs, mul_zero]
      have : etaQ q w = 0 := by
        by_contra hne
        exact hs ((pos_isSome w).2 (hz w hne))
      rw [this, mul_zero]
  calc 1 - ε = ∑ w, (1 - ε) * etaQ q w := by rw [← Finset.mul_sum, eta_sum q hprime, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun w _ => hpt w

lemma prodswap (q R : ℕ) (G : Fin R → (Fin (q + 2) → Fin (q + 1)) → ℝ) :
    ∑ t : Fin (q + 2) → Fin R → Fin (q + 1), ∏ r : Fin R, G r (fun s => t s r) =
      ∏ r : Fin R, ∑ w, G r w := by
  rw [← (Equiv.piComm (fun (_ : Fin (q + 2)) (_ : Fin R) => Fin (q + 1))).symm.sum_comp]
  have : ∀ W : Fin R → Fin (q + 2) → Fin (q + 1),
      (∏ r : Fin R, G r (fun s =>
        (Equiv.piComm (fun (_ : Fin (q + 2)) (_ : Fin R) => Fin (q + 1))).symm W s r))
        = ∏ r : Fin R, G r (W r) := fun W => rfl
  simp only [this]
  rw [Fintype.prod_sum]

def realloc {q R : ℕ} (i : Fin R) (X : Allocation (AgentQ q R) (GoodQ q R)) :
    Allocation (AgentQ q R) (GoodQ q R)
  | Sum.inl t => (pos (fun s => t s i)).map (fun c => t c)
  | Sum.inr k => X (Sum.inr k)

end NSWUGHard.AQ.CompQ_pf

open NSWUGHard NSWUGHard.AQ.CompQ_pf NSWUGHard.AQ.Common_pf in
theorem solution (q : ℕ) (hprime : (q + 1).Prime) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (R : ℕ) (hR : 0 < R) (X : Allocation (AgentQ q R) (GoodQ q R)) (i : Fin R)
    (hdict : ∀ x, fXQ X x = if 0 < x i then 1 else 0) :
    ∃ X' : Allocation (AgentQ q R) (GoodQ q R), fXQ X' = fXQ X ∧
      ∀ u, u ∉ largeRecipientsQ X →
        (1 - ε) / ((q : ℝ) + 1) ^ (R - 1) ≤ bundleValue (famQVal q R ε) X' u := by
  have hLR : largeRecipientsQ (realloc i X) = largeRecipientsQ X := by
    unfold largeRecipientsQ; rfl
  refine ⟨realloc i X, by unfold fXQ; rw [hLR], fun u hu => ?_⟩
  have hui : u i = 0 := by
    have h := hdict u
    unfold fXQ at h; rw [if_neg hu] at h
    by_contra hne
    have : 0 < u i := by
      rcases Fin.pos_iff_ne_zero.mpr hne with h'; exact h'
    rw [if_pos this] at h; norm_num at h
  -- lower bound bundle value by small goods
  have hb : ∑ t : Fin (q + 2) → AgentQ q R,
      (if realloc i X (Sum.inl t) = some u then famQVal q R ε u (Sum.inl t) else 0) ≤
      bundleValue (famQVal q R ε) (realloc i X) u := by
    unfold bundleValue; rw [Fintype.sum_sum_type]
    have : 0 ≤ ∑ k : Fin (q * (q + 1) ^ (R - 1)),
        (if realloc i X (Sum.inr k) = some u then famQVal q R ε u (Sum.inr k) else 0) := by
      refine Finset.sum_nonneg fun k _ => ?_
      split_ifs
      · simp only [famQVal]; positivity
      · rfl
    convert (le_add_of_nonneg_right this) using 2
    · congr 1; funext t; by_cases h : realloc i X (Sum.inl t) = some u <;> simp [h]
    · congr 1; funext k; by_cases h : realloc i X (Sum.inr k) = some u <;> simp [h]
  refine le_trans ?_ hb
  -- rewrite the small-good sum
  have hpt : ∀ t : Fin (q + 2) → AgentQ q R,
      (if realloc i X (Sum.inl t) = some u then famQVal q R ε u (Sum.inl t) else 0) =
      ∑ c : Fin (q + 2), ∏ r : Fin R, etaPrimeQ q ε (fun s => t s r) *
        ((if r = i then (if pos (fun s => t s r) = some c then (1:ℝ) else 0) else 1) *
          (if t c r = u r then 1 else 0)) := by
    intro t
    simp_rw [Finset.prod_mul_distrib]
    have hA : ∀ c : Fin (q + 2), (∏ r : Fin R,
        (if r = i then (if pos (fun s => t s r) = some c then (1:ℝ) else 0) else 1)) =
        (if pos (fun s => t s i) = some c then 1 else 0) := by
      intro c; rw [Finset.prod_ite_eq']; simp
    have hB : ∀ c : Fin (q + 2), (∏ r : Fin R, (if t c r = u r then (1:ℝ) else 0)) =
        if t c = u then 1 else 0 := by
      intro c; rw [Finset.prod_boole]; simp [funext_iff]
    simp only [hA, hB]
    have hp : (∏ r : Fin R, etaPrimeQ q ε (fun s => t s r)) = pQ q R ε t := rfl
    rw [hp]
    show (if (pos (fun s => t s i)).map (fun c => t c) = some u then
      famQVal q R ε u (Sum.inl t) else 0) = _
    rcases hpos : pos (fun s => t s i) with _ | c0
    · simp
    · simp only [Option.map_some, Option.some.injEq]
      rw [Finset.sum_eq_single c0]
      · by_cases htc : t c0 = u
        · rw [if_pos htc, if_pos rfl, if_pos htc]; simp only [famQVal]; rw [if_pos ⟨c0, htc⟩]; ring
        · rw [if_neg htc, if_neg htc]; ring
      · intro c _ hc; rw [if_neg (fun h => hc h.symm)]; ring
      · simp
  rw [Finset.sum_congr rfl fun t _ => hpt t, Finset.sum_comm]
  have hc : ∀ c : Fin (q + 2), ∑ t : Fin (q + 2) → AgentQ q R, ∏ r : Fin R, etaPrimeQ q ε (fun s => t s r) *
        ((if r = i then (if pos (fun s => t s r) = some c then (1:ℝ) else 0) else 1) *
          (if t c r = u r then 1 else 0)) =
      (∑ w, etaPrimeQ q ε w * (if pos w = some c then 1 else 0)) * (1 / ((q : ℝ) + 1)) ^ (R - 1) := by
    intro c
    rw [prodswap q R (fun r w => etaPrimeQ q ε w *
        ((if r = i then (if pos w = some c then (1:ℝ) else 0) else 1) * (if w c = u r then 1 else 0)))]
    rw [Fintype.prod_eq_mul_prod_compl i]
    congr 1
    · refine Finset.sum_congr rfl fun w _ => ?_
      simp only [if_true, hui]
      by_cases hp : pos w = some c
      · rw [if_pos hp, if_pos (pos_spec w c hp)]; ring
      · rw [if_neg hp]; ring
    · rw [Finset.prod_congr rfl (g := fun _ => (1:ℝ) / ((q : ℝ) + 1))]
      · simp [Finset.card_compl]
      · intro r hr
        have hri : r ≠ i := by simpa using hr
        simp only [if_neg hri, one_mul]
        exact sum_single q hprime ε c (u r)
  simp only [hc]
  rw [← Finset.sum_mul]
  have hsum : ∑ c : Fin (q + 2), ∑ w, etaPrimeQ q ε w * (if pos w = some c then (1:ℝ) else 0) =
      ∑ w, etaPrimeQ q ε w * (if (pos w).isSome then 1 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rcases hw : pos w with _ | c0
    · simp
    · simp
  rw [hsum]
  have h1 := sum_zero_ge q hprime ε hε0 hε1
  rw [one_div_pow, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right h1 (by positivity)
