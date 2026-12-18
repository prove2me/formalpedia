-- Prove2me | solution 1 for BeyondLowerQuota.theorem_6_refines_of_app_upper_quota
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:45:33.017198+00:00
-- url     : https://prove2.me/submissions/98b375e6-a718-4bf6-92a2-1bcc651dd5e4

import Mathlib
import Definitions.hex_08.hex_c2.Def_BeyondLowerQuota_Thiele
import Definitions.hex_49.hex_38.Def_BeyondLowerQuota_Apportionment
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace BLQ_T6R
open BeyondLowerQuota Finset
section General
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
variable (E : Election V C)
theorem stage_succ_subset (w : ℕ → ℕ → ℝ) (j : ℕ) :
    E.thieleStage w (j + 1) ⊆ E.thieleStage w j := fun _ h => h.1
theorem stage_antitone (w : ℕ → ℕ → ℝ) {i j : ℕ} (h : i ≤ j) :
    E.thieleStage w j ⊆ E.thieleStage w i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact (stage_succ_subset E w n).trans ih
theorem stage_sub_sizeK (w : ℕ → ℕ → ℝ) (j : ℕ) :
    E.thieleStage w j ⊆ E.sizeKCommittees := stage_antitone E w (Nat.zero_le j)
theorem argmax_nonempty (S : Set (Finset C)) (hS : S.Nonempty) (f : Finset C → ℝ) :
    (argmaxOn S f).Nonempty := by
  obtain ⟨a, ha, hmax⟩ := Set.exists_max_image S f (Set.toFinite S) hS
  exact ⟨a, ha, hmax⟩
theorem sizeK_nonempty : E.sizeKCommittees.Nonempty := by
  obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset C))
    (n := E.k) (by simpa using E.k_le_card)
  exact ⟨t, ht⟩
theorem stage_nonempty (w : ℕ → ℕ → ℝ) (j : ℕ) : (E.thieleStage w j).Nonempty := by
  induction j with
  | zero => exact sizeK_nonempty E
  | succ n ih => exact argmax_nonempty _ ih _
theorem composite_nonempty (len : ℕ∞) (w : ℕ → ℕ → ℝ) :
    (E.compositeThiele len w).Nonempty := by
  classical
  let c : ℕ → ℕ := fun j => (E.thieleStage w j).ncard
  have hex : ∃ m, ∃ j, c j = m := ⟨c 0, 0, rfl⟩
  obtain ⟨j0, hj0⟩ := Nat.find_spec hex
  have hstab : ∀ j, j0 ≤ j → E.thieleStage w j = E.thieleStage w j0 := by
    intro j hj
    apply Set.eq_of_subset_of_ncard_le (stage_antitone E w hj)
    show c j0 ≤ c j
    rw [hj0]; exact Nat.find_min' hex ⟨j, rfl⟩
  obtain ⟨W, hW⟩ := stage_nonempty E w j0
  refine ⟨W, fun j _ => ?_⟩
  rcases le_total (j + 1) j0 with h | h
  · exact stage_antitone E w h hW
  · rw [hstab _ h]; exact hW
theorem mem_composite_stage {len : ℕ∞} {w : ℕ → ℕ → ℝ} {W : Finset C}
    (hW : W ∈ E.compositeThiele len w) {j : ℕ} (hj : (j : ℕ∞) < len) :
    W ∈ E.thieleStage w j ∧ ∀ W' ∈ E.thieleStage w j,
      E.thieleScore (w j) W' ≤ E.thieleScore (w j) W := hW j hj
noncomputable def ccStage : Set (Finset C) := E.thieleStage adamsAVSeq 1
theorem ccStage_eq : ccStage E = argmaxOn E.sizeKCommittees (E.thieleScore ccWeight) := by
  simp [ccStage, Election.thieleStage, adamsAVSeq]
theorem ccStage_sub : ccStage E ⊆ E.sizeKCommittees := by
  rw [ccStage_eq]; exact fun _ h => h.1
theorem weightScore_cctype (f : ℕ → ℝ) (hf : ∀ s, 2 ≤ s → f s = 0) (t : ℕ) :
    weightScore f t = f 1 * weightScore ccWeight t := by
  induction t with
  | zero => simp [weightScore]
  | succ n ih =>
    unfold weightScore at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), mul_add, ← ih]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [ccWeight]
    · rw [hf (n + 1) (by omega)]; simp [ccWeight]; omega
theorem thieleScore_cctype (f : ℕ → ℝ) (hf : ∀ s, 2 ≤ s → f s = 0) (W : Finset C) :
    E.thieleScore f W = f 1 * E.thieleScore ccWeight W := by
  unfold Election.thieleScore
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => weightScore_cctype f hf _
theorem argmax_scale (S : Set (Finset C)) (f : Finset C → ℝ) (a : ℝ) (ha : 0 < a) :
    argmaxOn S (fun W => a * f W) = argmaxOn S f := by
  ext W
  simp only [argmaxOn, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun W' h => le_of_mul_le_mul_left (h2 W' h) ha⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun W' h => mul_le_mul_of_nonneg_left (h2 W' h) ha.le⟩
theorem argmax_const (S : Set (Finset C)) : argmaxOn S (fun _ => (0 : ℝ)) = S := by
  ext W; simp [argmaxOn]
theorem argmax_cc_ccStage : argmaxOn (ccStage E) (E.thieleScore ccWeight) = ccStage E := by
  ext W
  constructor
  · exact fun h => h.1
  · intro hW
    refine ⟨hW, fun W' hW' => ?_⟩
    rw [ccStage_eq] at hW hW'
    exact hW.2 W' hW'.1
theorem stage_cc (len : ℕ∞) (w : ℕ → ℕ → ℝ) (hw : IsCompositeThieleSeq len w) (j : ℕ)
    (hj : ∀ i < j, (i : ℕ∞) < len ∧ ∀ s, 2 ≤ s → w i s = 0) :
    E.thieleStage w j = if (∃ i < j, 0 < w i 1) then ccStage E else E.sizeKCommittees := by
  induction j with
  | zero => simp [Election.thieleStage]
  | succ n ih =>
    have ihn := ih (fun i hi => hj i (by omega))
    obtain ⟨hlen, hcc⟩ := hj n (by omega)
    have hnn : 0 ≤ w n 1 := (hw.2 n hlen).1 1 le_rfl
    show argmaxOn (E.thieleStage w n) (E.thieleScore (w n)) = _
    have hsc : E.thieleScore (w n) = fun W => w n 1 * E.thieleScore ccWeight W :=
      funext fun W => thieleScore_cctype E _ hcc W
    rw [hsc, ihn]
    rcases hnn.lt_or_eq with hp | h0
    · rw [argmax_scale _ _ _ hp]
      have : ∃ i < n + 1, 0 < w i 1 := ⟨n, by omega, hp⟩
      rw [if_pos this]
      split_ifs
      · exact argmax_cc_ccStage E
      · rw [ccStage_eq]
    · rw [← h0]; simp only [zero_mul]; rw [argmax_const]
      have hiff : (∃ i < n + 1, 0 < w i 1) ↔ (∃ i < n, 0 < w i 1) := by
        constructor
        · rintro ⟨i, hi, hpos⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
          · exact ⟨i, h, hpos⟩
          · subst h; rw [← h0] at hpos; exact absurd hpos (lt_irrefl _)
        · rintro ⟨i, hi, hpos⟩; exact ⟨i, by omega, hpos⟩
      simp only [hiff]
theorem ccStage_sub_stage (len : ℕ∞) (w : ℕ → ℕ → ℝ) (hw : IsCompositeThieleSeq len w) (j : ℕ)
    (hj : ∀ i < j, (i : ℕ∞) < len ∧ ∀ s, 2 ≤ s → w i s = 0) :
    ccStage E ⊆ E.thieleStage w j := by
  rw [stage_cc E len w hw j hj]
  split_ifs
  · exact le_rfl
  · exact ccStage_sub E
end General
theorem wf_anti {f : ℕ → ℝ} (hf : IsWeightFunction f) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    f b ≤ f a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (hf.2 n (by omega)).trans ih
theorem wf_cctype {f : ℕ → ℝ} (hf : IsWeightFunction f) (h2 : f 2 ≤ 0) :
    ∀ s, 2 ≤ s → f s = 0 := by
  intro s hs
  exact le_antisymm ((wf_anti hf (by norm_num) hs).trans h2) (hf.1 s (by omega))
end BLQ_T6R
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace BLQ_T6R
open BeyondLowerQuota Finset
section Party
variable {t : ℕ} {p : Fin t → ℕ} {k : ℕ}
def pE (t : ℕ) (p : Fin t → ℕ) (k : ℕ) (hp : ∀ ℓ, 0 < p ℓ) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    Election (Σ ℓ : Fin t, Fin (p ℓ)) (Fin t × Fin k) where
  A v := univ.filter (fun c : Fin t × Fin k => c.1 = v.1)
  k := k
  one_le_k := hk
  k_le_card := by simp [Fintype.card_prod]; nlinarith
  supported c := ⟨⟨c.1, ⟨0, hp c.1⟩⟩, by simp⟩
def seats (W : Finset (Fin t × Fin k)) (ℓ : Fin t) : ℕ := (W.filter (fun c => c.1 = ℓ)).card
variable (hp : ∀ ℓ, 0 < p ℓ) (hk : 1 ≤ k) (ht : 1 ≤ t)
theorem pE_A (v : Σ ℓ : Fin t, Fin (p ℓ)) :
    (pE t p k hp hk ht).A v = univ.filter (fun c : Fin t × Fin k => c.1 = v.1) := rfl
theorem pE_k : (pE t p k hp hk ht).k = k := rfl
theorem pE_sat (W : Finset (Fin t × Fin k)) (v : Σ ℓ : Fin t, Fin (p ℓ)) :
    (pE t p k hp hk ht).sat W v = seats W v.1 := by
  unfold Election.sat seats
  rw [pE_A]
  congr 1
  ext c; simp [and_comm]
theorem card_A (ℓ : Fin t) : (univ.filter (fun c : Fin t × Fin k => c.1 = ℓ)).card = k := by
  have : univ.filter (fun c : Fin t × Fin k => c.1 = ℓ) = ({ℓ} : Finset (Fin t)) ×ˢ univ := by
    ext ⟨a, b⟩; simp [eq_comm]
  rw [this, card_product]; simp
theorem pE_isApp : (pE t p k hp hk ht).IsApportionment := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · by_cases h : i.1 = j.1
    · left; simp [pE_A, h]
    · right
      rw [pE_A, pE_A, Finset.disjoint_left]
      intro c h1 h2; simp at h1 h2; exact h (h1.symm.trans h2)
  · rw [pE_A, pE_k]; exact card_A _
theorem pE_party (v : Σ ℓ : Fin t, Fin (p ℓ)) :
    (pE t p k hp hk ht).party v = univ.filter (fun u : Σ ℓ : Fin t, Fin (p ℓ) => u.1 = v.1) := by
  ext u
  unfold Election.party
  rw [mem_filter, mem_filter]
  simp only [mem_univ, true_and]
  rw [pE_A, pE_A]
  constructor
  · intro h
    have hm : ((u.1, ⟨0, hk⟩) : Fin t × Fin k) ∈ univ.filter (fun c : Fin t × Fin k => c.1 = u.1) := by
      simp
    rw [h] at hm; simpa using hm
  · intro h; rw [h]
theorem card_party (ℓ : Fin t) :
    (univ.filter (fun u : Σ ℓ : Fin t, Fin (p ℓ) => u.1 = ℓ)).card = p ℓ := by
  have : univ.filter (fun u : Σ ℓ : Fin t, Fin (p ℓ) => u.1 = ℓ) =
      (univ : Finset (Fin (p ℓ))).map ⟨fun j => ⟨ℓ, j⟩, fun a b h => by simpa using h⟩ := by
    ext u
    obtain ⟨m, j⟩ := u
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro rfl; exact ⟨j, rfl⟩
    · rintro ⟨j', h⟩; cases h; rfl
  rw [this, card_map]; simp
theorem pE_cardV : Fintype.card (Σ ℓ : Fin t, Fin (p ℓ)) = ∑ ℓ, p ℓ := by
  rw [Fintype.card_sigma]; simp
theorem pE_quota_party (v : Σ ℓ : Fin t, Fin (p ℓ)) :
    (pE t p k hp hk ht).quota ((pE t p k hp hk ht).party v) =
      (k : ℝ) * (p v.1 : ℝ) / ((∑ ℓ, p ℓ : ℕ) : ℝ) := by
  unfold Election.quota
  rw [pE_party, card_party, pE_cardV, pE_k]
theorem pE_upper (W : Finset (Fin t × Fin k)) (h : (pE t p k hp hk ht).AppUpperQuota W)
    (ℓ : Fin t) : (seats W ℓ : ℤ) ≤ ⌈(k : ℝ) * (p ℓ : ℝ) / ((∑ ℓ, p ℓ : ℕ) : ℝ)⌉ := by
  have := h ⟨ℓ, ⟨0, hp ℓ⟩⟩
  rwa [pE_sat, pE_quota_party] at this
theorem pE_score (f : ℕ → ℝ) (W : Finset (Fin t × Fin k)) :
    (pE t p k hp hk ht).thieleScore f W = ∑ ℓ, (p ℓ : ℝ) * weightScore f (seats W ℓ) := by
  unfold Election.thieleScore
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp [pE_sat]
end Party
theorem card_eq_sum_seats {t k : ℕ} (W : Finset (Fin t × Fin k)) : W.card = ∑ ℓ, seats W ℓ := by
  unfold seats
  exact Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)
theorem seats_le {t k : ℕ} (W : Finset (Fin t × Fin k)) (ℓ : Fin t) : seats W ℓ ≤ k := by
  unfold seats
  calc (W.filter (fun c => c.1 = ℓ)).card ≤ (univ.filter (fun c : Fin t × Fin k => c.1 = ℓ)).card :=
        card_le_card (filter_subset_filter _ (subset_univ _))
    _ = k := card_A ℓ
theorem exchange {t k : ℕ} (W : Finset (Fin t × Fin k)) (ℓ ℓ' : Fin t) (hne : ℓ ≠ ℓ')
    (h1 : 1 ≤ seats W ℓ) (h2 : seats W ℓ' < k) :
    ∃ W' : Finset (Fin t × Fin k), W'.card = W.card ∧ seats W' ℓ = seats W ℓ - 1 ∧
      seats W' ℓ' = seats W ℓ' + 1 ∧ ∀ m, m ≠ ℓ → m ≠ ℓ' → seats W' m = seats W m := by
  obtain ⟨x, hx⟩ : (W.filter (fun c => c.1 = ℓ)).Nonempty := by
    rw [← Finset.card_pos]; unfold seats at h1; omega
  rw [mem_filter] at hx
  obtain ⟨y, hy⟩ : ((univ.filter (fun c : Fin t × Fin k => c.1 = ℓ')) \ W).Nonempty := by
    rw [← Finset.card_pos]
    have hsub : W.filter (fun c => c.1 = ℓ') ⊆ univ.filter (fun c : Fin t × Fin k => c.1 = ℓ') :=
      filter_subset_filter _ (subset_univ _)
    have := card_sdiff_add_card_inter (univ.filter (fun c : Fin t × Fin k => c.1 = ℓ')) W
    have hint : (univ.filter (fun c : Fin t × Fin k => c.1 = ℓ')) ∩ W = W.filter (fun c => c.1 = ℓ') := by
      ext c; simp [and_comm]
    rw [hint, card_A] at this
    unfold seats at h2; omega
  rw [mem_sdiff, mem_filter] at hy
  have hxy : x ≠ y := fun h => hy.2 (h ▸ hx.1)
  have hyW : y ∉ W.erase x := fun h => hy.2 (mem_of_mem_erase h)
  refine ⟨insert y (W.erase x), ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hyW, card_erase_of_mem hx.1]
    have : 1 ≤ W.card := card_pos.2 ⟨x, hx.1⟩
    omega
  · unfold seats
    rw [filter_insert, if_neg (by rw [hy.1.2]; exact hne.symm), filter_erase,
      card_erase_of_mem (mem_filter.2 hx)]
  · unfold seats
    rw [filter_insert, if_pos hy.1.2, card_insert_of_notMem, filter_erase,
      erase_eq_of_notMem]
    · simp [hx.2, hne]
    · simp [hyW]
  · intro m hm1 hm2
    unfold seats
    rw [filter_insert, if_neg (by rw [hy.1.2]; exact hm2.symm), filter_erase,
      erase_eq_of_notMem]
    simp [hx.2, hm1.symm]
theorem ws_succ (f : ℕ → ℝ) (n : ℕ) : weightScore f (n + 1) = weightScore f n + f (n + 1) := by
  unfold weightScore; rw [Finset.sum_Icc_succ_top (by omega)]
theorem score_exchange {t : ℕ} (q : Fin t → ℝ) (f : ℕ → ℝ) (a a' : Fin t → ℕ) (ℓ ℓ' : Fin t)
    (hne : ℓ ≠ ℓ') (h1 : 1 ≤ a ℓ) (ha1 : a' ℓ = a ℓ - 1) (ha2 : a' ℓ' = a ℓ' + 1)
    (ha3 : ∀ m, m ≠ ℓ → m ≠ ℓ' → a' m = a m) :
    ∑ m, q m * weightScore f (a' m) =
      ∑ m, q m * weightScore f (a m) + q ℓ' * f (a ℓ' + 1) - q ℓ * f (a ℓ) := by
  have hpt : ∀ m, q m * weightScore f (a' m) = q m * weightScore f (a m) +
      ((if m = ℓ' then q ℓ' * f (a ℓ' + 1) else 0) - (if m = ℓ then q ℓ * f (a ℓ) else 0)) := by
    intro m
    by_cases hm : m = ℓ
    · subst hm
      rw [if_neg hne, if_pos rfl, ha1]
      have : a m = (a m - 1) + 1 := by omega
      conv_rhs => rw [this, ws_succ]
      rw [← this]; ring
    · by_cases hm' : m = ℓ'
      · subst hm'; rw [if_pos rfl, if_neg hm, ha2, ws_succ]; ring
      · rw [if_neg hm, if_neg hm', ha3 m hm hm']; ring
  rw [Finset.sum_congr rfl fun m _ => hpt m, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' univ ℓ', Finset.sum_ite_eq' univ ℓ]
  simp; ring
end BLQ_T6R
namespace BLQ_T6R
open BeyondLowerQuota Finset
def pf (N x y : ℕ) : Fin (N + 1) → ℕ := fun ℓ => if ℓ = 0 then x else y
theorem pf_zero (N x y : ℕ) : pf N x y 0 = x := by simp [pf]
theorem pf_succ (N x y : ℕ) (i : Fin N) : pf N x y i.succ = y := by simp [pf, Fin.succ_ne_zero]
theorem pf_pos {N x y : ℕ} (hx : 0 < x) (hy : 0 < y) : ∀ ℓ, 0 < pf N x y ℓ := by
  intro ℓ; unfold pf; split_ifs <;> assumption
theorem pf_sum (N x y : ℕ) : ∑ ℓ, pf N x y ℓ = x + N * y := by
  rw [Fin.sum_univ_succ]; simp [pf_zero, pf_succ]
theorem quota_le {k x n b : ℕ} (hn : 0 < n) (h : k * x ≤ b * n) :
    (k : ℝ) * (x : ℝ) / (n : ℝ) ≤ b := by
  rw [div_le_iff₀ (by exact_mod_cast hn)]; exact_mod_cast h
theorem seats_le_of_quota {s : ℕ} {qq : ℝ} {b : ℕ} (hs : (s : ℤ) ≤ ⌈qq⌉) (hq : qq ≤ b) :
    s ≤ b := by
  have h1 : ⌈qq⌉ ≤ (b : ℤ) := Int.ceil_le.2 (by exact_mod_cast hq)
  exact_mod_cast hs.trans h1
theorem ws_cc (n : ℕ) : weightScore ccWeight n = if 1 ≤ n then 1 else 0 := by
  induction n with
  | zero => simp [weightScore]
  | succ n ih =>
    rw [ws_succ, ih]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [ccWeight]
    · simp [ccWeight, show 1 ≤ n by omega, show n ≠ 0 by omega]
section Inst
variable {t : ℕ} {p : Fin t → ℕ} {k : ℕ} (hp : ∀ ℓ, 0 < p ℓ) (hk : 1 ≤ k) (ht : 1 ≤ t)
theorem pE_cc_le (W : Finset (Fin t × Fin k)) :
    (pE t p k hp hk ht).thieleScore ccWeight W ≤ ∑ ℓ, (p ℓ : ℝ) := by
  rw [pE_score]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [ws_cc]; split_ifs <;> simp
theorem pE_cc_full (W : Finset (Fin t × Fin k)) (hcov : ∀ ℓ, 1 ≤ seats W ℓ) :
    (pE t p k hp hk ht).thieleScore ccWeight W = ∑ ℓ, (p ℓ : ℝ) := by
  rw [pE_score]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [ws_cc, if_pos (hcov ℓ)]; ring
theorem mem_ccStage_of_cover (W : Finset (Fin t × Fin k)) (hcard : W.card = k)
    (hcov : ∀ ℓ, 1 ≤ seats W ℓ) : W ∈ ccStage (pE t p k hp hk ht) := by
  rw [ccStage_eq]
  refine ⟨hcard, fun W' _ => ?_⟩
  rw [pE_cc_full hp hk ht W hcov]; exact pE_cc_le hp hk ht W'
theorem exch_ineq {t k : ℕ} (q : Fin t → ℝ) (f : ℕ → ℝ) (W0 : Finset (Fin t × Fin k))
    (P : Finset (Fin t × Fin k) → Prop)
    (hmax : ∀ W', P W' → ∑ m, q m * weightScore f (seats W' m) ≤
      ∑ m, q m * weightScore f (seats W0 m))
    (ℓ ℓ' : Fin t) (hne : ℓ ≠ ℓ') (h1 : 1 ≤ seats W0 ℓ) (h2 : seats W0 ℓ' < k)
    (hP : ∀ W' : Finset (Fin t × Fin k), W'.card = W0.card → seats W' ℓ = seats W0 ℓ - 1 →
      seats W' ℓ' = seats W0 ℓ' + 1 → (∀ m, m ≠ ℓ → m ≠ ℓ' → seats W' m = seats W0 m) → P W') :
    q ℓ' * f (seats W0 ℓ' + 1) ≤ q ℓ * f (seats W0 ℓ) := by
  obtain ⟨W', hc, hs1, hs2, hs3⟩ := exchange W0 ℓ ℓ' hne h1 h2
  have := hmax W' (hP W' hc hs1 hs2 hs3)
  rw [score_exchange q f (seats W0) (seats W') ℓ ℓ' hne h1 hs1 hs2 hs3] at this
  linarith
theorem cover_of_ccStage (htk : t ≤ k) (W : Finset (Fin t × Fin k))
    (hW : W ∈ ccStage (pE t p k hp hk ht)) : ∀ ℓ, 1 ≤ seats W ℓ := by
  by_contra hne
  push Not at hne
  obtain ⟨ℓ0, h0⟩ := hne
  have hW' := hW
  rw [ccStage_eq] at hW'
  have hcard : W.card = k := hW'.1
  obtain ⟨ℓ1, h1⟩ : ∃ ℓ1, 2 ≤ seats W ℓ1 := by
    by_contra hall
    push Not at hall
    have hs := card_eq_sum_seats W
    rw [← Finset.add_sum_erase _ _ (mem_univ ℓ0)] at hs
    have hle : ∑ x ∈ univ.erase ℓ0, seats W x ≤ ∑ x ∈ univ.erase ℓ0, 1 :=
      Finset.sum_le_sum fun x _ => by have := hall x; omega
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hle
    omega
  have hne : ℓ1 ≠ ℓ0 := by rintro rfl; omega
  have := exch_ineq (fun m => (p m : ℝ)) ccWeight W (fun W' => W'.card = k) (fun W' hW'' => by
      rw [← pE_score hp hk ht, ← pE_score hp hk ht]; exact hW'.2 W' hW'')
    ℓ1 ℓ0 hne (by omega) (by omega) (fun W' hc _ _ _ => by rw [hc, hcard])
  have e0 : seats W ℓ0 = 0 := by omega
  rw [e0] at this
  simp only [zero_add, ccWeight, le_refl, if_true] at this
  rw [if_neg (by omega)] at this
  have := hp ℓ0
  have : (0 : ℝ) < p ℓ0 := by exact_mod_cast this
  linarith
end Inst
theorem cov_P {t k : ℕ} (W0 W' : Finset (Fin t × Fin k)) (ℓ ℓ' : Fin t)
    (hcov : ∀ m, 1 ≤ seats W0 m) (h2 : 2 ≤ seats W0 ℓ) :
    W'.card = W0.card → seats W' ℓ = seats W0 ℓ - 1 → seats W' ℓ' = seats W0 ℓ' + 1 →
      (∀ m, m ≠ ℓ → m ≠ ℓ' → seats W' m = seats W0 m) →
      W'.card = W0.card ∧ ∀ m, 1 ≤ seats W' m := by
  intro hc e1 e2 e3
  refine ⟨hc, fun m => ?_⟩
  by_cases hm : m = ℓ
  · subst hm; omega
  · by_cases hm' : m = ℓ'
    · subst hm'; omega
    · rw [e3 m hm hm']; exact hcov m
theorem fam1 (f : ℕ → ℝ) (hf : IsWeightFunction f) (h : ℕ) (hh : 1 ≤ h)
    (W0 : Finset (Fin (h + 1) × Fin 2)) (hcard : W0.card = 2) (hle : ∀ ℓ, seats W0 ℓ ≤ 1)
    (hmax : ∀ W' : Finset (Fin (h + 1) × Fin 2), W'.card = W0.card →
      ∑ m, ((pf h h 1 m : ℕ) : ℝ) * weightScore f (seats W' m) ≤
      ∑ m, ((pf h h 1 m : ℕ) : ℝ) * weightScore f (seats W0 m)) :
    (h : ℝ) * f 2 ≤ f 1 := by
  have hsum := card_eq_sum_seats W0
  rw [Fin.sum_univ_succ, hcard] at hsum
  have h0 := hle 0
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Finset (Fin h)), (fun _ => 0) i < seats W0 i.succ := by
    apply exists_lt_of_sum_lt; simp; omega
  have hi1 : seats W0 i.succ = 1 := le_antisymm (hle _) hi
  have := exch_ineq (fun m => ((pf h h 1 m : ℕ) : ℝ)) f W0 (fun W' => W'.card = W0.card) hmax
    i.succ 0 (Fin.succ_ne_zero i) (by omega) (by omega) (fun W' hc _ _ _ => hc)
  simp only [pf_zero, pf_succ, hi1, Nat.cast_one, one_mul] at this
  have hmono : f 2 ≤ f (seats W0 0 + 1) := wf_anti hf (by omega) (by omega)
  have : 0 ≤ (h : ℝ) := by positivity
  nlinarith
theorem fam3 (f : ℕ → ℝ) (hf : IsWeightFunction f) (h r : ℕ) (hh : 1 ≤ h) (hr : 1 ≤ r)
    (W0 : Finset (Fin (h + 1) × Fin (h * r + 2))) (hcard : W0.card = h * r + 2)
    (hcov : ∀ ℓ, 1 ≤ seats W0 ℓ) (h0 : seats W0 0 ≤ 1)
    (hmax : ∀ W' : Finset (Fin (h + 1) × Fin (h * r + 2)),
      (W'.card = W0.card ∧ ∀ m, 1 ≤ seats W' m) →
      ∑ m, ((pf h h (h * r + 1) m : ℕ) : ℝ) * weightScore f (seats W' m) ≤
      ∑ m, ((pf h h (h * r + 1) m : ℕ) : ℝ) * weightScore f (seats W0 m)) :
    (h : ℝ) * f 2 ≤ ((h * r + 1 : ℕ) : ℝ) * f (r + 1) := by
  have hsum := card_eq_sum_seats W0
  rw [Fin.sum_univ_succ, hcard] at hsum
  have e0 : seats W0 0 = 1 := le_antisymm h0 (hcov 0)
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Finset (Fin h)), (fun _ => r) i < seats W0 i.succ := by
    apply exists_lt_of_sum_lt; simp; rw [e0] at hsum; nlinarith
  have := exch_ineq (fun m => ((pf h h (h * r + 1) m : ℕ) : ℝ)) f W0 _ hmax
    i.succ 0 (Fin.succ_ne_zero i) (by omega) (by rw [e0]; nlinarith)
    (cov_P W0 · i.succ 0 hcov (by simp at hi; omega))
  simp only [pf_zero, pf_succ, e0] at this
  rw [show (1 : ℕ) + 1 = 2 from rfl] at this
  have hmono : f (seats W0 i.succ) ≤ f (r + 1) := wf_anti hf (by omega) (by simp at hi; omega)
  have hc : 0 ≤ ((h * r + 1 : ℕ) : ℝ) := by positivity
  exact this.trans (mul_le_mul_of_nonneg_left hmono hc)
theorem fam4 (f : ℕ → ℝ) (hf : IsWeightFunction f) (h r : ℕ) (hh : 2 ≤ h) (hr : 2 ≤ r)
    (hf2 : 0 < f 2) (hk3 : f 2 ≤ ((r : ℝ) - 1) * f r)
    (W0 : Finset (Fin (h * r + 1) × Fin (h * r + r + 1))) (hcard : W0.card = h * r + r + 1)
    (hcov : ∀ ℓ, 1 ≤ seats W0 ℓ) (h0 : seats W0 0 ≤ r)
    (hmax : ∀ W' : Finset (Fin (h * r + 1) × Fin (h * r + r + 1)),
      (W'.card = W0.card ∧ ∀ m, 1 ≤ seats W' m) →
      ∑ m, ((pf (h * r) (h * r - 1) h m : ℕ) : ℝ) * weightScore f (seats W' m) ≤
      ∑ m, ((pf (h * r) (h * r - 1) h m : ℕ) : ℝ) * weightScore f (seats W0 m)) :
    ((h : ℝ) * r - 1) * f (r + 1) ≤ h * f 2 := by
  have hsum := card_eq_sum_seats W0
  rw [Fin.sum_univ_succ, hcard] at hsum
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Finset (Fin (h * r))), (fun _ => 1) i < seats W0 i.succ := by
    apply exists_lt_of_sum_lt; simp; omega
  simp only at hi
  have hhr : 1 ≤ h * r := by nlinarith
  have := exch_ineq (fun m => ((pf (h * r) (h * r - 1) h m : ℕ) : ℝ)) f W0 _ hmax
    i.succ 0 (Fin.succ_ne_zero i) (by omega) (by omega)
    (cov_P W0 · i.succ 0 hcov (by omega))
  simp only [pf_zero, pf_succ] at this
  have hB : ((h * r - 1 : ℕ) : ℝ) = (h : ℝ) * r - 1 := by
    rw [Nat.cast_sub hhr]; push_cast; ring
  rw [hB] at this
  have hmono : f (seats W0 i.succ) ≤ f 2 := wf_anti hf (by norm_num) (by omega)
  have hBpos : 0 ≤ (h : ℝ) * r - 1 := by
    have : (1 : ℝ) ≤ (h : ℝ) * r := by exact_mod_cast hhr
    linarith
  have hh0 : (0 : ℝ) ≤ h := by positivity
  have key : ((h : ℝ) * r - 1) * f (seats W0 0 + 1) ≤ h * f 2 := by nlinarith
  rcases Nat.lt_or_ge (seats W0 0) r with hlt | hge
  · exfalso
    have hm : f r ≤ f (seats W0 0 + 1) := wf_anti hf (by omega) (by omega)
    have hk' : ((h : ℝ) * r - 1) * f r ≤ h * f 2 := by nlinarith
    have hr1 : (1 : ℝ) ≤ (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
    have hfr : 0 ≤ f r := hf.1 r (by omega)
    have h1 : ((h : ℝ) * r - 1) * f 2 ≤ ((h : ℝ) * r - 1) * (((r : ℝ) - 1) * f r) :=
      mul_le_mul_of_nonneg_left hk3 hBpos
    have h2 : ((r : ℝ) - 1) * (((h : ℝ) * r - 1) * f r) ≤ ((r : ℝ) - 1) * (h * f 2) :=
      mul_le_mul_of_nonneg_left hk' (by linarith)
    nlinarith
  · have : seats W0 0 = r := le_antisymm h0 hge
    rw [this] at key; exact key
end BLQ_T6R
namespace BLQ_T6R
open BeyondLowerQuota Finset
theorem main (len : ℕ∞) (w : ℕ → ℕ → ℝ) (hw : IsCompositeThieleSeq len w)
    (h : SatisfiesAppUpperQuota (compositeThieleRule len w)) :
    Refines (compositeThieleRule len w) adamsAVRule := by
  have hF : ∀ {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
      (E : Election V C), E.IsApportionment → ∀ W ∈ E.compositeThiele len w, E.AppUpperQuota W :=
    fun E hE W hW => h _ _ E hE W hW
  by_cases hex : ∃ j : ℕ, (j : ℕ∞) < len ∧ 0 < w j 2
  swap
  · exfalso
    push Not at hex
    have hall : ∀ i : ℕ, (i : ℕ∞) < len → ∀ s, 2 ≤ s → w i s = 0 :=
      fun i hi => wf_cctype (hw.2 i hi) (hex i hi)
    let E2 := pE 2 (pf 1 1 2) 3 (pf_pos one_pos two_pos) (by norm_num) (by norm_num)
    have hsub : ∀ W ∈ ccStage E2, W ∈ E2.compositeThiele len w := by
      intro W hW j hj
      refine ccStage_sub_stage E2 len w hw (j + 1) (fun i hi => ?_) hW
      have hil : (i : ℕ∞) < len := lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.1 hi) hj
      exact ⟨hil, hall i hil⟩
    obtain ⟨W0, hW0⟩ := stage_nonempty E2 adamsAVSeq 1
    have hW0' : W0 ∈ ccStage E2 := hW0
    have hcov := cover_of_ccStage _ _ _ (by norm_num) W0 hW0'
    have hcard : W0.card = 3 := ccStage_sub E2 hW0'
    have hsum := card_eq_sum_seats W0
    rw [Fin.sum_univ_two, hcard] at hsum
    obtain ⟨W, hW, hs⟩ : ∃ W ∈ ccStage E2, 2 ≤ seats W 0 := by
      by_cases h2 : 2 ≤ seats W0 0
      · exact ⟨W0, hW0', h2⟩
      · have hc1 := hcov 1
        have hc0 := hcov 0
        obtain ⟨W', hc, hs1, hs2, hs3⟩ := exchange W0 1 0 (by decide) (by omega) (by omega)
        refine ⟨W', mem_ccStage_of_cover _ _ _ W' (by rw [hc, hcard]) (fun m => ?_), by omega⟩
        have : m = 0 ∨ m = 1 := by fin_cases m <;> simp
        rcases this with rfl | rfl <;> omega
    have hup := pE_upper _ _ _ W (hF E2 (pE_isApp _ _ _) W (hsub W hW)) 0
    have := seats_le_of_quota hup (quota_le (b := 1) (by rw [pf_sum]; norm_num)
      (by rw [pf_zero, pf_sum]))
    omega
  let j1 := Nat.find hex
  have hj1 : (j1 : ℕ∞) < len ∧ 0 < w j1 2 := Nat.find_spec hex
  have hcc : ∀ i < j1, (i : ℕ∞) < len ∧ ∀ s, 2 ≤ s → w i s = 0 := by
    intro i hi
    have hil : (i : ℕ∞) < len := lt_trans (by exact_mod_cast hi) hj1.1
    refine ⟨hil, wf_cctype (hw.2 i hil) ?_⟩
    have := Nat.find_min hex hi
    push Not at this
    exact this hil
  have hf : IsWeightFunction (w j1) := hw.2 j1 hj1.1
  have hf2 : 0 < w j1 2 := hj1.2
  have hmaxE : ∀ {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
      (E : Election V C) (W : Finset C), W ∈ E.compositeThiele len w →
      W ∈ E.thieleStage w j1 ∧ ∀ W' ∈ E.thieleStage w j1,
        E.thieleScore (w j1) W' ≤ E.thieleScore (w j1) W :=
    fun E W hW => hW j1 hj1.1
  by_cases hpos : ∃ i < j1, 0 < w i 1
  swap
  · exfalso
    have hst : ∀ {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
        (E : Election V C), E.thieleStage w j1 = E.sizeKCommittees := fun E => by
      rw [stage_cc E len w hw j1 hcc, if_neg hpos]
    have hbound : ∀ h : ℕ, 1 ≤ h → (h : ℝ) * w j1 2 ≤ w j1 1 := by
      intro h hh
      let E1 := pE (h + 1) (pf h h 1) 2 (pf_pos (by omega) one_pos) (by norm_num) (by omega)
      obtain ⟨W0, hW0⟩ := composite_nonempty E1 len w
      obtain ⟨hin, hmx⟩ := hmaxE E1 W0 hW0
      rw [hst] at hin hmx
      have hup := hF E1 (pE_isApp _ _ _) W0 hW0
      have hin' : W0.card = 2 := hin
      refine fam1 (w j1) hf h hh W0 hin' (fun ℓ => ?_) (fun W' hc => ?_)
      · refine seats_le_of_quota (pE_upper _ _ _ W0 hup ℓ) (quota_le ?_ ?_)
        · rw [pf_sum]; omega
        · rw [pf_sum]; unfold pf; split_ifs <;> nlinarith
      · have := hmx W' (show W'.card = 2 by rw [hc]; exact hin')
        rwa [pE_score, pE_score] at this
    obtain ⟨h, hh⟩ := exists_nat_gt (w j1 1 / w j1 2)
    have h1 : 1 ≤ h := by
      have : 0 ≤ w j1 1 / w j1 2 := div_nonneg (hf.1 1 le_rfl) hf2.le
      have : (0 : ℝ) < h := lt_of_le_of_lt this hh
      exact_mod_cast this
    have := hbound h h1
    rw [div_lt_iff₀ hf2] at hh
    linarith
  have hst : ∀ {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
      (E : Election V C), E.thieleStage w j1 = ccStage E := fun E => by
    rw [stage_cc E len w hw j1 hcc, if_pos hpos]
  have key3 : ∀ r : ℕ, 1 ≤ r → w j1 2 ≤ r * w j1 (r + 1) := by
    intro r hr
    have hb : ∀ h : ℕ, 1 ≤ h → (h : ℝ) * w j1 2 ≤ ((h * r + 1 : ℕ) : ℝ) * w j1 (r + 1) := by
      intro h hh
      let E3 := pE (h + 1) (pf h h (h * r + 1)) (h * r + 2) (pf_pos (by omega) (by omega))
        (by omega) (by omega)
      obtain ⟨W0, hW0⟩ := composite_nonempty E3 len w
      obtain ⟨hin, hmx⟩ := hmaxE E3 W0 hW0
      rw [hst] at hin hmx
      have hcard : W0.card = h * r + 2 := ccStage_sub E3 hin
      have hcov := cover_of_ccStage _ _ _ (by nlinarith) W0 hin
      have hup := hF E3 (pE_isApp _ _ _) W0 hW0
      refine fam3 (w j1) hf h r hh hr W0 hcard hcov ?_ (fun W' hW' => ?_)
      · refine seats_le_of_quota (pE_upper _ _ _ W0 hup 0) (quota_le ?_ ?_)
        · rw [pf_sum]; omega
        · rw [pf_zero, pf_sum]; exact Nat.le_of_eq (by ring)
      · have := hmx W' (mem_ccStage_of_cover _ _ _ W' (by rw [hW'.1, hcard]) hW'.2)
        rwa [pE_score, pE_score] at this
    by_contra hcon
    push Not at hcon
    have hδ : 0 < w j1 2 - r * w j1 (r + 1) := by linarith
    have hfr : 0 ≤ w j1 (r + 1) := hf.1 _ (by omega)
    obtain ⟨h, hh⟩ := exists_nat_gt (w j1 (r + 1) / (w j1 2 - r * w j1 (r + 1)))
    have h1 : 1 ≤ h := by
      have : 0 ≤ w j1 (r + 1) / (w j1 2 - r * w j1 (r + 1)) := div_nonneg hfr hδ.le
      have : (0 : ℝ) < h := lt_of_le_of_lt this hh
      exact_mod_cast this
    have := hb h h1
    rw [div_lt_iff₀ hδ] at hh
    push_cast at this
    nlinarith
  have key4 : ∀ r : ℕ, 2 ≤ r → r * w j1 (r + 1) ≤ w j1 2 := by
    intro r hr
    have hk3 : w j1 2 ≤ ((r : ℝ) - 1) * w j1 r := by
      have := key3 (r - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r), Nat.cast_sub (by omega : 1 ≤ r)] at this
      simpa using this
    have hb : ∀ h : ℕ, 2 ≤ h → ((h : ℝ) * r - 1) * w j1 (r + 1) ≤ h * w j1 2 := by
      intro h hh
      have hhr : 4 ≤ h * r := by nlinarith
      let E4 := pE (h * r + 1) (pf (h * r) (h * r - 1) h) (h * r + r + 1)
        (pf_pos (by omega) (by omega)) (by omega) (by omega)
      obtain ⟨W0, hW0⟩ := composite_nonempty E4 len w
      obtain ⟨hin, hmx⟩ := hmaxE E4 W0 hW0
      rw [hst] at hin hmx
      have hcard : W0.card = h * r + r + 1 := ccStage_sub E4 hin
      have hcov := cover_of_ccStage _ _ _ (by omega) W0 hin
      have hup := hF E4 (pE_isApp _ _ _) W0 hW0
      refine fam4 (w j1) hf h r hh hr hf2 hk3 W0 hcard hcov ?_ (fun W' hW' => ?_)
      · refine seats_le_of_quota (pE_upper _ _ _ W0 hup 0) (quota_le ?_ ?_)
        · rw [pf_sum]; positivity
        · rw [pf_zero, pf_sum]
          obtain ⟨b0, hb0⟩ : ∃ b0, h * r = b0 + 1 := ⟨h * r - 1, by omega⟩
          have e1 : h * r - 1 = b0 := by omega
          rw [e1, show h * r * h = (b0 + 1) * h by rw [hb0], show h * r + r + 1 = b0 + r + 2 by omega]
          have e2 : r * (b0 + (b0 + 1) * h) = r * b0 + (b0 + 1) * (b0 + 1) := by
            calc r * (b0 + (b0 + 1) * h) = r * b0 + (b0 + 1) * (h * r) := by ring
              _ = r * b0 + (b0 + 1) * (b0 + 1) := by rw [hb0]
          rw [e2]; nlinarith
      · have := hmx W' (mem_ccStage_of_cover _ _ _ W' (by rw [hW'.1, hcard]) hW'.2)
        rwa [pE_score, pE_score] at this
    by_contra hcon
    push Not at hcon
    have hδ : 0 < r * w j1 (r + 1) - w j1 2 := by linarith
    have hfr : 0 ≤ w j1 (r + 1) := hf.1 _ (by omega)
    obtain ⟨h, hh⟩ := exists_nat_gt (w j1 (r + 1) / (r * w j1 (r + 1) - w j1 2) + 2)
    have h2 : 2 ≤ h := by
      have : 0 ≤ w j1 (r + 1) / (r * w j1 (r + 1) - w j1 2) := div_nonneg hfr hδ.le
      have : (2 : ℝ) < h := by linarith
      exact_mod_cast this.le
    have := hb h h2
    have hh' : w j1 (r + 1) / (r * w j1 (r + 1) - w j1 2) < h := by linarith
    rw [div_lt_iff₀ hδ] at hh'
    nlinarith
  have hval : ∀ s : ℕ, 2 ≤ s → w j1 s = w j1 2 / ((s : ℝ) - 1) := by
    intro s hs
    obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
    have hr : 1 ≤ r := by omega
    have heq : (r : ℝ) * w j1 (r + 1) = w j1 2 := by
      rcases Nat.lt_or_ge r 2 with h1 | h2
      · have : r = 1 := by omega
        subst this; simp
      · exact le_antisymm (key4 r h2) (key3 r hr)
    have e : ((r + 1 : ℕ) : ℝ) - 1 = r := by push_cast; ring
    have hr0 : (r : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ r := by exact_mod_cast hr
                                 linarith
    rw [e, ← heq]; field_simp
  have hform : ∀ s : ℕ, 1 ≤ s →
      w j1 s = w j1 2 * adamsSecondWeight s + (w j1 1 - w j1 2) * ccWeight s := by
    intro s hs
    rcases Nat.lt_or_ge s 2 with h1 | h2
    · have : s = 1 := by omega
      subst this; simp [adamsSecondWeight, ccWeight]
    · rw [hval s h2]; simp [adamsSecondWeight, ccWeight, show ¬ s ≤ 1 by omega]; ring
  have hdec : ∀ {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
      (E : Election V C) (W : Finset C), E.thieleScore (w j1) W =
        w j1 2 * E.thieleScore adamsSecondWeight W + (w j1 1 - w j1 2) * E.thieleScore ccWeight W := by
    intro V C _ _ _ _ E W
    unfold Election.thieleScore
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold weightScore
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s hs => hform s (Finset.mem_Icc.1 hs).1
  intro V C _ _ _ _ E W hW
  obtain ⟨hin, hmx⟩ := hmaxE E W hW
  rw [hst] at hin hmx
  show W ∈ E.adamsAV
  intro j hj
  have hj2 : j < 2 := by exact_mod_cast hj
  have hcc1 : W ∈ E.thieleStage adamsAVSeq 1 := hin
  interval_cases j
  · exact hcc1
  · refine ⟨hcc1, fun W' hW' => ?_⟩
    have hW'cc : W' ∈ ccStage E := hW'
    have h1 := hmx W' hW'cc
    rw [hdec, hdec] at h1
    have hcceq : E.thieleScore ccWeight W' = E.thieleScore ccWeight W := by
      have a := hin
      have b := hW'cc
      rw [ccStage_eq] at a b
      exact le_antisymm (a.2 W' b.1) (b.2 W a.1)
    rw [hcceq] at h1
    have e : adamsAVSeq 1 = adamsSecondWeight := by simp [adamsAVSeq]
    rw [e]
    exact le_of_mul_le_mul_left (by linarith) hf2
end BLQ_T6R
open BeyondLowerQuota
theorem solution (len : ℕ∞) (w : ℕ → ℕ → ℝ)
    (hw : IsCompositeThieleSeq len w)
    (h : SatisfiesAppUpperQuota (compositeThieleRule len w)) :
    Refines (compositeThieleRule len w) adamsAVRule :=
  BLQ_T6R.main len w hw h
