-- Prove2me | solution 1 for BeyondLowerQuota.proposition_25_juq_incompatibilities
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:56:48.057719+00:00
-- url     : https://prove2.me/submissions/2b54093f-b465-4d7f-acc1-10a18c419274

import Mathlib
import Definitions.hex_2e.hex_05.Def_BeyondLowerQuota_QuotaAxioms
import Definitions.hex_be.hex_16.Def_BeyondLowerQuota_OtherAxioms
open BeyondLowerQuota
namespace BLQ_P25
def A1 : Fin 20 → Finset (Fin 14) :=
  ![{0, 2, 3}, {0, 2, 3}, {0, 2, 3}, {0, 2, 3}, {0, 1, 4}, {0, 1, 4}, {0, 1, 4}, {0, 1, 4},
    {1, 2, 5}, {1, 2, 5}, {1, 2, 5}, {1, 2, 5}, {6}, {7}, {8}, {9}, {10}, {11}, {12}, {13}]
def E1 : Election (Fin 20) (Fin 14) where
  A := A1
  k := 10
  one_le_k := by norm_num
  k_le_card := by simp
  supported := by decide
lemma E1_quota (N' : Finset (Fin 20)) : E1.quota N' = 10 * (N'.card : ℝ) / 20 := by
  simp [Election.quota, E1]
def N12 : Finset (Fin 20) := Finset.univ.filter (fun i => i.val < 12)
def S8 : Finset (Fin 14) := {6, 7, 8, 9, 10, 11, 12, 13}
def cv (i : Fin 20) : Fin 14 := if i.val < 4 then 3 else if i.val < 8 then 4 else 5
lemma facts1 : ∀ i ∈ N12, (A1 i).card = 3 ∧ cv i ∈ A1 i ∧
    (Finset.univ.filter (fun v => cv i ∈ A1 v)).card = 4 ∧
    (∀ v ∈ Finset.univ.filter (fun v => cv i ∈ A1 v), A1 v = A1 i) ∧
    (A1 i ∪ S8).card = 11 := by
  decide
lemma facts2 : ∀ d ∈ S8, (Finset.univ.filter (fun v => d ∈ A1 v)).card = 1 ∧
    ∀ v ∈ Finset.univ.filter (fun v => d ∈ A1 v), (A1 v).card = 1 := by
  decide
lemma cohesive : E1.IsWeaklyCohesive 3 {0, 1, 2, 3, 4, 5} N12 := by
  refine ⟨⟨0, by decide⟩, ?_, ?_⟩
  · rw [show N12.card = 12 from by decide, show ({0, 1, 2, 3, 4, 5} : Finset (Fin 14)).card = 6 from by decide]
    norm_num [E1]
  · intro i hi
    change 3 ≤ (A1 i ∩ _).card
    revert i; decide
lemma part1 : ∀ W : Finset (Fin 14), W.card ≤ E1.k → ¬ (E1.FJR W ∧ E1.JUQ W) := by
  intro W hWk ⟨hF, hJ⟩
  have hWk' : W.card ≤ 10 := hWk
  obtain ⟨i, hi, hsat⟩ := hF 3 _ N12 (by norm_num) cohesive
  obtain ⟨hcard3, hci, hsupc, hsame, hunion⟩ := facts1 i hi
  have hsat' : 3 ≤ (A1 i ∩ W).card := hsat
  have hAW : A1 i ⊆ W := by
    have h := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := A1 i) (s₂ := W))
      (by omega)
    rw [← h]; exact Finset.inter_subset_right
  obtain ⟨d, hdS, hdW⟩ : ∃ d ∈ S8, d ∉ W := by
    by_contra hcon
    push Not at hcon
    have := Finset.card_le_card (Finset.union_subset hAW hcon)
    omega
  obtain ⟨hsupd, hAd⟩ := facts2 d hdS
  have hsuppE : ∀ c, E1.supporters c = Finset.univ.filter (fun v => c ∈ A1 v) := fun _ => rfl
  apply hJ (cv i) d (E1.supporters d)
  refine ⟨⟨hAW hci, ?_⟩, hdW, le_refl _, ?_, ?_⟩
  · intro v hv
    rw [hsuppE] at hv
    have hq : ⌈E1.candQuota (cv i)⌉ = 2 := by
      rw [Election.candQuota, E1_quota, hsuppE, hsupc]; norm_num
    rw [hq]
    have : E1.sat W v = 3 := by
      change (A1 v ∩ W).card = 3
      rw [hsame v hv, Finset.inter_eq_left.mpr hAW, hcard3]
    rw [this]; norm_num
  · rw [hsuppE]; exact Finset.card_pos.mp (by omega)
  · intro v hv
    rw [hsuppE] at hv
    have hq : ⌈E1.quota (E1.supporters d)⌉ = 1 := by
      rw [E1_quota, hsuppE, hsupd]; norm_num [Int.ceil_eq_iff]
    rw [hq]
    have : E1.sat ((insert d W).erase (cv i)) v ≤ 1 := by
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := E1.A v) (s₂ := (insert d W).erase (cv i)))
      have h := hAd v hv
      simp only [Election.sat]
      change _ ≤ (A1 v).card at this
      omega
    exact_mod_cast this
def A2 : Fin 12 → Finset (Fin 5) :=
  ![{0, 1}, {0, 1}, {0, 1}, {0}, {0}, {0}, {2, 3}, {2, 3}, {2, 4}, {2, 4}, {3, 4}, {3, 4}]
def E2 : Election (Fin 12) (Fin 5) where
  A := A2
  k := 4
  one_le_k := by norm_num
  k_le_card := by simp
  supported := by decide
lemma E2_quota (N' : Finset (Fin 12)) : E2.quota N' = 4 * (N'.card : ℝ) / 12 := by
  simp [Election.quota, E2]
lemma g2_card : ∀ t : Fin 4, (Finset.univ.filter
    (fun i => (![1, 1, 1, 0, 0, 0, 2, 2, 2, 3, 3, 3] : Fin 12 → Fin 4) i = t)).card = 3 := by
  decide
lemma f2_inj : Function.Injective (![0, 1, 2, 4] : Fin 4 → Fin 5) := by decide
lemma f2_mem : ∀ t : Fin 4, (![0, 1, 2, 4] : Fin 4 → Fin 5) t ∈ ({0, 1, 2, 4} : Finset (Fin 5)) := by
  decide
lemma g2_app : ∀ i : Fin 12, (![0, 1, 2, 4] : Fin 4 → Fin 5)
    ((![1, 1, 1, 0, 0, 0, 2, 2, 2, 3, 3, 3] : Fin 12 → Fin 4) i) ∈ A2 i := by
  decide
lemma part2a : ∃ W : Finset (Fin 5), W.card ≤ E2.k ∧ E2.PerfectRep W := by
  refine ⟨{0, 1, 2, 4}, by decide, ?_⟩
  refine ⟨(![1, 1, 1, 0, 0, 0, 2, 2, 2, 3, 3, 3] : Fin 12 → Fin 4), (![0, 1, 2, 4] : Fin 4 → Fin 5),
    ?_, f2_inj, f2_mem, g2_app⟩
  intro t
  erw [g2_card t]
  norm_num [E2]
lemma part2b : ∀ W : Finset (Fin 5), W.card ≤ E2.k → ¬ (E2.PerfectRep W ∧ E2.JUQ W) := by
  intro W hWk ⟨⟨g, f, hcard, hinj, hfW, happ⟩, hJ⟩
  have hWk' : W.card ≤ 4 := hWk
  have happ' : ∀ i, f (g i) ∈ A2 i := happ
  have h3 : f (g 3) = 0 := by simpa [A2] using happ' 3
  have h4 : f (g 4) = 0 := by simpa [A2] using happ' 4
  have h5 : f (g 5) = 0 := by simpa [A2] using happ' 5
  have hg4 : g 4 = g 3 := hinj (h4.trans h3.symm)
  have hg5 : g 5 = g 3 := hinj (h5.trans h3.symm)
  have hc := hcard (g 3)
  have hc3 : (Finset.univ.filter (fun i => g i = g 3)).card = 3 := by
    have : ((Finset.univ.filter (fun i => g i = g 3)).card : ℝ) = 3 := by
      have : (E2.k : ℝ) = 4 := by simp [E2]
      simp only [Fintype.card_fin] at hc
      rw [this] at hc
      push_cast at hc
      linarith
    exact_mod_cast this
  have hg0 : g 0 ≠ g 3 := by
    intro h0
    have hsub : ({0, 3, 4, 5} : Finset (Fin 12)) ⊆ Finset.univ.filter (fun i => g i = g 3) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl | rfl | rfl
      · exact h0
      · rfl
      · exact hg4
      · exact hg5
    have := Finset.card_le_card hsub
    rw [hc3] at this
    exact absurd this (by decide)
  have hf0 : f (g 0) = 1 := by
    have h := happ' 0
    have hne : f (g 0) ≠ 0 := fun h' => hg0 (hinj (h'.trans h3.symm))
    simp only [A2] at h
    have : f (g 0) = 0 ∨ f (g 0) = 1 := by simpa using h
    tauto
  have hW0 : (0 : Fin 5) ∈ W := h3 ▸ hfW (g 3)
  have hW1 : (1 : Fin 5) ∈ W := hf0 ▸ hfW (g 0)
  obtain ⟨d, hd, hdW⟩ : ∃ d : Fin 5, (d = 2 ∨ d = 3 ∨ d = 4) ∧ d ∉ W := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset (Fin 5)) ⊆ W := by
      intro x _
      fin_cases x
      · exact hW0
      · exact hW1
      · exact hcon 2 (by simp)
      · exact hcon 3 (by simp)
      · exact hcon 4 (by simp)
    have := Finset.card_le_card hsub
    simp at this
    omega
  have hsup1 : E2.supporters 1 = {0, 1, 2} := by decide
  have hq1 : E2.candQuota 1 = 1 := by
    rw [Election.candQuota, E2_quota, hsup1, show ({0, 1, 2} : Finset (Fin 12)).card = 3 from by decide]
    norm_num
  have hsupd : (E2.supporters d).card = 4 := by
    rcases hd with rfl | rfl | rfl <;> decide
  have hAle : ∀ i, (A2 i).card ≤ 2 := by decide
  apply hJ 1 d (E2.supporters d)
  refine ⟨⟨hW1, ?_⟩, hdW, le_refl _, ?_, ?_⟩
  · intro i hi
    rw [hsup1] at hi
    rw [hq1]
    have hsub : ({0, 1} : Finset (Fin 5)) ⊆ E2.A i ∩ W := by
      have hAi : E2.A i = {0, 1} := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> rfl
      rw [hAi]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [hW0]
      · simp [hW1]
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (by decide)] at this
    have h2 : 2 ≤ E2.sat W i := this
    norm_num
    exact_mod_cast (by omega : 1 < E2.sat W i)
  · exact Finset.card_pos.mp (by omega)
  · intro i _
    have hq : ⌈E2.quota (E2.supporters d)⌉ = 2 := by
      rw [E2_quota, hsupd]; norm_num [Int.ceil_eq_iff]
    rw [hq]
    have : E2.sat ((insert d W).erase 1) i ≤ 2 := by
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := E2.A i) (s₂ := (insert d W).erase 1))
      have h := hAle i
      simp only [Election.sat]
      change _ ≤ (A2 i).card at this
      omega
    exact_mod_cast this
def A3 : Fin 6 → Finset (Fin 5) := ![{0}, {1}, {2, 4}, {2, 4}, {3, 4}, {3, 4}]
def E3 : Election (Fin 6) (Fin 5) where
  A := A3
  k := 3
  one_le_k := by norm_num
  k_le_card := by simp
  supported := by decide
lemma E3_quota (N' : Finset (Fin 6)) : E3.quota N' = 3 * (N'.card : ℝ) / 6 := by
  simp [Election.quota, E3]
lemma E3_notJUQ (W : Finset (Fin 5)) (c d : Fin 5) (hc : c = 2 ∨ c = 3) (hd : d = 0 ∨ d = 1)
    (hcW : c ∈ W) (h4 : 4 ∈ W) (hdW : d ∉ W) : ¬ E3.JUQ W := by
  intro hJ
  have hsupc : ∀ i ∈ E3.supporters c, c ∈ A3 i ∧ 4 ∈ A3 i := by
    rcases hc with rfl | rfl <;> decide
  have hcardc : (E3.supporters c).card = 2 := by
    rcases hc with rfl | rfl <;> decide
  have hqc : E3.candQuota c = 1 := by
    rw [Election.candQuota, E3_quota, hcardc]; norm_num
  have hsupd : (E3.supporters d).card = 1 := by
    rcases hd with rfl | rfl <;> decide
  have hAd : ∀ i ∈ E3.supporters d, (A3 i).card = 1 := by
    rcases hd with rfl | rfl <;> decide
  apply hJ c d (E3.supporters d)
  refine ⟨⟨hcW, ?_⟩, hdW, le_refl _, ?_, ?_⟩
  · intro i hi
    rw [hqc]
    obtain ⟨h1, h2⟩ := hsupc i hi
    have : 2 ≤ E3.sat W i := by
      have hsub : ({c, 4} : Finset (Fin 5)) ⊆ E3.A i ∩ W := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨h1, hcW⟩
        · exact Finset.mem_inter.mpr ⟨h2, h4⟩
      have hne : c ≠ 4 := by rcases hc with rfl | rfl <;> decide
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at this
      exact this
    norm_num
    exact_mod_cast (by omega : 1 < E3.sat W i)
  · exact Finset.card_pos.mp (by omega)
  · intro i hi
    have hq : ⌈E3.quota (E3.supporters d)⌉ = 1 := by
      rw [E3_quota, hsupd]; norm_num [Int.ceil_eq_iff]
    rw [hq]
    have : E3.sat ((insert d W).erase c) i ≤ 1 := by
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := E3.A i) (s₂ := (insert d W).erase c))
      have h := hAd i hi
      simp only [Election.sat]
      change _ ≤ (A3 i).card at this
      omega
    exact_mod_cast this
lemma E3_b_ge (W : Finset (Fin 5)) (b : ℝ) (p : Fin 6 → Fin 5 → ℝ)
    (hp : ∀ i c, 0 ≤ p i c ∧ p i c ≤ 1) (hb : ∀ i, ∑ c, p i c ≤ b)
    (hz : ∀ i c, c ∉ E3.A i → p i c = 0) (hs : ∀ c, ∑ i, p i c = if c ∈ W then 1 else 0)
    (h : (0 : Fin 5) ∈ W ∨ (1 : Fin 5) ∈ W) : 1 ≤ b := by
  rcases h with h | h
  · have hs0 := hs 0
    rw [if_pos h, Fin.sum_univ_six] at hs0
    rw [hz 1 0 (by decide), hz 2 0 (by decide), hz 3 0 (by decide), hz 4 0 (by decide),
      hz 5 0 (by decide)] at hs0
    have := hb 0
    rw [Fin.sum_univ_five] at this
    have := hp 0 1; have := hp 0 2; have := hp 0 3; have := hp 0 4
    linarith
  · have hs0 := hs 1
    rw [if_pos h, Fin.sum_univ_six] at hs0
    rw [hz 0 1 (by decide), hz 2 1 (by decide), hz 3 1 (by decide), hz 4 1 (by decide),
      hz 5 1 (by decide)] at hs0
    have := hb 1
    rw [Fin.sum_univ_five] at this
    have := hp 1 0; have := hp 1 2; have := hp 1 3; have := hp 1 4
    linarith
lemma part3 : ∀ W : Finset (Fin 5), W.card = E3.k → ¬ (E3.Priceable W ∧ E3.JUQ W) := by
  intro W hW ⟨hP, hJ⟩
  have hW3 : W.card = 3 := hW
  have hcases : W = {0, 1, 2} ∨ W = {0, 1, 3} ∨ W = {0, 1, 4} ∨ W = {0, 2, 3} ∨
      W = {1, 2, 3} ∨ ((2 ∈ W ∨ 3 ∈ W) ∧ 4 ∈ W ∧ (0 ∉ W ∨ 1 ∉ W)) := by
    clear hP hJ hW; revert W; decide
  obtain ⟨b, p, hb0, hp, hb, hz, hs, h4⟩ := hP
  have hz' : ∀ i c, c ∉ A3 i → p i c = 0 := hz
  have hsupp : ∀ c, E3.supporters c = Finset.univ.filter (fun i => c ∈ A3 i) := fun _ => rfl
  rcases hcases with rfl | rfl | rfl | rfl | rfl | ⟨hc, h4W, hd⟩
  · 
    have hb1 := E3_b_ge _ b p hp hb hz hs (by decide)
    have := h4 3 (by decide)
    rw [hsupp, show (Finset.univ.filter (fun i => (3 : Fin 5) ∈ A3 i)) = {4, 5} from by decide,
      Finset.sum_pair (by decide)] at this
    simp only [Finset.sum_insert (show (0 : Fin 5) ∉ ({1, 2} : Finset (Fin 5)) from by decide),
      Finset.sum_pair (show (1 : Fin 5) ≠ 2 from by decide)] at this
    rw [hz' 4 0 (by decide), hz' 4 1 (by decide), hz' 4 2 (by decide), hz' 5 0 (by decide),
      hz' 5 1 (by decide), hz' 5 2 (by decide)] at this
    linarith
  · have hb1 := E3_b_ge _ b p hp hb hz hs (by decide)
    have := h4 2 (by decide)
    rw [hsupp, show (Finset.univ.filter (fun i => (2 : Fin 5) ∈ A3 i)) = {2, 3} from by decide,
      Finset.sum_pair (by decide)] at this
    simp only [Finset.sum_insert (show (0 : Fin 5) ∉ ({1, 3} : Finset (Fin 5)) from by decide),
      Finset.sum_pair (show (1 : Fin 5) ≠ 3 from by decide)] at this
    rw [hz' 2 0 (by decide), hz' 2 1 (by decide), hz' 2 3 (by decide), hz' 3 0 (by decide),
      hz' 3 1 (by decide), hz' 3 3 (by decide)] at this
    linarith
  · 
    have hb1 := E3_b_ge _ b p hp hb hz hs (by decide)
    have h2 := h4 2 (by decide)
    have h3 := h4 3 (by decide)
    have hs4 := hs 4
    rw [if_pos (by decide), Fin.sum_univ_six, hz' 0 4 (by decide), hz' 1 4 (by decide)] at hs4
    rw [hsupp, show (Finset.univ.filter (fun i => (2 : Fin 5) ∈ A3 i)) = {2, 3} from by decide,
      Finset.sum_pair (by decide)] at h2
    rw [hsupp, show (Finset.univ.filter (fun i => (3 : Fin 5) ∈ A3 i)) = {4, 5} from by decide,
      Finset.sum_pair (by decide)] at h3
    simp only [Finset.sum_insert (show (0 : Fin 5) ∉ ({1, 4} : Finset (Fin 5)) from by decide),
      Finset.sum_pair (show (1 : Fin 5) ≠ 4 from by decide)] at h2 h3
    rw [hz' 2 0 (by decide), hz' 2 1 (by decide), hz' 3 0 (by decide), hz' 3 1 (by decide)] at h2
    rw [hz' 4 0 (by decide), hz' 4 1 (by decide), hz' 5 0 (by decide), hz' 5 1 (by decide)] at h3
    linarith
  · 
    have hb1 := E3_b_ge _ b p hp hb hz hs (by decide)
    have h5 := h4 4 (by decide)
    have hs2 := hs 2
    have hs3 := hs 3
    rw [if_pos (by decide), Fin.sum_univ_six, hz' 0 2 (by decide), hz' 1 2 (by decide),
      hz' 4 2 (by decide), hz' 5 2 (by decide)] at hs2
    rw [if_pos (by decide), Fin.sum_univ_six, hz' 0 3 (by decide), hz' 1 3 (by decide),
      hz' 2 3 (by decide), hz' 3 3 (by decide)] at hs3
    rw [hsupp, show (Finset.univ.filter (fun i => (4 : Fin 5) ∈ A3 i)) = {2, 3, 4, 5} from by decide] at h5
    simp only [Finset.sum_insert (show (2 : Fin 6) ∉ ({3, 4, 5} : Finset (Fin 6)) from by decide),
      Finset.sum_insert (show (3 : Fin 6) ∉ ({4, 5} : Finset (Fin 6)) from by decide),
      Finset.sum_pair (show (4 : Fin 6) ≠ 5 from by decide),
      Finset.sum_insert (show (0 : Fin 5) ∉ ({2, 3} : Finset (Fin 5)) from by decide),
      Finset.sum_pair (show (2 : Fin 5) ≠ 3 from by decide)] at h5
    rw [hz' 2 0 (by decide), hz' 3 0 (by decide), hz' 4 0 (by decide), hz' 5 0 (by decide),
      hz' 2 3 (by decide), hz' 3 3 (by decide), hz' 4 2 (by decide), hz' 5 2 (by decide)] at h5
    linarith
  · have hb1 := E3_b_ge _ b p hp hb hz hs (by decide)
    have h5 := h4 4 (by decide)
    have hs2 := hs 2
    have hs3 := hs 3
    rw [if_pos (by decide), Fin.sum_univ_six, hz' 0 2 (by decide), hz' 1 2 (by decide),
      hz' 4 2 (by decide), hz' 5 2 (by decide)] at hs2
    rw [if_pos (by decide), Fin.sum_univ_six, hz' 0 3 (by decide), hz' 1 3 (by decide),
      hz' 2 3 (by decide), hz' 3 3 (by decide)] at hs3
    rw [hsupp, show (Finset.univ.filter (fun i => (4 : Fin 5) ∈ A3 i)) = {2, 3, 4, 5} from by decide] at h5
    simp only [Finset.sum_insert (show (2 : Fin 6) ∉ ({3, 4, 5} : Finset (Fin 6)) from by decide),
      Finset.sum_insert (show (3 : Fin 6) ∉ ({4, 5} : Finset (Fin 6)) from by decide),
      Finset.sum_pair (show (4 : Fin 6) ≠ 5 from by decide),
      Finset.sum_insert (show (1 : Fin 5) ∉ ({2, 3} : Finset (Fin 5)) from by decide),
      Finset.sum_pair (show (2 : Fin 5) ≠ 3 from by decide)] at h5
    rw [hz' 2 1 (by decide), hz' 3 1 (by decide), hz' 4 1 (by decide), hz' 5 1 (by decide),
      hz' 2 3 (by decide), hz' 3 3 (by decide), hz' 4 2 (by decide), hz' 5 2 (by decide)] at h5
    linarith
  · rcases hc with hc | hc <;> rcases hd with hd | hd
    · exact E3_notJUQ W 2 0 (by simp) (by simp) hc h4W hd hJ
    · exact E3_notJUQ W 2 1 (by simp) (by simp) hc h4W hd hJ
    · exact E3_notJUQ W 3 0 (by simp) (by simp) hc h4W hd hJ
    · exact E3_notJUQ W 3 1 (by simp) (by simp) hc h4W hd hJ
end BLQ_P25
theorem solution :
    (∃ (n m : ℕ) (E : Election (Fin n) (Fin m)),
      ∀ W : Finset (Fin m), W.card ≤ E.k → ¬ (E.FJR W ∧ E.JUQ W)) ∧
    (∃ (n m : ℕ) (E : Election (Fin n) (Fin m)),
      (∃ W : Finset (Fin m), W.card ≤ E.k ∧ E.PerfectRep W) ∧
        ∀ W : Finset (Fin m), W.card ≤ E.k → ¬ (E.PerfectRep W ∧ E.JUQ W)) ∧
    (∃ (n m : ℕ) (E : Election (Fin n) (Fin m)),
      ∀ W : Finset (Fin m), W.card = E.k → ¬ (E.Priceable W ∧ E.JUQ W)) :=
  ⟨⟨20, 14, BLQ_P25.E1, BLQ_P25.part1⟩, ⟨12, 5, BLQ_P25.E2, BLQ_P25.part2a, BLQ_P25.part2b⟩,
    ⟨6, 5, BLQ_P25.E3, BLQ_P25.part3⟩⟩
