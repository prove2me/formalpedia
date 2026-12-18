-- Prove2me | solution 1 for BeyondLowerQuota.observation_2_adams_av_extends_adams
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:57:40.432682+00:00
-- url     : https://prove2.me/submissions/851188c6-106d-49a0-aae3-21f0b869a58a

import Mathlib
import Definitions.hex_49.hex_38.Def_BeyondLowerQuota_Apportionment
import Definitions.hex_08.hex_c2.Def_BeyondLowerQuota_Thiele
import Theorems.hex_ed.hex_55.Thm_BeyondLowerQuota_observation_24_adams_av_simple_thiele

open BeyondLowerQuota

namespace BLQ_OBS2

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

lemma ws_succ (w : ℕ → ℝ) (a : ℕ) : weightScore w (a + 1) = weightScore w a + w (a + 1) := by
  unfold weightScore
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma sat_insert (E : Election V C) (X : Finset C) (c : C) (hc : c ∉ X) (j : V) :
    E.sat (insert c X) j = if c ∈ E.A j then E.sat X j + 1 else E.sat X j := by
  unfold Election.sat
  split_ifs with h
  · rw [Finset.inter_insert_of_mem h, Finset.card_insert_of_notMem (by simp [hc])]
  · rw [Finset.inter_insert_of_notMem h]

lemma gain (E : Election V C) (w : ℕ → ℝ) (X : Finset C) (c : C) (hc : c ∉ X) :
    E.thieleScore w (insert c X) =
      E.thieleScore w X + ∑ j ∈ E.supporters c, w (E.sat X j + 1) := by
  unfold Election.thieleScore Election.supporters
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [sat_insert E X c hc j]
  split_ifs <;> simp [ws_succ]

lemma score_swap_eq (E : Election V C) (w : ℕ → ℝ) (X : Finset C) (c d : C) (hc : c ∉ X)
    (hd : d ∉ X) (h : ∀ j, c ∈ E.A j ↔ d ∈ E.A j) :
    E.thieleScore w (insert c X) = E.thieleScore w (insert d X) := by
  rw [gain E w X c hc, gain E w X d hd]
  have : E.supporters c = E.supporters d := by
    ext j; simp [Election.supporters, h j]
  rw [this]

lemma key (E : Election V C) (w : ℕ → ℝ) (hw : ∀ a b : ℕ, 1 ≤ a → a ≤ b → w b ≤ w a)
    (G Y : Finset C) (hGY : G ⊆ Y) (c d : C) (hc : c ∉ Y) (hd : d ∉ Y)
    (hcY : ∀ j, c ∈ E.A j → E.sat Y j = E.sat G j) :
    E.thieleScore w (insert c G) - E.thieleScore w (insert d G) ≤
      E.thieleScore w (insert c Y) - E.thieleScore w (insert d Y) := by
  have hcG : c ∉ G := fun h => hc (hGY h)
  have hdG : d ∉ G := fun h => hd (hGY h)
  rw [gain E w G c hcG, gain E w G d hdG, gain E w Y c hc, gain E w Y d hd]
  have h1 : ∑ j ∈ E.supporters c, w (E.sat Y j + 1) =
      ∑ j ∈ E.supporters c, w (E.sat G j + 1) := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [hcY j (by simpa [Election.supporters] using hj)]
  have h2 : ∑ j ∈ E.supporters d, w (E.sat Y j + 1) ≤
      ∑ j ∈ E.supporters d, w (E.sat G j + 1) := by
    refine Finset.sum_le_sum (fun j _ => hw _ _ (by omega) ?_)
    have : E.sat G j ≤ E.sat Y j := by
      unfold Election.sat
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_inter] at hx ⊢
      exact ⟨hx.1, hGY hx.2⟩
    omega
  linarith

lemma share (E : Election V C) (hE : E.IsApportionment) (c d : C) (j : V) (hc : c ∈ E.A j)
    (hd : d ∈ E.A j) : ∀ i, c ∈ E.A i ↔ d ∈ E.A i := by
  intro i
  rcases hE.1 i j with h | h
  · rw [h]; exact ⟨fun _ => hd, fun _ => hc⟩
  · constructor
    · intro hci; exact absurd hc (Finset.disjoint_left.mp h hci)
    · intro hdi; exact absurd hd (Finset.disjoint_left.mp h hdi)

def Opt (E : Election V C) (w : ℕ → ℝ) : Set (Finset C) :=
  {W | W.card = E.k ∧ ∀ W' : Finset C, W'.card = E.k → E.thieleScore w W' ≤ E.thieleScore w W}

def GStep (E : Election V C) (w : ℕ → ℝ) (W W' : Finset C) : Prop :=
  ∃ c, c ∉ W ∧ W' = insert c W ∧
    ∀ c', c' ∉ W → E.thieleScore w (insert c' W) ≤ E.thieleScore w (insert c W)

lemma card_run (k : ℕ) (Ws : ℕ → Finset C) (h0 : Ws 0 = ∅)
    (hs : ∀ t < k, ∃ c, c ∉ Ws t ∧ Ws (t + 1) = insert c (Ws t)) :
    ∀ t ≤ k, (Ws t).card = t := by
  intro t
  induction t with
  | zero => intro _; simp [h0]
  | succ t ih =>
    intro ht
    obtain ⟨c, hc, he⟩ := hs t (by omega)
    rw [he, Finset.card_insert_of_notMem hc, ih (by omega)]

lemma opt_nonempty (E : Election V C) (w : ℕ → ℝ) : ∃ O, O ∈ Opt E w := by
  have hne : (Finset.univ.powersetCard E.k : Finset (Finset C)).Nonempty := by
    apply Finset.powersetCard_nonempty.mpr
    simpa using E.k_le_card
  obtain ⟨O, hO, hmax⟩ := Finset.exists_max_image _ (E.thieleScore w) hne
  refine ⟨O, (Finset.mem_powersetCard.mp hO).2, fun W' hW' => hmax W' ?_⟩
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hW'⟩

lemma claimA (E : Election V C) (hE : E.IsApportionment) (w : ℕ → ℝ)
    (hw : ∀ a b : ℕ, 1 ≤ a → a ≤ b → w b ≤ w a) (Ws : ℕ → Finset C) (h0 : Ws 0 = ∅)
    (hs : ∀ t < E.k, GStep E w (Ws t) (Ws (t + 1))) : Ws E.k ∈ Opt E w := by
  have hcard := card_run E.k Ws h0
    (fun t ht => by obtain ⟨c, hc, he, -⟩ := hs t ht; exact ⟨c, hc, he⟩)
  obtain ⟨O0, hO0⟩ := opt_nonempty E w
  have inv : ∀ t ≤ E.k, ∃ O ∈ Opt E w, Ws t ⊆ O := by
    intro t
    induction t with
    | zero => intro _; exact ⟨O0, hO0, by simp [h0]⟩
    | succ t ih =>
      intro ht
      obtain ⟨O, hO, hsub⟩ := ih (by omega)
      obtain ⟨c, hc, he, hmax⟩ := hs t (by omega)
      rw [he]
      by_cases hcO : c ∈ O
      · exact ⟨O, hO, Finset.insert_subset hcO hsub⟩
      · have hct := hcard t (by omega)
        obtain ⟨d0, hd0O, hd0W⟩ : ∃ d, d ∈ O ∧ d ∉ Ws t := by
          by_contra hcon
          push Not at hcon
          have := Finset.card_le_card hcon
          rw [hO.1, hct] at this
          omega
        obtain ⟨d, hdO, hdW, hge⟩ : ∃ d, d ∈ O ∧ d ∉ Ws t ∧
            E.thieleScore w O ≤ E.thieleScore w (insert c (O.erase d)) := by
          by_cases hcase : ∃ d, d ∈ O ∧ d ∉ Ws t ∧ ∃ j, c ∈ E.A j ∧ d ∈ E.A j
          · obtain ⟨d, hdO, hdW, j, hcj, hdj⟩ := hcase
            refine ⟨d, hdO, hdW, le_of_eq ?_⟩
            have := score_swap_eq E w (O.erase d) c d (by simp [hcO]) (by simp)
              (share E hE c d j hcj hdj)
            rw [this, Finset.insert_erase hdO]
          · push Not at hcase
            refine ⟨d0, hd0O, hd0W, ?_⟩
            have hk := key E w hw (Ws t) (O.erase d0)
              (fun x hx => Finset.mem_erase.mpr ⟨fun h => hd0W (h ▸ hx), hsub hx⟩) c d0
              (by simp [hcO]) (by simp) (by
                intro j hcj
                unfold Election.sat
                congr 1
                ext x
                simp only [Finset.mem_inter, Finset.mem_erase]
                constructor
                · rintro ⟨hxj, hxd, hxO⟩
                  refine ⟨hxj, ?_⟩
                  by_contra hxW
                  exact hcase x hxO hxW j hcj hxj
                · rintro ⟨hxj, hxW⟩
                  exact ⟨hxj, fun h => hd0W (h ▸ hxW), hsub hxW⟩)
            have hm := hmax d0 hd0W
            rw [Finset.insert_erase hd0O] at hk
            linarith
        refine ⟨insert c (O.erase d), ⟨?_, ?_⟩, ?_⟩
        · have hpos : 0 < O.card := Finset.card_pos.mpr ⟨d, hdO⟩
          rw [Finset.card_insert_of_notMem (by simp [hcO]), Finset.card_erase_of_mem hdO, hO.1]
          rw [hO.1] at hpos
          omega
        · intro W' hW'; exact (hO.2 W' hW').trans hge
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨fun h => hdW (h ▸ hx), hsub hx⟩)
  obtain ⟨O, hO, hsub⟩ := inv E.k le_rfl
  have : Ws E.k = O := Finset.eq_of_subset_of_card_le hsub (by rw [hO.1, hcard E.k le_rfl])
  rw [this]; exact hO

lemma claimB (E : Election V C) (hE : E.IsApportionment) (w : ℕ → ℝ)
    (hw : ∀ a b : ℕ, 1 ≤ a → a ≤ b → w b ≤ w a) (O : Finset C) (hO : O ∈ Opt E w) :
    ∃ Ws : ℕ → Finset C, Ws 0 = ∅ ∧ (∀ t < E.k, GStep E w (Ws t) (Ws (t + 1))) ∧
      O = Ws E.k := by
  classical
  let nxt : Finset C → Finset C := fun W =>
    if h : (O \ W).Nonempty then
      insert (Classical.choose (Finset.exists_max_image (O \ W)
        (fun c => E.thieleScore w (insert c W)) h)) W
    else W
  have step : ∀ W : Finset C, (O \ W).Nonempty → ∃ c, c ∈ O \ W ∧ nxt W = insert c W ∧
      ∀ x ∈ O \ W, E.thieleScore w (insert x W) ≤ E.thieleScore w (insert c W) := by
    intro W h
    have hs := Classical.choose_spec (Finset.exists_max_image (O \ W)
      (fun c => E.thieleScore w (insert c W)) h)
    exact ⟨_, hs.1, dif_pos h, hs.2⟩
  let Ws : ℕ → Finset C := fun t => nxt^[t] ∅
  have hWs : ∀ t, Ws (t + 1) = nxt (Ws t) := fun t => Function.iterate_succ_apply' nxt t ∅
  have hne : ∀ W : Finset C, W ⊆ O → W.card < E.k → (O \ W).Nonempty := by
    intro W hW hc
    apply Finset.sdiff_nonempty.mpr
    intro hOW
    have := Finset.card_le_card hOW
    rw [hO.1] at this
    omega
  have inv : ∀ t ≤ E.k, Ws t ⊆ O ∧ (Ws t).card = t := by
    intro t
    induction t with
    | zero => intro _; simp [Ws]
    | succ t ih =>
      intro ht
      obtain ⟨hsub, hc⟩ := ih (by omega)
      obtain ⟨c, hcm, he, -⟩ := step (Ws t) (hne _ hsub (by omega))
      obtain ⟨hcO, hcW⟩ := Finset.mem_sdiff.mp hcm
      rw [hWs, he]
      exact ⟨Finset.insert_subset hcO hsub, by rw [Finset.card_insert_of_notMem hcW, hc]⟩
  refine ⟨Ws, by simp [Ws], fun t ht => ?_, ?_⟩
  · obtain ⟨hsub, hc⟩ := inv t ht.le
    obtain ⟨c, hcm, he, hmax⟩ := step (Ws t) (hne _ hsub (by omega))
    obtain ⟨hcO, hcW⟩ := Finset.mem_sdiff.mp hcm
    refine ⟨c, hcW, by rw [hWs, he], fun c' hc' => ?_⟩
    by_cases hc'O : c' ∈ O
    · exact hmax c' (Finset.mem_sdiff.mpr ⟨hc'O, hc'⟩)
    by_cases hcase : ∃ d, d ∈ O ∧ d ∉ Ws t ∧ ∃ j, c' ∈ E.A j ∧ d ∈ E.A j
    · obtain ⟨d, hdO, hdW, j, hc'j, hdj⟩ := hcase
      rw [score_swap_eq E w (Ws t) c' d hc' hdW (share E hE c' d j hc'j hdj)]
      exact hmax d (Finset.mem_sdiff.mpr ⟨hdO, hdW⟩)
    · push Not at hcase
      have hk := key E w hw (Ws t) (O.erase c)
        (fun x hx => Finset.mem_erase.mpr ⟨fun h => hcW (h ▸ hx), hsub hx⟩) c' c
        (by simp [hc'O]) (by simp) (by
          intro j hc'j
          unfold Election.sat
          congr 1
          ext x
          simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨hxj, hxc, hxO⟩
            refine ⟨hxj, ?_⟩
            by_contra hxW
            exact hcase x hxO hxW j hc'j hxj
          · rintro ⟨hxj, hxW⟩
            exact ⟨hxj, fun h => hcW (h ▸ hxW), hsub hxW⟩)
      have hopt := hO.2 (insert c' (O.erase c)) (by
        have hpos : 0 < O.card := Finset.card_pos.mpr ⟨c, hcO⟩
        rw [Finset.card_insert_of_notMem (by simp [hc'O]), Finset.card_erase_of_mem hcO, hO.1]
        rw [hO.1] at hpos
        omega)
      rw [Finset.insert_erase hcO] at hk
      linarith
  · obtain ⟨hsub, hc⟩ := inv E.k le_rfl
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hO.1, hc])).symm

lemma supp_party (E : Election V C) (hE : E.IsApportionment) (c : C) (i : V) (hc : c ∈ E.A i) :
    E.supporters c = E.party i := by
  ext j
  simp only [Election.supporters, Election.party, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hcj
    rcases hE.1 j i with h | h
    · exact h
    · exact absurd hc (Finset.disjoint_left.mp h hcj)
  · intro h; rw [h]; exact hc

lemma gain_party (E : Election V C) (hE : E.IsApportionment) (w : ℕ → ℝ) (W : Finset C) (c : C)
    (i : V) (hc : c ∈ E.A i) (hcW : c ∉ W) :
    E.thieleScore w (insert c W) =
      E.thieleScore w W + ((E.party i).card : ℝ) * w (E.sat W i + 1) := by
  rw [gain E w W c hcW, supp_party E hE c i hc]
  have : ∀ j ∈ E.party i, w (E.sat W j + 1) = w (E.sat W i + 1) := by
    intro j hj
    simp only [Election.party, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Election.sat, hj]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]

lemma prio (n k p q a b : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hp : 1 ≤ p) (hpn : p ≤ n) (hq : 1 ≤ q)
    (hqn : q ≤ n) (ha : a < k) :
    divisorPriorityLE adamsDivisor p a q b ↔
      (q : ℝ) * obs24Weight n k (b + 1) ≤ (p : ℝ) * obs24Weight n k (a + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpn' : (p : ℝ) ≤ n := by exact_mod_cast hpn
  have hqn' : (q : ℝ) ≤ n := by exact_mod_cast hqn
  have hnk : (0 : ℝ) < n * k := by positivity
  have w0 : obs24Weight n k (0 + 1) = n * k := by simp [obs24Weight]
  have ws : ∀ x : ℕ, 0 < x → obs24Weight n k (x + 1) = 1 / (x : ℝ) := by
    intro x hx
    simp only [obs24Weight, show ¬ x + 1 ≤ 1 by omega, if_false]
    push_cast
    ring_nf
  unfold divisorPriorityLE adamsDivisor
  rcases Nat.eq_zero_or_pos a with rfl | ha0 <;> rcases Nat.eq_zero_or_pos b with rfl | hb0
  · rw [w0, if_pos (by simp)]
    constructor
    · intro h
      have : (q : ℝ) ≤ p := by exact_mod_cast h
      nlinarith
    · intro h
      have : (q : ℝ) ≤ p := le_of_mul_le_mul_right h hnk
      exact_mod_cast this
  · have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb0
    rw [w0, ws b hb0, if_neg (by intro h; linarith [h.2])]
    simp only [Nat.cast_zero, mul_zero]
    rw [mul_one_div]
    have : (q : ℝ) / b ≤ q := div_le_self (by linarith) hbr
    constructor
    · intro _; nlinarith
    · intro _; positivity
  · have har : (1 : ℝ) ≤ a := by exact_mod_cast ha0
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    rw [w0, ws a ha0, if_neg (by intro h; linarith [h.1])]
    simp only [Nat.cast_zero, mul_zero]
    rw [mul_one_div]
    have h1 : (p : ℝ) / a ≤ p := div_le_self (by linarith) har
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  · have har : (0 : ℝ) < a := by exact_mod_cast ha0
    have hbr : (0 : ℝ) < b := by exact_mod_cast hb0
    rw [ws a ha0, ws b hb0, if_neg (by intro h; linarith [h.1])]
    rw [mul_one_div, mul_one_div, div_le_div_iff₀ hbr har]

lemma divstep_iff (E : Election V C) (hE : E.IsApportionment) (W W' : Finset C)
    (hW : W.card < E.k) (hn : 1 ≤ Fintype.card V) :
    E.DivisorStep adamsDivisor W W' ↔ GStep E (obs24Weight (Fintype.card V) E.k) W W' := by
  set w := obs24Weight (Fintype.card V) E.k with hwdef
  have hpb : ∀ i : V, 1 ≤ (E.party i).card ∧ (E.party i).card ≤ Fintype.card V := by
    intro i
    refine ⟨Finset.card_pos.mpr ⟨i, by simp [Election.party]⟩, Finset.card_le_univ _⟩
  have hsat : ∀ i : V, E.sat W i < E.k := by
    intro i
    have : E.sat W i ≤ W.card := Finset.card_le_card Finset.inter_subset_right
    omega
  constructor
  · rintro ⟨i, hpri, c, hcA, hcW, rfl⟩
    refine ⟨c, hcW, rfl, fun c' hc' => ?_⟩
    obtain ⟨j, hj⟩ := E.supported c'
    rw [gain_party E hE w W c' j hj hc', gain_party E hE w W c i hcA hcW]
    have := (prio _ _ _ _ _ _ hn E.one_le_k (hpb i).1 (hpb i).2 (hpb j).1 (hpb j).2
      (hsat i)).mp (hpri j)
    linarith
  · rintro ⟨c, hcW, rfl, hmax⟩
    obtain ⟨i, hi⟩ := E.supported c
    refine ⟨i, fun j => ?_, c, hi, hcW, rfl⟩
    obtain ⟨c', hc'A, hc'W⟩ : ∃ c', c' ∈ E.A j ∧ c' ∉ W := by
      by_contra hcon
      push Not at hcon
      have h1 : E.A j ⊆ E.A j ∩ W := fun x hx => Finset.mem_inter.mpr ⟨hx, hcon x hx⟩
      have h2 := Finset.card_le_card h1
      have := hsat j
      unfold Election.sat at this
      rw [hE.2 j] at h2
      omega
    have hm := hmax c' hc'W
    rw [gain_party E hE w W c' j hc'A hc'W, gain_party E hE w W c i hi hcW] at hm
    exact (prio _ _ _ _ _ _ hn E.one_le_k (hpb i).1 (hpb i).2 (hpb j).1 (hpb j).2
      (hsat i)).mpr (by linarith)

lemma obs24_anti (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∀ a b : ℕ, 1 ≤ a → a ≤ b → obs24Weight n k b ≤ obs24Weight n k a := by
  intro a b ha hab
  have hnk : (1 : ℝ) ≤ n * k := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  unfold obs24Weight
  by_cases hb : b ≤ 1
  · have : a ≤ 1 := by omega
    simp [hb, this]
  · have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
    by_cases ha1 : a ≤ 1
    · simp only [hb, ha1, if_true, if_false]
      have : 1 / ((b : ℝ) - 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith
    · simp only [hb, ha1, if_false]
      have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
      have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
      apply one_div_le_one_div_of_le (by linarith) (by linarith)

end BLQ_OBS2

open BLQ_OBS2

theorem solution {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (E : Election V C) (hE : E.IsApportionment) :
    E.adamsAV = E.divisorMethod adamsDivisor := by
  rw [observation_24_adams_av_simple_thiele]
  have hn : 1 ≤ Fintype.card V := by
    obtain ⟨i, -⟩ := E.supported (Classical.choice (Fintype.card_pos_iff.mp
      (lt_of_lt_of_le E.one_le_k E.k_le_card)))
    exact Fintype.card_pos_iff.mpr ⟨i⟩
  have hw := obs24_anti (Fintype.card V) E.k hn E.one_le_k
  have h1 : ∀ j : ℕ, ((j : ℕ∞) < 1 ↔ j < 1) := fun j => by norm_cast
  have hrule : E.thieleRule (obs24Weight (Fintype.card V) E.k) =
      Opt E (obs24Weight (Fintype.card V) E.k) := by
    ext W
    simp only [Election.thieleRule, Election.compositeThiele, Set.mem_ofPred_eq, h1]
    constructor
    · intro h
      simpa [Election.thieleStage, argmaxOn, Election.sizeKCommittees, Opt] using h 0 (by norm_num)
    · intro h j hj
      interval_cases j
      simpa [Election.thieleStage, argmaxOn, Election.sizeKCommittees, Opt] using h
  rw [hrule]
  ext W
  constructor
  · intro hW
    obtain ⟨Ws, h0, hs, rfl⟩ := claimB E hE _ hw W hW
    have hc := card_run E.k Ws h0
      (fun t ht => by obtain ⟨c, hc, he, -⟩ := hs t ht; exact ⟨c, hc, he⟩)
    exact ⟨Ws, h0, fun t ht =>
      (divstep_iff E hE _ _ (by rw [hc t ht.le]; exact ht) hn).mpr (hs t ht), rfl⟩
  · rintro ⟨Ws, h0, hs, rfl⟩
    have hc := card_run E.k Ws h0
      (fun t ht => by obtain ⟨i, -, c, -, hc, he⟩ := hs t ht; exact ⟨c, hc, he⟩)
    exact claimA E hE _ hw Ws h0
      (fun t ht => (divstep_iff E hE _ _ (by rw [hc t ht.le]; exact ht) hn).mp (hs t ht))
