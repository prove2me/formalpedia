-- Prove2me | solution 1 for RecoveryStorage3SUM.FN.fn_query_prob
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:45:37.958874+00:00
-- url     : https://prove2.me/submissions/a3c5a707-58a6-4de3-bfbd-96b89e96b493

import Mathlib
import Definitions.hex_53.hex_30.Def_RecoveryStorage3SUM_FN
import Definitions.hex_20.hex_f8.Def_RecoveryStorage3SUM_Adaptive_Laws
import Theorems.hex_54.hex_57.Thm_RecoveryStorage3SUM_Rainbow_rainbow_coverage

set_option autoImplicit false

namespace RS3_W3
open RecoveryStorage3SUM.Rainbow RecoveryStorage3SUM.FN RecoveryStorage3SUM.Adaptive

lemma walk_chain (P : ℕ) (g : ℕ → ℕ) {t : ℕ} (hs : Fin t → ℕ × ℕ) (x a : ℕ) :
    ∀ k, walk P g hs a k (chainPt P g hs x a) = chainPt P g hs x (a + k) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 from rfl]
    simp only [walk, chainPt, ih]

lemma walk_zero (P : ℕ) (g : ℕ → ℕ) {t : ℕ} (hs : Fin t → ℕ × ℕ) (x k : ℕ) :
    walk P g hs 0 k x = chainPt P g hs x k := by
  have := walk_chain P g hs x 0 k
  rw [Nat.zero_add] at this
  exact this

lemma colQuery_valid (N : ℕ) (f : ℕ → ℕ) (P : ℕ) {m t : ℕ} (s : Fin m → ℕ) (hs : Fin t → ℕ × ℕ)
    (y : ℕ) (j : Fin t) (x : ℕ) (h : colQuery N f P s hs y j = some x) : x < N ∧ f x = y := by
  unfold colQuery at h
  simp only at h
  split_ifs at h with h1 h2
  · cases h; exact h2

lemma colQuery_of_foundAt (N : ℕ) (f : ℕ → ℕ) (P : ℕ) {m t : ℕ} (s : Fin m → ℕ)
    (hs : Fin t → ℕ × ℕ) (y : ℕ) (hy : y < N) (j : Fin t)
    (hF : FoundAt P (gExt N f) s hs y j) : ∃ x, colQuery N f P s hs y j = some x := by
  obtain ⟨i0, hi0, hall⟩ := hF
  have hstart : ((hs j).1 * y + (hs j).2) % P = chainPt P (gExt N f) hs (s i0) (j + 1) := by
    show _ = (if h : (j : ℕ) < t then hstep P (gExt N f) (hs ⟨j, h⟩)
      (chainPt P (gExt N f) hs (s i0) j) else _)
    rw [dif_pos j.2]
    simp [hstep, hi0]
  have hend : walk P (gExt N f) hs (j + 1) (t - (j + 1)) (((hs j).1 * y + (hs j).2) % P) =
      chainEnd P (gExt N f) hs (s i0) := by
    rw [hstart, walk_chain]
    unfold chainEnd
    congr 1
    have := j.2
    omega
  unfold colQuery
  simp only
  rw [hend]
  have hne : ((Finset.univ.filter fun i : Fin m =>
      chainEnd P (gExt N f) hs (s i) = chainEnd P (gExt N f) hs (s i0)).image s).Nonempty :=
    ⟨s i0, Finset.mem_image.2 ⟨i0, by simp, rfl⟩⟩
  rw [dif_pos hne]
  have hmem := Finset.min'_mem _ hne
  obtain ⟨i', hi', hi'eq⟩ := Finset.mem_image.1 hmem
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
  rw [← hi'eq, walk_zero]
  have hg := hall i' hi'
  have key : ∀ X, gExt N f X = y → X < N ∧ f X = y := by
    intro X hX
    unfold gExt at hX
    split_ifs at hX with h
    · exact ⟨h, hX⟩
    · omega
  obtain ⟨hlt, hfx⟩ := key _ hg
  rw [if_pos ⟨hlt, hfx⟩]
  exact ⟨_, rfl⟩

lemma rainbowQuery_valid (N : ℕ) (f : ℕ → ℕ) (pr : Params) (dr : ℕ → ℕ) (y x : ℕ)
    (h : rainbowQuery N f pr dr y = some x) : x < N ∧ f x = y := by
  unfold rainbowQuery at h
  have hm := List.mem_of_mem_head? h
  simp only [List.mem_flatMap, List.mem_filterMap] at hm
  obtain ⟨i, _, j, _, hj⟩ := hm
  exact colQuery_valid N f pr.P _ _ y j x hj

lemma rainbowQuery_some (N : ℕ) (f : ℕ → ℕ) (pr : Params) (dr : ℕ → ℕ) (y : ℕ) (hy : y < N)
    (i : ℕ) (hi : i < pr.ell) (hF : Found pr.P (gExt N f) (starts pr dr i) (hashes pr dr i) y) :
    ∃ x, rainbowQuery N f pr dr y = some x := by
  obtain ⟨j, hj⟩ := hF
  obtain ⟨x, hx⟩ := colQuery_of_foundAt N f pr.P _ _ y hy j hj
  unfold rainbowQuery
  have hmem : x ∈ (List.range pr.ell).flatMap fun i =>
      (List.finRange pr.t).filterMap fun j =>
        colQuery N f pr.P (starts pr dr i) (hashes pr dr i) y j := by
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range, List.mem_finRange, true_and]
    exact ⟨i, hi, j, hx⟩
  cases hl : ((List.range pr.ell).flatMap fun i =>
      (List.finRange pr.t).filterMap fun j =>
        colQuery N f pr.P (starts pr dr i) (hashes pr dr i) y j) with
  | nil => rw [hl] at hmem; simp at hmem
  | cons a l => exact ⟨a, rfl⟩

lemma rainbow_bad (N : ℕ) (f : ℕ → ℕ) (pr : Params) (dr : ℕ → ℕ) (y : ℕ) (hy : y < N)
    (h : ¬ InvertsAt N f y (rainbowQuery N f pr dr y)) :
    (∃ x < N, f x = y) ∧
      ∀ i < pr.ell, ¬ Found pr.P (gExt N f) (starts pr dr i) (hashes pr dr i) y := by
  cases hq : rainbowQuery N f pr dr y with
  | some x =>
    rw [hq] at h
    exact absurd (rainbowQuery_valid N f pr dr y x hq) h
  | none =>
    rw [hq] at h
    unfold InvertsAt at h
    push Not at h
    refine ⟨h, fun i hi hF => ?_⟩
    obtain ⟨x, hx⟩ := rainbowQuery_some N f pr dr y hy i hi hF
    rw [hq] at hx
    cases hx

lemma table_inverts (N : ℕ) (f : ℕ → ℕ) (y : ℕ) : InvertsAt N f y (tableQuery N f y) := by
  unfold tableQuery
  cases hq : ((List.range N).filter fun x => f x = y).head? with
  | some x =>
    have hm := List.mem_of_mem_head? hq
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hm
    exact hm
  | none =>
    rw [List.head?_eq_none_iff] at hq
    intro x hx hfx
    have : x ∈ (List.range N).filter fun x => f x = y := by simp [hx, hfx]
    rw [hq] at this
    simp at this

abbrev Tb (pr : Params) := (Fin pr.m → ℕ) × (Fin pr.t → ℕ × ℕ)

def getS {m : ℕ} (x : Fin m → ℕ) (u : ℕ) : ℕ := if h : u < m then x ⟨u, h⟩ else 0

def getH {t : ℕ} (x : Fin t → ℕ × ℕ) (r : ℕ) : ℕ :=
  if h : r / 2 < t then (if r % 2 = 0 then (x ⟨r / 2, h⟩).1 else (x ⟨r / 2, h⟩).2) else 0

def Phi (pr : Params) (K : ℕ) (τ : Fin pr.ell → Tb pr) (k : Fin K) : ℕ :=
  if h : k.1 / blockLen pr < pr.ell then
    (if k.1 % blockLen pr < pr.m then getS (τ ⟨k.1 / blockLen pr, h⟩).1 (k.1 % blockLen pr)
     else getH (τ ⟨k.1 / blockLen pr, h⟩).2 (k.1 % blockLen pr - pr.m))
  else 0

def ext (K : ℕ) (v : Fin K → ℕ) (i : ℕ) : ℕ := if h : i < K then v ⟨i, h⟩ else 0

def Psi (pr : Params) (K : ℕ) (v : Fin K → ℕ) (i : Fin pr.ell) : Tb pr :=
  (starts pr (ext K v) i, hashes pr (ext K v) i)

lemma fin_app {α : Type*} {n : ℕ} (x : Fin n → α) (a : ℕ) (ha : a < n) (j : Fin n)
    (h : a = j) : x ⟨a, ha⟩ = x j := by
  subst h; rfl

lemma divmod (B i u : ℕ) (hu : u < B) : (i * B + u) / B = i ∧ (i * B + u) % B = u := by
  have hB : 0 < B := by omega
  constructor
  · rw [add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hu, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]

lemma Phi_at (pr : Params) (K : ℕ) (τ : Fin pr.ell → Tb pr) (i : Fin pr.ell) (u : ℕ)
    (hu : u < blockLen pr) (hk : i * blockLen pr + u < K) :
    Phi pr K τ ⟨i * blockLen pr + u, hk⟩ =
      if u < pr.m then getS (τ i).1 u else getH (τ i).2 (u - pr.m) := by
  obtain ⟨h1, h2⟩ := divmod (blockLen pr) i u hu
  have hlt : (i * blockLen pr + u) / blockLen pr < pr.ell := by rw [h1]; exact i.2
  unfold Phi
  dsimp only
  rw [dif_pos hlt, fin_app τ _ hlt i h1, h2]

lemma Phi_at' (pr : Params) (K : ℕ) (τ : Fin pr.ell → Tb pr) (i : Fin pr.ell) (u n : ℕ)
    (hu : u < blockLen pr) (hn : n = i * blockLen pr + u) (hk : n < K) :
    Phi pr K τ ⟨n, hk⟩ = if u < pr.m then getS (τ i).1 u else getH (τ i).2 (u - pr.m) := by
  subst hn; exact Phi_at pr K τ i u hu hk

lemma getH_even {t : ℕ} (x : Fin t → ℕ × ℕ) (j : Fin t) : getH x (2 * j) = (x j).1 := by
  unfold getH
  have h : 2 * (j : ℕ) / 2 = j := by omega
  have hl : 2 * (j : ℕ) / 2 < t := by rw [h]; exact j.2
  rw [dif_pos hl, if_pos (by omega), fin_app x _ hl j h]

lemma getH_odd {t : ℕ} (x : Fin t → ℕ × ℕ) (j : Fin t) : getH x (2 * j + 1) = (x j).2 := by
  unfold getH
  have h : (2 * (j : ℕ) + 1) / 2 = j := by omega
  have hl : (2 * (j : ℕ) + 1) / 2 < t := by rw [h]; exact j.2
  rw [dif_pos hl, if_neg (by omega), fin_app x _ hl j h]

lemma right_inv (pr : Params) (K : ℕ) (hK : K = pr.ell * blockLen pr) (τ : Fin pr.ell → Tb pr) :
    Psi pr K (Phi pr K τ) = τ := by
  have hB : blockLen pr = pr.m + 2 * pr.t := rfl
  funext i
  have hi := i.2
  have hidx : ∀ u, u < blockLen pr → (i : ℕ) * blockLen pr + u < K := by
    intro u hu
    have : ((i : ℕ) + 1) * blockLen pr ≤ pr.ell * blockLen pr := Nat.mul_le_mul_right _ hi
    rw [hK]; nlinarith
  refine Prod.ext ?_ ?_
  · funext u
    have hu : (u : ℕ) < blockLen pr := by have := u.2; omega
    show ext K (Phi pr K τ) ((i : ℕ) * blockLen pr + u) = (τ i).1 u
    unfold ext
    rw [dif_pos (hidx _ hu), Phi_at pr K τ i _ hu, if_pos u.2]
    unfold getS
    rw [dif_pos u.2]
  · funext j
    have hj := j.2
    have hu1 : pr.m + 2 * (j : ℕ) < blockLen pr := by omega
    have hu2 : pr.m + 2 * (j : ℕ) + 1 < blockLen pr := by omega
    refine Prod.ext ?_ ?_
    · show ext K (Phi pr K τ) ((i : ℕ) * blockLen pr + pr.m + 2 * j) = ((τ i).2 j).1
      unfold ext
      rw [add_assoc, dif_pos (hidx _ hu1), Phi_at pr K τ i _ hu1, if_neg (by omega),
        Nat.add_sub_cancel_left, getH_even]
    · show ext K (Phi pr K τ) ((i : ℕ) * blockLen pr + pr.m + 2 * j + 1) = ((τ i).2 j).2
      unfold ext
      rw [add_assoc, add_assoc, dif_pos (by have := hidx _ hu2; omega)]
      rw [Phi_at' pr K τ i _ _ hu2 (by ring), if_neg (by omega),
        show pr.m + 2 * (j : ℕ) + 1 - pr.m = 2 * j + 1 by omega, getH_odd]

lemma left_inv (pr : Params) (K : ℕ) (hK : K = pr.ell * blockLen pr) (v : Fin K → ℕ) :
    Phi pr K (Psi pr K v) = v := by
  have hB : blockLen pr = pr.m + 2 * pr.t := rfl
  funext k
  have hk := k.2
  have hBpos : 0 < blockLen pr := by
    rcases Nat.eq_zero_or_pos (blockLen pr) with h | h
    · have hk' : (k : ℕ) < pr.ell * blockLen pr := hK ▸ hk
      rw [h] at hk'; simp at hk'
    · exact h
  have hdm := Nat.div_add_mod' (k : ℕ) (blockLen pr)
  have hmod := Nat.mod_lt (k : ℕ) hBpos
  have hi : (k : ℕ) / blockLen pr < pr.ell := by
    apply Nat.div_lt_of_lt_mul; rw [mul_comm, ← hK]; exact hk
  unfold Phi
  rw [dif_pos hi]
  have hext : ∀ n, n = (k : ℕ) → ext K v n = v k := by
    intro n hn; subst hn; unfold ext; rw [dif_pos hk]
  split_ifs with hu
  · unfold getS
    rw [dif_pos hu]
    show ext K v ((k : ℕ) / blockLen pr * blockLen pr + (k : ℕ) % blockLen pr) = v k
    exact hext _ hdm
  · unfold getH
    have hr : ((k : ℕ) % blockLen pr - pr.m) / 2 < pr.t := by omega
    rw [dif_pos hr]
    split_ifs with he
    · show ext K v ((k : ℕ) / blockLen pr * blockLen pr + pr.m +
        2 * (((k : ℕ) % blockLen pr - pr.m) / 2)) = v k
      apply hext; omega
    · show ext K v ((k : ℕ) / blockLen pr * blockLen pr + pr.m +
        2 * (((k : ℕ) % blockLen pr - pr.m) / 2) + 1) = v k
      apply hext; omega

lemma ext_lt (K P : ℕ) (hP : 0 < P) (v : Fin K → ℕ)
    (hv : v ∈ Fintype.piFinset fun _ : Fin K => Finset.range P) (n : ℕ) : ext K v n < P := by
  unfold ext
  split_ifs with h
  · have := Fintype.mem_piFinset.1 hv ⟨n, h⟩
    simpa using this
  · exact hP

lemma card_eq (pr : Params) (K : ℕ) (hK : K = pr.ell * blockLen pr) (hP : 0 < pr.P)
    (Ev : (Fin pr.ell → Tb pr) → Prop) [DecidablePred Ev] :
    ((Fintype.piFinset fun _ : Fin K => Finset.range pr.P).filter (fun v => Ev (Psi pr K v))).card =
      ((Fintype.piFinset fun _ : Fin pr.ell => tableSpace pr.P pr.m pr.t).filter Ev).card := by
  apply Finset.card_nbij' (Psi pr K) (Phi pr K)
  · intro v hv
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hv ⊢
    refine ⟨?_, hv.2⟩
    rw [Fintype.mem_piFinset]
    intro i
    unfold tableSpace
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    refine ⟨fun u => ?_, fun j => ?_⟩
    · simp only [Psi, starts, Finset.mem_range]; exact ext_lt K _ hP v hv.1 _
    · simp only [Psi, hashes, Finset.mem_product, Finset.mem_range]
      exact ⟨ext_lt K _ hP v hv.1 _, ext_lt K _ hP v hv.1 _⟩
  · intro τ hτ
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hτ ⊢
    refine ⟨?_, by rw [right_inv pr K hK]; exact hτ.2⟩
    rw [Fintype.mem_piFinset]
    intro k
    rw [Finset.mem_range]
    have hmem : ∀ i, τ i ∈ tableSpace pr.P pr.m pr.t := Fintype.mem_piFinset.1 hτ.1
    unfold Phi
    split_ifs with h1 h2
    · unfold getS
      rw [dif_pos h2]
      have := (Finset.mem_product.1 (hmem ⟨_, h1⟩)).1
      have := Fintype.mem_piFinset.1 this ⟨_, h2⟩
      simpa using this
    · unfold getH
      split_ifs with h3 h4
      · have := (Finset.mem_product.1 (hmem ⟨_, h1⟩)).2
        have := Fintype.mem_piFinset.1 this ⟨_, h3⟩
        simp only [Finset.mem_product, Finset.mem_range] at this
        exact this.1
      · have := (Finset.mem_product.1 (hmem ⟨_, h1⟩)).2
        have := Fintype.mem_piFinset.1 this ⟨_, h3⟩
        simp only [Finset.mem_product, Finset.mem_range] at this
        exact this.2
      · exact hP
    · exact hP
  · intro v _
    exact left_inv pr K hK v
  · intro τ _
    exact right_inv pr K hK τ

lemma pi_filter_card {α : Type*} [DecidableEq α] (ts : Finset α) (E : α → Prop) [DecidablePred E]
    (l : ℕ) :
    ((Fintype.piFinset fun _ : Fin l => ts).filter (fun τ => ∀ i, E (τ i))).card =
      (ts.filter E).card ^ l := by
  have : (Fintype.piFinset fun _ : Fin l => ts).filter (fun τ => ∀ i, E (τ i)) =
      Fintype.piFinset fun _ => ts.filter E := by
    ext τ
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · intro h i; exact ⟨h.1 i, h.2 i⟩
    · intro h; exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  rw [this, Fintype.card_piFinset]
  simp

lemma tableSpace_nonempty (P m t : ℕ) (hP : 0 < P) : (tableSpace P m t).Nonempty := by
  refine ⟨(fun _ => 0, fun _ => (0, 0)), ?_⟩
  unfold tableSpace
  simp [Fintype.mem_piFinset, hP]

lemma prob_y (pr : Params) (K : ℕ) (hK : K = pr.ell * blockLen pr) (hP : 0 < pr.P)
    (g : ℕ → ℕ) (y : ℕ) (p0 : ℝ)
    (hcov : p0 ≤ uprob (tableSpace pr.P pr.m pr.t) (fun τ => Found pr.P g τ.1 τ.2 y)) :
    unifProb (Fintype.piFinset fun _ : Fin K => Finset.range pr.P)
      (fun v => ∀ i : Fin pr.ell, ¬ Found pr.P g (Psi pr K v i).1 (Psi pr K v i).2 y) ≤
      (1 - p0) ^ pr.ell := by
  classical
  set ts := tableSpace pr.P pr.m pr.t with hts
  have hS : (Fintype.piFinset fun _ : Fin K => Finset.range pr.P).card = ts.card ^ pr.ell := by
    have h1 := card_eq pr K hK hP (fun _ => True)
    simp only [Finset.filter_true] at h1
    rw [h1]
    have h2 := pi_filter_card ts (fun _ => True) pr.ell
    simp only [implies_true, Finset.filter_true] at h2
    simpa [hts] using h2
  have hF : ((Fintype.piFinset fun _ : Fin K => Finset.range pr.P).filter
      (fun v => ∀ i : Fin pr.ell, ¬ Found pr.P g (Psi pr K v i).1 (Psi pr K v i).2 y)).card =
      (ts.filter fun τ => ¬ Found pr.P g τ.1 τ.2 y).card ^ pr.ell := by
    rw [card_eq pr K hK hP (fun τ => ∀ i : Fin pr.ell, ¬ Found pr.P g (τ i).1 (τ i).2 y)]
    exact pi_filter_card ts (fun x => ¬ Found pr.P g x.1 x.2 y) pr.ell
  have hpos : (0 : ℝ) < ts.card := by
    exact_mod_cast (tableSpace_nonempty pr.P pr.m pr.t hP).card_pos
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := ts) (fun τ => Found pr.P g τ.1 τ.2 y)
  unfold uprob at hcov
  unfold unifProb
  have hF' := hF
  have hS' := hS
  set cF := (ts.filter fun τ => Found pr.P g τ.1 τ.2 y).card
  set cN := (ts.filter fun τ => ¬ Found pr.P g τ.1 τ.2 y).card
  have heq : ((Fintype.piFinset fun _ : Fin K => Finset.range pr.P).filter
      (fun v => ∀ i : Fin pr.ell, ¬ Found pr.P g (Psi pr K v i).1 (Psi pr K v i).2 y)).card =
      cN ^ pr.ell := by convert hF' using 3
  have hcF : ((ts.filter fun τ => Found pr.P g τ.1 τ.2 y).card : ℝ) = cF := by
    simp only [cF]
  have hc : (cN : ℝ) / ts.card = 1 - (cF : ℝ) / ts.card := by
    have : (cF : ℝ) + cN = ts.card := by exact_mod_cast hsplit
    field_simp
    linarith
  have hcov' : p0 ≤ (cF : ℝ) / ts.card := by
    convert hcov using 3
  have hle1 : (cF : ℝ) / ts.card ≤ 1 := by
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le _ _
  calc (_ : ℝ) = ((cN : ℝ) / ts.card) ^ pr.ell := by
        rw [div_pow]
        congr 1
        · norm_cast
          convert heq
        · rw [hS']; push_cast; rfl
    _ = (1 - (cF : ℝ) / ts.card) ^ pr.ell := by rw [hc]
    _ ≤ (1 - p0) ^ pr.ell := pow_le_pow_left₀ (by linarith) (by linarith) _

lemma union_bound {α : Type*} (S : Finset α) (E : α → Prop) (F : ℕ → α → Prop) (N : ℕ)
    (h : ∀ a ∈ S, E a → ∃ y < N, F y a) :
    unifProb S E ≤ ∑ y ∈ Finset.range N, unifProb S (F y) := by
  classical
  unfold unifProb
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  norm_cast
  calc (S.filter E).card ≤ ((Finset.range N).biUnion fun y => S.filter (F y)).card := by
        apply Finset.card_le_card
        intro a ha
        rw [Finset.mem_filter] at ha
        obtain ⟨y, hy, hF⟩ := h a ha.1 ha.2
        rw [Finset.mem_biUnion]
        exact ⟨y, Finset.mem_range.2 hy, Finset.mem_filter.2 ⟨ha.1, hF⟩⟩
    _ ≤ ∑ y ∈ Finset.range N, (S.filter (F y)).card := Finset.card_biUnion_le

lemma collCount_ge (P : ℕ) (g : ℕ → ℕ) : P ≤ collCount P g := by
  unfold collCount
  have : (Finset.range P).image (fun x => (x, x)) ⊆
      (Finset.range P ×ˢ Finset.range P).filter fun uv => g uv.1 = g uv.2 := by
    intro uv huv
    rw [Finset.mem_image] at huv
    obtain ⟨x, hx, rfl⟩ := huv
    simp [Finset.mem_range.1 hx]
  calc P = ((Finset.range P).image (fun x => (x, x))).card := by
        rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]; simp
    _ ≤ _ := Finset.card_le_card this

lemma ceil_div_mul (a c : ℕ) (hc : 0 < c) : a ≤ (a + c - 1) / c * c := by
  have h1 := Nat.div_add_mod (a + c - 1) c
  have h2 := Nat.mod_lt (a + c - 1) hc
  rw [mul_comm]
  omega

lemma log_le_lam (N : ℕ) : Real.log ((N : ℝ) + 2) ≤ (Nat.log 2 (N + 2) + 1 : ℕ) := by
  have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (N + 2)
  have h2 : ((N : ℝ) + 2) < (2 : ℝ) ^ (Nat.log 2 (N + 2) + 1) := by exact_mod_cast h1
  have h3 : Real.log ((N : ℝ) + 2) < Real.log ((2 : ℝ) ^ (Nat.log 2 (N + 2) + 1)) :=
    Real.log_lt_log (by positivity) h2
  rw [Real.log_pow] at h3
  have h4 := Real.log_two_lt_d9
  have h5 : (0 : ℝ) ≤ ((Nat.log 2 (N + 2) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast at h3 h5 ⊢
  nlinarith

theorem core (N T D : ℕ) (f : ℕ → ℕ) (d : ℝ) (hN : 1 ≤ N) (hf : IsSelfMap N f)
    (hdD : d + 1 ≤ (D : ℝ)) (hreg : rainbowRegime (params N T D f)) :
    unifProb (Fintype.piFinset fun _ : Fin (numCoins (params N T D f)) =>
        Finset.range (params N T D f).P)
      (fun v => ∃ y < N, ¬ InvertsAt N f y
        (rainbowQuery N f (params N T D f)
          (fun i => if h : i < numCoins (params N T D f) then v ⟨i, h⟩ else 0) y)) ≤
      ((N : ℝ) + 2) ^ (-d) := by
  set pr := params N T D f with hpr
  set K := numCoins pr with hKdef
  have hK : K = pr.ell * blockLen pr := by
    rw [hKdef]; unfold numCoins; rw [if_pos hreg]
  have hPdef : pr.P = primeAbove N := rfl
  have hspec := Nat.find_spec (Nat.exists_infinite_primes N)
  have hPprime : pr.P.Prime := by rw [hPdef]; exact hspec.2
  have hNP : N ≤ pr.P := by rw [hPdef]; exact hspec.1
  have hPpos : 0 < pr.P := hPprime.pos
  have hQdef : pr.Q = collCount pr.P (gExt N f) := rfl
  have hQge : pr.P ≤ pr.Q := by rw [hQdef]; exact collCount_ge _ _
  have hM0 : pr.M0 = pr.P ^ 2 / (32 * pr.Q) := rfl
  have hm : pr.m = pr.M0 / pr.t := rfl
  have hell : pr.ell = (8 * pr.P * pr.l + pr.m * pr.t - 1) / (pr.m * pr.t) := rfl
  have hl : pr.l = D * (Nat.log 2 (N + 2) + 1) := rfl
  obtain ⟨hM1, ht1, htM⟩ := hreg
  have hm1 : 1 ≤ pr.m := by rw [hm]; exact Nat.div_pos htM (by omega)
  have hmt_le : pr.m * pr.t ≤ pr.M0 := by rw [hm]; exact Nat.div_mul_le_self _ _
  have h32 : 32 * (pr.m * pr.t) * pr.Q ≤ pr.P ^ 2 := by
    have := Nat.div_mul_le_self (pr.P ^ 2) (32 * pr.Q)
    rw [← hM0] at this
    calc 32 * (pr.m * pr.t) * pr.Q ≤ 32 * pr.M0 * pr.Q := by gcongr
      _ = pr.M0 * (32 * pr.Q) := by ring
      _ ≤ _ := this
  have hmtP : pr.m * pr.t ≤ pr.P := by
    have : 32 * (pr.m * pr.t) * pr.P ≤ pr.P * pr.P := by
      calc 32 * (pr.m * pr.t) * pr.P ≤ 32 * (pr.m * pr.t) * pr.Q := by gcongr
        _ ≤ pr.P ^ 2 := h32
        _ = pr.P * pr.P := by ring
    have h' : 32 * (pr.m * pr.t) ≤ pr.P := Nat.le_of_mul_le_mul_right this hPpos
    omega
  have hmtpos : 0 < pr.m * pr.t := Nat.mul_pos (by omega) (by omega)
  have hellb : 8 * pr.P * pr.l ≤ pr.ell * (pr.m * pr.t) := by
    rw [hell]; exact ceil_div_mul _ _ hmtpos
  have hg : ∀ x < pr.P, gExt N f x < pr.P := by
    intro x hx
    unfold gExt
    split_ifs with h
    · exact lt_of_lt_of_le (hf x h) hNP
    · exact hx
  -- coverage
  set p0 : ℝ := ((pr.m : ℝ) * pr.t) / (8 * pr.P) with hp0
  have hcov : ∀ y, (∃ x < N, f x = y) →
      p0 ≤ uprob (tableSpace pr.P pr.m pr.t) (fun τ => Found pr.P (gExt N f) τ.1 τ.2 y) := by
    intro y ⟨x, hx, hfx⟩
    have := rainbow_coverage pr.P hPprime (gExt N f) hg pr.m pr.t y
      ⟨x, lt_of_lt_of_le hx hNP, by unfold gExt; rw [if_pos hx]; exact hfx⟩ hmtP
      (by rw [← hQdef]; exact h32)
    simpa [hp0] using this
  -- per-y events
  let F : ℕ → (Fin K → ℕ) → Prop := fun y v =>
    (∃ x < N, f x = y) ∧ ∀ i : Fin pr.ell, ¬ Found pr.P (gExt N f) (Psi pr K v i).1 (Psi pr K v i).2 y
  have hFy : ∀ y, unifProb (Fintype.piFinset fun _ : Fin K => Finset.range pr.P) (F y) ≤
      (1 - p0) ^ pr.ell := by
    intro y
    by_cases hpre : ∃ x < N, f x = y
    · have h1 := prob_y pr K hK hPpos (gExt N f) y p0 (hcov y hpre)
      have : F y = fun v => ∀ i : Fin pr.ell,
          ¬ Found pr.P (gExt N f) (Psi pr K v i).1 (Psi pr K v i).2 y := by
        funext v; simp only [F, hpre, true_and]
      rw [this]; exact h1
    · have : F y = fun _ => False := by funext v; simp only [F, hpre, false_and]
      rw [this]
      unfold unifProb
      simp only [Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div]
      apply pow_nonneg
      have : (pr.m : ℝ) * pr.t ≤ pr.P := by exact_mod_cast hmtP
      have hPr : (0 : ℝ) < pr.P := by exact_mod_cast hPpos
      rw [hp0, sub_nonneg, div_le_one (by positivity)]
      linarith
  have hunion := union_bound (Fintype.piFinset fun _ : Fin K => Finset.range pr.P)
    (fun v => ∃ y < N, ¬ InvertsAt N f y
        (rainbowQuery N f pr (fun i => if h : i < K then v ⟨i, h⟩ else 0) y)) F N
    (by
      intro v _ ⟨y, hy, hbad⟩
      obtain ⟨hpre, hall⟩ := rainbow_bad N f pr _ y hy hbad
      exact ⟨y, hy, hpre, fun i => hall i i.2⟩)
  refine le_trans hunion ?_
  have hsum : ∑ y ∈ Finset.range N, unifProb (Fintype.piFinset fun _ : Fin K => Finset.range pr.P)
      (F y) ≤ N * (1 - p0) ^ pr.ell := by
    calc _ ≤ ∑ _y ∈ Finset.range N, (1 - p0) ^ pr.ell := Finset.sum_le_sum fun y _ => hFy y
      _ = N * (1 - p0) ^ pr.ell := by simp
  refine le_trans hsum ?_
  -- numerics
  have hPr : (0 : ℝ) < pr.P := by exact_mod_cast hPpos
  have hp0nn : 0 ≤ p0 := by positivity
  have hp0le : p0 ≤ 1 := by
    have : (pr.m : ℝ) * pr.t ≤ pr.P := by exact_mod_cast hmtP
    rw [hp0, div_le_one (by positivity)]; linarith
  have hexp : (1 - p0) ^ pr.ell ≤ Real.exp (-(pr.ell * p0)) := by
    calc (1 - p0) ^ pr.ell ≤ (Real.exp (-p0)) ^ pr.ell := by
          apply pow_le_pow_left₀ (by linarith)
          have := Real.add_one_le_exp (-p0); linarith
      _ = Real.exp (-(pr.ell * p0)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hlam : (pr.l : ℝ) ≤ pr.ell * p0 := by
    have : ((8 * pr.P * pr.l : ℕ) : ℝ) ≤ ((pr.ell * (pr.m * pr.t) : ℕ) : ℝ) := by
      exact_mod_cast hellb
    push_cast at this
    rw [hp0, mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
  have hlog : (D : ℝ) * Real.log ((N : ℝ) + 2) ≤ pr.l := by
    rw [hl]; push_cast
    have := log_le_lam N
    push_cast at this
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
  have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hrpow : Real.exp (-(pr.ell * p0)) ≤ ((N : ℝ) + 2) ^ (-(D : ℝ)) := by
    rw [Real.rpow_def_of_pos hN2]
    apply Real.exp_le_exp.2
    nlinarith
  have hfin : (N : ℝ) * ((N : ℝ) + 2) ^ (-(D : ℝ)) ≤ ((N : ℝ) + 2) ^ (-d) := by
    have h1 : (N : ℝ) * ((N : ℝ) + 2) ^ (-(D : ℝ)) ≤ ((N : ℝ) + 2) * ((N : ℝ) + 2) ^ (-(D : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hN2.le _)
    have h2 : ((N : ℝ) + 2) * ((N : ℝ) + 2) ^ (-(D : ℝ)) = ((N : ℝ) + 2) ^ (1 + -(D : ℝ)) := by
      rw [Real.rpow_add hN2, Real.rpow_one]
    have h3 : ((N : ℝ) + 2) ^ (1 + -(D : ℝ)) ≤ ((N : ℝ) + 2) ^ (-d) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc (N : ℝ) * (1 - p0) ^ pr.ell ≤ N * ((N : ℝ) + 2) ^ (-(D : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_trans hexp hrpow) hNn
    _ ≤ _ := hfin

end RS3_W3

open RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN in
theorem solution (N T D : ℕ) (f : ℕ → ℕ) (d : ℝ) (hN : 1 ≤ N) (hf : IsSelfMap N f)
    (hdD : d + 1 ≤ (D : ℝ)) :
    unifProb (Fintype.piFinset fun _ : Fin (numCoins (params N T D f)) =>
        Finset.range (params N T D f).P)
      (fun v => ∃ y < N, ¬ InvertsAt N f y
        (fnQuery N T D f (fun i => if h : i < numCoins (params N T D f) then v ⟨i, h⟩ else 0) y)) ≤
      ((N : ℝ) + 2) ^ (-d) := by
  by_cases hreg : rainbowRegime (params N T D f)
  · have hq : ∀ dr y, fnQuery N T D f dr y = rainbowQuery N f (params N T D f) dr y := by
      intro dr y; unfold fnQuery; rw [if_pos hreg]
    simp only [hq]
    exact RS3_W3.core N T D f d hN hf hdD hreg
  · have hq : ∀ dr y, fnQuery N T D f dr y = tableQuery N f y := by
      intro dr y; unfold fnQuery; rw [if_neg hreg]
    simp only [hq, RS3_W3.table_inverts, not_true_eq_false, and_false, exists_false]
    unfold unifProb
    simp only [Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div]
    exact Real.rpow_nonneg (by positivity) _
