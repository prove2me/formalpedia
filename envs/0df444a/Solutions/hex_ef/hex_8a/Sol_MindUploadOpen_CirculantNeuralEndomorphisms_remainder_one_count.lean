-- Prove2me | solution 1 for MindUploadOpen.CirculantNeuralEndomorphisms.remainder_one_count
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T19:04:16.674157+00:00
-- url     : https://prove2.me/submissions/f2d32945-bba3-4cb8-9c22-c9e82d541765

import Definitions.hex_e9.hex_79.Def_MOP_CirculantNeuralEndomorphisms

noncomputable section
open MindUploadOpen.CirculantNeuralEndomorphisms

theorem rmo_vsub {n : ℕ} (a b : Fin n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else a.val + n - b.val := by
  have ha := a.isLt; have hb := b.isLt
  rw [Fin.val_sub]
  split_ifs with h
  · rw [show n - b.val + a.val = (a.val - b.val) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem rmo_vadd {n : ℕ} (a b : Fin n) :
    (a + b).val = if a.val + b.val < n then a.val + b.val else a.val + b.val - n := by
  have ha := a.isLt; have hb := b.isLt
  rw [Fin.val_add]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h]
  · rw [show a.val + b.val = (a.val + b.val - n) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]; omega

theorem rmo_coord (n p : ℕ) (j i : Fin n) :
    coordinate n p j i = if (i - j).val < p then 1 else 0 := by
  unfold coordinate
  have hj := j.isLt
  rw [Fin.val_sub, show i.val + n - j.val = n - j.val + i.val by omega]

theorem rmo_card_lt (n p : ℕ) (hpn : p ≤ n) :
    (Finset.univ.filter (fun y : Fin n => y.val < p)).card = p := by
  rw [← Finset.card_range p]
  apply Finset.card_bij (fun y _ => y.val)
  · intro a ha; simp at ha; simpa using ha
  · intro a _ b _ h; exact Fin.ext h
  · intro b hb; simp at hb; exact ⟨⟨b, by omega⟩, by simpa using hb, rfl⟩

theorem rmo_card_shift (n : ℕ) [NeZero n] (P : Fin n → Prop) [DecidablePred P] (j : Fin n) :
    (Finset.univ.filter (fun x : Fin n => P (x - j))).card = (Finset.univ.filter P).card := by
  apply Finset.card_bij (fun x _ => x - j)
  · intro a ha; simpa using ha
  · intro a _ b _ h; simpa using h
  · intro b hb; refine ⟨b + j, by simpa using hb, by simp⟩

theorem rmo_card_shift' (n : ℕ) [NeZero n] (P : Fin n → Prop) [DecidablePred P] (x : Fin n) :
    (Finset.univ.filter (fun j : Fin n => P (x - j))).card = (Finset.univ.filter P).card := by
  apply Finset.card_bij (fun j _ => x - j)
  · intro a ha; simpa using ha
  · intro a _ b _ h; simpa using h
  · intro b hb; refine ⟨x - b, by simpa using hb, by simp⟩

theorem rmo_double (n p : ℕ) [NeZero n] (hpn : p ≤ n) (q : Fin n → Fin n) :
    ∑ j : Fin n, (Finset.univ.filter (fun i => (q i - j).val < p)).card = n * p := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ i : Fin n, (∑ j : Fin n, if (q i - j).val < p then 1 else 0) = p := by
    intro i
    rw [← Finset.card_filter, rmo_card_shift' n (fun y => y.val < p) (q i), rmo_card_lt n p hpn]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]


theorem rmo_eq_iff {n : ℕ} (x j : Fin n) : x = j ↔ (x - j).val = 0 := by
  have := x.isLt; have := j.isLt
  rw [rmo_vsub]
  constructor
  · rintro rfl; simp
  · intro h; apply Fin.ext; split_ifs at h <;> omega

theorem rmo_U1 {n p : ℕ} (hp : 1 ≤ p) (hpn : p + 1 < n) (u : Fin n) :
    (u.val < p ∧ ¬ (u - ⟨1, by omega⟩).val < p) ↔ u.val = 0 := by
  have := u.isLt
  have h := rmo_vsub u ⟨1, by omega⟩
  simp only [Fin.val_mk] at h
  split_ifs at h <;> omega

theorem rmo_U2 {n p : ℕ} (hp : 1 ≤ p) (hpn : p + 1 < n) (u : Fin n) :
    ((u - ⟨1, by omega⟩).val < p ∧ ¬ u.val < p) ↔ u.val = p := by
  have := u.isLt
  have h := rmo_vsub u ⟨1, by omega⟩
  simp only [Fin.val_mk] at h
  split_ifs at h <;> omega

theorem rmo_key (n p : ℕ) [NeZero n] (hp : 2 < p) (h2p : 2 * p + 1 ≤ n) (q : Fin n → Fin n)
    (hinj : Function.Injective q) (j a b : Fin n)
    (hfib : ∀ i, q i = j ↔ ((i - a).val < p ∧ ¬ (i - b).val < p)) (hex : ∃ i, q i = j) :
    ((b - a).val = 1 ∧ q a = j) ∨
      ((b - a).val = n - 1 ∧ q (a + ⟨p - 1, by omega⟩) = j) := by
  have hc : ∀ c : Fin n, q (a + c) = j ↔ (c.val < p ∧ ¬ (c - (b - a)).val < p) := by
    intro c
    rw [hfib, show a + c - a = c by grind, show a + c - b = c - (b - a) by grind]
  obtain ⟨i, hi⟩ := hex
  have hi' := (hc (i - a)).1 (by rwa [show a + (i - a) = i by grind])
  have hvl := (b - a).isLt
  have hs := rmo_vsub (i - a) (b - a)
  have mem : ∀ (c : ℕ) (hc' : c < n), c < p → ¬ (c + n - (b - a).val < p) →
      c < (b - a).val → q (a + ⟨c, hc'⟩) = j := by
    intro c hc' h1 h2 h3
    rw [hc]; refine ⟨h1, ?_⟩
    rw [rmo_vsub]; simp only [Fin.val_mk]; split_ifs <;> omega
  have hz : ∀ h : 0 < n, a + ⟨0, h⟩ = a := by
    intro h; apply Fin.ext; rw [rmo_vadd]; simp only [Fin.val_mk]; split_ifs <;> omega
  by_cases h0 : (b - a).val = 0
  · exfalso; split_ifs at hs <;> omega
  by_cases h1 : (b - a).val = 1
  · left; refine ⟨h1, ?_⟩
    have := mem 0 (by omega) (by omega) (by omega) (by omega)
    rwa [hz] at this
  by_cases h2 : (b - a).val ≤ n - p
  · exfalso
    have e0 := mem 0 (by omega) (by omega) (by omega) (by omega)
    have e1 := mem 1 (by omega) (by omega) (by omega) (by omega)
    have := congrArg Fin.val (add_left_cancel (hinj (e0.trans e1.symm)))
    simp at this
  by_cases h3 : (b - a).val ≤ n - 2
  · exfalso
    have e0 := mem (p - 1) (by omega) (by omega) (by omega) (by omega)
    have e1 := mem (p - 2) (by omega) (by omega) (by omega) (by omega)
    have := congrArg Fin.val (add_left_cancel (hinj (e0.trans e1.symm)))
    simp at this; omega
  · right; refine ⟨by omega, ?_⟩
    exact mem (p - 1) (by omega) (by omega) (by omega) (by omega)

theorem rmo_classify (n p d : ℕ) [NeZero n] (hp : 2 < p) (hn : n = p * d + 1) (hd : 2 ≤ d)
    (q : Fin n → Fin n)
    (hv : ∀ j : Fin n, (∀ i, ¬ (q i - j).val < p) ∨ (∀ i, (q i - j).val < p) ∨
      ∃ k : Fin n, ∀ i, ((q i - j).val < p ↔ (i - k).val < p)) :
    (∃ t, ∀ i, q i = t) ∨ (∃ t : Fin n, ∀ i, q i = i + t) ∨ (∃ t : Fin n, ∀ i, q i = t - i) := by
  have h2p : 2 * p + 1 ≤ n := by
    have : p * 2 ≤ p * d := Nat.mul_le_mul_left p hd
    omega
  by_cases hconst : ∃ t, ∀ i, q i = t
  · exact Or.inl hconst
  right
  push_neg at hconst
  obtain ⟨i1, hi1⟩ := hconst (q 0)
  let S : Fin n → Finset (Fin n) := fun j => Finset.univ.filter (fun i => (q i - j).val < p)
  have hG : ∀ j, (S j).card = 0 ∨ (S j).card = n ∨ (S j).card = p := by
    intro j
    rcases hv j with h | h | ⟨k, h⟩
    · left; simp [S, h]
    · right; left; simp [S, h]
    · right; right
      rw [show S j = Finset.univ.filter (fun i => (i - k).val < p) from
        Finset.filter_congr (fun i _ => h i)]
      rw [rmo_card_shift n (fun y => y.val < p) k, rmo_card_lt n p (by omega)]
  -- the number of j with S j = univ is < p
  have hA : (Finset.univ.filter (fun j => (S j).card = n)).card < p := by
    have hxy : q i1 ≠ q 0 := hi1
    have hj0 : ∃ j0, (q 0 - j0).val < p ∧ ¬ (q i1 - j0).val < p := by
      have hv1 := rmo_vsub (q i1) (q 0)
      have hne : (q i1).val ≠ (q 0).val := fun h => hxy (Fin.ext h)
      have := (q i1).isLt; have := (q 0).isLt
      by_cases hyx : (q i1 - q 0).val < p
      · refine ⟨q 0 - ⟨p - 1, by omega⟩, ?_, ?_⟩
        · rw [show q 0 - (q 0 - ⟨p - 1, by omega⟩) = ⟨p - 1, by omega⟩ by grind]
          simp only [Fin.val_mk]; omega
        · rw [show q i1 - (q 0 - ⟨p - 1, by omega⟩) = (q i1 - q 0) + ⟨p - 1, by omega⟩ by grind,
            rmo_vadd]
          simp only [Fin.val_mk]; split_ifs at hv1 ⊢ <;> omega
      · refine ⟨q 0, ?_, hyx⟩
        rw [rmo_vsub]; simp; omega
    obtain ⟨j0, hx0, hy0⟩ := hj0
    have hsub : Finset.univ.filter (fun j => (S j).card = n) ⊆
        (Finset.univ.filter (fun j => (q 0 - j).val < p)).erase j0 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have huniv : S j = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hj)
      have hx : (0 : Fin n) ∈ S j := huniv ▸ Finset.mem_univ _
      have hy : i1 ∈ S j := huniv ▸ Finset.mem_univ _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hx⟩
      rintro rfl; exact hy0 hy
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (by simpa using hx0),
      rmo_card_shift' n (fun y => y.val < p) (q 0), rmo_card_lt n p (by omega)] at hc
    omega
  -- decomposition of the sum
  have hsum : ∑ j : Fin n, (S j).card = n * p := rmo_double n p (by omega) q
  have hdecomp : ∀ j, (S j).card = n * (if (S j).card = n then 1 else 0) +
      p * (if (S j).card = p then 1 else 0) := by
    intro j
    rcases hG j with h | h | h <;> rw [h] <;> split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun j _ => hdecomp j), Finset.sum_add_distrib] at hsum
  simp only [← smul_eq_mul, Finset.sum_nsmul] at hsum
  simp only [smul_eq_mul, ← Finset.card_filter] at hsum
  have ha0 : (Finset.univ.filter (fun j => (S j).card = n)).card = 0 := by
    generalize (Finset.univ.filter (fun j => (S j).card = n)).card = a at hA hsum
    generalize (Finset.univ.filter (fun j => (S j).card = p)).card = b at hsum
    have e : a + p * (d * a + b) = p * (p * d + 1) := by subst hn; grind
    have := congrArg (· % p) e
    simp only [Nat.add_mul_mod_self_left, Nat.mul_mod_right] at this
    rwa [Nat.mod_eq_of_lt hA] at this
  rw [ha0] at hsum
  have hbn : (Finset.univ.filter (fun j => (S j).card = p)).card = n := by
    have : p * (Finset.univ.filter (fun j => (S j).card = p)).card = p * n := by
      rw [Nat.mul_comm p n]; omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hGp : ∀ j, (S j).card = p := by
    intro j
    have hB : Finset.univ.filter (fun j => (S j).card = p) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hbn)
    have := Finset.mem_univ j
    rw [← hB] at this
    simpa using this
  have hk : ∀ j, ∃ k : Fin n, ∀ i, ((q i - j).val < p ↔ (i - k).val < p) := by
    intro j
    rcases hv j with h | h | h
    · exfalso; have := hGp j; simp [S, h] at this <;> omega
    · exfalso; have := hGp j; simp [S, h] at this <;> omega
    · exact h
  choose σ hσ using hk
  obtain ⟨o, ho⟩ : ∃ o : Fin n, o.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Fin n, P.val = p := ⟨⟨p, by omega⟩, rfl⟩
  have hsubo : ∀ u : Fin n, (u - o).val = if u.val = 0 then n - 1 else u.val - 1 := by
    intro u
    have e := rmo_vsub u o
    have := u.isLt
    rw [ho] at e
    split_ifs at e ⊢ <;> omega
  have hstep : ∀ x : Fin n, (∀ i, q i ≠ x) → ∀ i, q i ≠ x + P := by
    intro x hx
    have hsub : S x ⊆ S (x + o) := by
      intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hne : (q i - x).val ≠ 0 := fun h => hx i ((rmo_eq_iff _ _).2 h)
      rw [show q i - (x + o) = q i - x - o by grind, hsubo]
      split_ifs <;> omega
    have heq : S x = S (x + o) := Finset.eq_of_subset_of_card_le hsub (by rw [hGp, hGp])
    intro i hi
    have h1 : i ∈ S (x + o) := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hi, show x + P - (x + o) = P - o by grind, hsubo]
      split_ifs <;> omega
    rw [← heq] at h1
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    rw [hi, show x + P - x = P by grind] at h1
    omega
  have hiter : ∀ x : Fin n, (∀ i, q i ≠ x) → ∀ m : ℕ, ∀ i,
      q i ≠ x + ⟨(m * p) % n, Nat.mod_lt _ (by omega)⟩ := by
    intro x hx m
    induction m with
    | zero =>
      have e : x + ⟨(0 * p) % n, Nat.mod_lt _ (by omega)⟩ = x := by
        apply Fin.ext; simp [Fin.val_add, Nat.mod_eq_of_lt x.isLt]
      rw [e]; exact hx
    | succ m ih =>
      have := hstep _ ih
      have e : x + ⟨(m * p) % n, Nat.mod_lt _ (by omega)⟩ + P =
          x + ⟨((m + 1) * p) % n, Nat.mod_lt _ (by omega)⟩ := by
        rw [add_assoc]; congr 1; apply Fin.ext
        rw [Fin.val_add, hP]
        simp only
        rw [Nat.add_mul, one_mul, Nat.add_mod (m * p) p, Nat.mod_eq_of_lt (show p < n by omega)]
      rwa [e] at this
  have hsurj : Function.Surjective q := by
    intro y
    by_contra hy
    push Not at hy
    have i0 : Fin n := y
    obtain ⟨w, hw⟩ : ∃ w, (q i0 - y).val + w + 1 = n := ⟨n - 1 - (q i0 - y).val, by
      have := (q i0 - y).isLt; omega⟩
    apply hiter y hy (d * (w + 1)) i0
    have hm : d * (w + 1) * p = n * w + (q i0 - y).val := by
      subst hn
      have : (q i0 - y).val + w = p * d := by omega
      grind
    apply Fin.ext
    rw [Fin.val_add]
    simp only
    rw [hm, Nat.mul_add_mod, Nat.mod_eq_of_lt (q i0 - y).isLt]
    have e := rmo_vsub (q i0) y
    have := (q i0).isLt; have := y.isLt
    split_ifs at e
    · rw [e, show y.val + ((q i0).val - y.val) = (q i0).val by omega, Nat.mod_eq_of_lt (q i0).isLt]
    · rw [e, show y.val + ((q i0).val + n - y.val) = (q i0).val + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (q i0).isLt]
  have hinj : Function.Injective q := Finite.injective_iff_surjective.2 hsurj
  have hfib : ∀ j i, q i = j ↔ ((i - σ j).val < p ∧ ¬ (i - σ (j + o)).val < p) := by
    intro j i
    rw [← hσ j, ← hσ (j + o), rmo_eq_iff, show q i - (j + o) = q i - j - o by grind, hsubo]
    split_ifs <;> omega
  have hkey := fun j => rmo_key n p hp h2p q hinj j (σ j) (σ (j + o)) (hfib j) (hsurj j)
  have hσinj : Function.Injective σ := by
    intro j j' h
    by_contra hne
    obtain ⟨a, ha⟩ := hsurj j
    obtain ⟨b, hb⟩ := hsurj j'
    have h1 : (q a - j').val < p := by
      rw [hσ j', ← h, ← hσ j, ha, sub_self]; simpa using (show 0 < p by omega)
    have h2 : (q b - j).val < p := by
      rw [hσ j, h, ← hσ j', hb, sub_self]; simpa using (show 0 < p by omega)
    rw [ha] at h1; rw [hb] at h2
    have e1 := rmo_vsub j j'; have e2 := rmo_vsub j' j
    have : j.val ≠ j'.val := fun e => hne (Fin.ext e)
    have := j.isLt; have := j'.isLt
    rw [e1] at h1; rw [e2] at h2
    split_ifs at h1 h2 <;> omega
  have hplus : ∀ a b : Fin n, (b - a).val = 1 → b = a + o := by
    intro a b h; apply Fin.ext; rw [rmo_vadd, ho]; rw [rmo_vsub] at h
    have := a.isLt; have := b.isLt
    split_ifs at h ⊢ <;> omega
  have hminus : ∀ a b : Fin n, (b - a).val = n - 1 → b + o = a := by
    intro a b h; apply Fin.ext; rw [rmo_vadd, ho]; rw [rmo_vsub] at h
    have := a.isLt; have := b.isLt
    split_ifs at h ⊢ <;> omega
  have hoo : ∀ j : Fin n, j + o + o ≠ j := by
    intro j h
    have e := congrArg Fin.val h
    rw [rmo_vadd, rmo_vadd, ho] at e
    have := j.isLt
    split_ifs at e <;> omega
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin n, Q = ⟨p - 1, by omega⟩ := ⟨_, rfl⟩
  have hstep2 : ∀ j, (σ (j + o) = σ j + o ∧ q (σ j) = j) ∨
      (σ (j + o) + o = σ j ∧ q (σ j + Q) = j) := by
    intro j
    rcases hkey j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hplus _ _ h1, h2⟩
    · exact Or.inr ⟨hminus _ _ h1, by rw [hQ]; exact h2⟩
  have hsucc : ∀ m (hm : m + 1 < n), (⟨m + 1, hm⟩ : Fin n) = ⟨m, by omega⟩ + o := by
    intro m hm; apply Fin.ext; rw [rmo_vadd, ho]; simp only; split_ifs <;> omega
  have hind : ∀ R : Fin n → Prop, R 0 → (∀ j, R j → R (j + o)) → ∀ j, R j := by
    intro R h0 hs j
    have : ∀ m (hm : m < n), R ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero => intro hm; rw [show (⟨0, hm⟩ : Fin n) = 0 from Fin.ext (by simp)]; exact h0
      | succ m ih => intro hm; rw [hsucc m hm]; exact hs _ (ih (by omega))
    exact this j.val j.isLt
  have nomix1 : ∀ j, σ (j + o) = σ j + o → σ (j + o + o) + o = σ (j + o) → False := by
    intro j h1 h2
    rw [h1] at h2
    exact hoo j (hσinj (add_right_cancel h2))
  have nomix2 : ∀ j, σ (j + o) + o = σ j → σ (j + o + o) = σ (j + o) + o → False := by
    intro j h1 h2
    rw [h1] at h2
    exact hoo j (hσinj h2)
  by_cases h0 : σ (0 + o) = σ 0 + o ∧ q (σ 0) = 0
  · have hall : ∀ j, σ (j + o) = σ j + o ∧ q (σ j) = j :=
      hind _ h0 (fun j hj => (hstep2 (j + o)).resolve_right (fun hm => nomix1 j hj.1 hm.1))
    left
    have hq1 : ∀ i, q (i + o) = q i + o := by
      intro i
      have hσi : σ (q i) = i := hinj (by rw [(hall (q i)).2])
      rw [← (hall (q i + o)).2, (hall (q i)).1, hσi]
    refine ⟨q 0, hind _ (by simp) (fun j hj => ?_)⟩
    rw [hq1, hj, add_right_comm]
  · have h0' := (hstep2 0).resolve_left h0
    have hall : ∀ j, σ (j + o) + o = σ j ∧ q (σ j + Q) = j :=
      hind _ h0' (fun j hj => (hstep2 (j + o)).resolve_left (fun hm => nomix2 j hj.1 hm.1))
    right
    have hq1 : ∀ i, q (i - o) = q i + o := by
      intro i
      have hτ : σ (q i) + Q = i := hinj (by rw [(hall (q i)).2])
      have h1 := (hall (q i)).1
      have e : σ (q i + o) + Q = i - o := by grind
      rw [← e, (hall (q i + o)).2]
    refine ⟨q 0, hind _ (by simp) (fun j hj => ?_)⟩
    have := hq1 (j + o)
    rw [add_sub_cancel_right, hj] at this
    grind

theorem rmo_zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

theorem rmo_ringHom_eval (n : ℕ) (ψ : (Fin n → ZMod 2) →+* ZMod 2) :
    ∃ k : Fin n, ∀ f : Fin n → ZMod 2, ψ f = f k := by
  classical
  have hsum : ∑ k : Fin n, ψ (Pi.single k 1) = 1 := by
    rw [← map_sum]
    have : (∑ k : Fin n, (Pi.single k (1 : ZMod 2) : Fin n → ZMod 2)) = 1 := by
      ext i
      have h := map_sum (Pi.evalAddMonoidHom (fun _ : Fin n => ZMod 2) i)
        (fun k : Fin n => (Pi.single k (1 : ZMod 2) : Fin n → ZMod 2)) Finset.univ
      simp only [Pi.evalAddMonoidHom_apply] at h
      rw [h]
      simp [Pi.single_apply]
    rw [this, map_one]
  have hex : ∃ k : Fin n, ψ (Pi.single k 1) = 1 := by
    by_contra h
    push Not at h
    have : ∀ k : Fin n, ψ (Pi.single k 1) = 0 := fun k =>
      (rmo_zmod2_cases _).resolve_right (h k)
    rw [Finset.sum_eq_zero (fun k _ => this k)] at hsum
    exact zero_ne_one hsum
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, fun f => ?_⟩
  have hmul : f * Pi.single k 1 = Pi.single k (f k) := by
    ext i
    by_cases h : i = k
    · subst h; simp
    · simp [h]
  have h1 : ψ f = ψ (Pi.single k (f k)) := by
    rw [← hmul, map_mul, hk, mul_one]
  rw [h1]
  rcases rmo_zmod2_cases (f k) with h | h
  · rw [h]; simp
  · rw [h]; exact hk

theorem rmo_endo_eq_code (n p : ℕ) : endomorphismCount n p = codeMapCount n p := by
  classical
  have hbij : Function.Bijective (neuralPullback n p) := by
    constructor
    · intro q q' h
      have h' : pullback n q.val = pullback n q'.val := congrArg Subtype.val h
      apply Subtype.ext
      funext i
      have := congrFun (RingHom.congr_fun h' (Pi.single (q.val i) 1)) i
      simp only [pullback, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at this
      by_contra hne
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at this
      exact one_ne_zero this
    · intro φ
      have hk : ∀ i : Fin n, ∃ k : Fin n, ∀ f : Fin n → ZMod 2, φ.val f i = f k :=
        fun i => rmo_ringHom_eval n ((Pi.evalRingHom (fun _ : Fin n => ZMod 2) i).comp φ.val)
      choose q hq using hk
      have hφ : φ.val = pullback n q := by
        ext f i
        exact hq i f
      have hcode : IsNeuralCodeMap n p q := by
        intro j
        have := φ.property j
        rw [hφ] at this
        exact this
      refine ⟨⟨q, hcode⟩, ?_⟩
      apply Subtype.ext
      exact hφ.symm
  unfold endomorphismCount codeMapCount
  exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm

theorem rmo_ite_iff {A B : Prop} [Decidable A] [Decidable B]
    (h : (if A then (1 : ZMod 2) else 0) = if B then 1 else 0) : A ↔ B := by
  by_cases a : A <;> by_cases b : B <;> simp only [a, b, if_true, if_false] at h ⊢
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem solution
    (n p d : ℕ) (hp : 2 < p) (hpn : p < n - 1)
    (hcoprime : Nat.Coprime p n) (hn : n = p * d + 1) :
    endomorphismCount n p = 3 * n := by
  classical
  have hd : 2 ≤ d := by
    rcases Nat.lt_or_ge d 2 with h | h
    · exfalso
      have : d = 0 ∨ d = 1 := by omega
      rcases this with rfl | rfl <;> omega
    · exact h
  have : NeZero n := ⟨by omega⟩
  have h2p : 2 * p + 1 ≤ n := by
    have : p * 2 ≤ p * d := Nat.mul_le_mul_left p hd
    omega
  rw [rmo_endo_eq_code]
  obtain ⟨o, ho⟩ : ∃ o : Fin n, o.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin n, Q.val = p - 1 := ⟨⟨p - 1, by omega⟩, rfl⟩
  have hconst : ∀ t : Fin n, IsNeuralCodeMap n p (fun _ => t) := by
    intro t j
    by_cases h : (t - j).val < p
    · right; left; funext i; simp [rmo_coord, h]
    · left; funext i; simp [rmo_coord, h]
  have hrot : ∀ t : Fin n, IsNeuralCodeMap n p (fun i => i + t) := by
    intro t j
    right; right; refine ⟨j - t, ?_⟩
    funext i
    simp only
    rw [rmo_coord, rmo_coord, show i + t - j = i - (j - t) by grind]
  have hrefl : ∀ t : Fin n, IsNeuralCodeMap n p (fun i => t - i) := by
    intro t j
    right; right; refine ⟨t - j - Q, ?_⟩
    funext i
    simp only
    rw [rmo_coord, rmo_coord, show i - (t - j - Q) = Q - (t - i - j) by grind]
    have key : ((t - i - j).val < p ↔ (Q - (t - i - j)).val < p) := by
      rw [rmo_vsub Q (t - i - j), hQ]
      have := (t - i - j).isLt
      split_ifs <;> omega
    simp only [key]
  let F : Fin n ⊕ Fin n ⊕ Fin n → NeuralCodeMaps n p := fun s =>
    match s with
    | Sum.inl t => ⟨fun _ => t, hconst t⟩
    | Sum.inr (Sum.inl t) => ⟨fun i => i + t, hrot t⟩
    | Sum.inr (Sum.inr t) => ⟨fun i => t - i, hrefl t⟩
  have ho0 : o ≠ 0 := by
    intro h; rw [h] at ho; simp at ho
  have hoo : o + o ≠ 0 := by
    intro h
    have e := congrArg Fin.val h
    rw [rmo_vadd, ho] at e
    simp at e
    split_ifs at e <;> omega
  have hFinj : Function.Injective F := by
    intro a b h
    have h' := congrArg Subtype.val h
    have e0 := congrFun h' 0
    have e1 := congrFun h' o
    rcases a with t | t | t <;> rcases b with s | s | s <;>
      simp only [F, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e0 e1 ⊢
    all_goals first
      | grind
      | (exfalso; apply ho0; grind)
      | (exfalso; apply hoo; grind)
  have hFsurj : Function.Surjective F := by
    rintro ⟨q, hq⟩
    have hv : ∀ j : Fin n, (∀ i, ¬ (q i - j).val < p) ∨ (∀ i, (q i - j).val < p) ∨
        ∃ k : Fin n, ∀ i, ((q i - j).val < p ↔ (i - k).val < p) := by
      intro j
      rcases hq j with h | h | ⟨k, h⟩
      · left; intro i
        have := congrFun h i
        simp only [rmo_coord, Pi.zero_apply] at this
        intro hc; rw [if_pos hc] at this; exact absurd this (by decide)
      · right; left; intro i
        have := congrFun h i
        simp only [rmo_coord, Pi.one_apply] at this
        by_contra hc; rw [if_neg hc] at this; exact absurd this (by decide)
      · right; right; refine ⟨k, fun i => ?_⟩
        have := congrFun h i
        simp only [rmo_coord] at this
        exact rmo_ite_iff this
    rcases rmo_classify n p d hp hn hd q hv with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨Sum.inl t, Subtype.ext (funext fun i => (ht i).symm)⟩
    · exact ⟨Sum.inr (Sum.inl t), Subtype.ext (funext fun i => (ht i).symm)⟩
    · exact ⟨Sum.inr (Sum.inr t), Subtype.ext (funext fun i => (ht i).symm)⟩
  unfold codeMapCount
  rw [← Nat.card_congr (Equiv.ofBijective F ⟨hFinj, hFsurj⟩)]
  simp [Nat.card_sum]
  omega
