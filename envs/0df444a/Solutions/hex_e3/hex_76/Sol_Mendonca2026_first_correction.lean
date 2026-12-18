-- Prove2me | solution 1 for Mendonca2026.first_correction
-- status  : ACCEPTED   (prove)
-- author  : @frknbls
-- created : 2026-12-17T20:59:16.940304+00:00
-- url     : https://prove2.me/submissions/9f91079b-50d4-4778-af47-34a1bc242c16

import Definitions.hex_81.hex_21.Def_Mendonca2026_Defs

namespace Mendonca2026

/-- Weight (normalized defect): leaf 0, plus = sum, min = q^n + max. -/
def wt (q : ℕ) : (n : ℕ) → Cls q n → ℕ
  | 0, _ => 0
  | n + 1, (Op.plus, s) => (s.1.map (wt q n)).sum
  | n + 1, (Op.min, s) => q ^ n + (s.1.map (wt q n)).sup

theorem val_wt (q : ℕ) (hq : 2 ≤ q) : ∀ (n : ℕ) (c : Cls q n), val q n c + (q - 1) * wt q n c = q ^ n := by
  intro n
  induction n with
  | zero => intro c; simp [val, wt]
  | succ n ih =>
    rintro ⟨op, s⟩
    cases op with
    | plus =>
      have h : s.1.map (fun c => val q n c + (q - 1) * wt q n c) = s.1.map (fun _ => q ^ n) :=
        Multiset.map_congr rfl (fun c _ => ih c)
      rw [Multiset.map_const'] at h
      have h2 := congrArg Multiset.sum h
      rw [Multiset.sum_map_add, Multiset.sum_map_mul_left, Multiset.sum_replicate, s.2] at h2
      simp only [val, wt]
      rw [h2]; simp [pow_succ, mul_comm]
    | min =>
      have hne : s.1.toFinset.Nonempty := by
        rw [Multiset.toFinset_nonempty]
        intro h0
        have := s.2
        rw [h0] at this
        simp at this
        omega
      obtain ⟨c0, hc0, hmin⟩ := s.1.toFinset.exists_min_image (val q n) hne
      rw [Multiset.mem_toFinset] at hc0
      have hinf : (s.1.map (fun c => ((val q n c : ℕ) : WithTop ℕ))).inf = ((val q n c0 : ℕ) : WithTop ℕ) := by
        apply le_antisymm
        · exact Multiset.inf_le (Multiset.mem_map_of_mem _ hc0)
        · refine Multiset.le_inf.2 ?_
          intro b hb
          obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
          exact WithTop.coe_le_coe.2 (hmin c (Multiset.mem_toFinset.2 hc))
      have hsup : (s.1.map (wt q n)).sup = wt q n c0 := by
        apply le_antisymm
        · apply Multiset.sup_le.2
          intro b hb
          obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
          have h1 := ih c
          have h2 := ih c0
          have h3 := hmin c (Multiset.mem_toFinset.2 hc)
          have h4 : (q - 1) * wt q n c ≤ (q - 1) * wt q n c0 := by omega
          exact Nat.le_of_mul_le_mul_left h4 (by omega)
        · exact Multiset.le_sup (Multiset.mem_map_of_mem _ hc0)
      simp only [val, wt]
      rw [hinf, hsup]
      have hu : WithTop.untopD 0 ((val q n c0 : ℕ) : WithTop ℕ) = val q n c0 := rfl
      rw [hu]
      have h0 := ih c0
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h0 ⊢
      rw [pow_succ]
      nlinarith [h0]

theorem wt_plus (q n : ℕ) (s : Sym (Cls q n) q) :
    wt q (n + 1) (Op.plus, s) = (s.1.map (wt q n)).sum := rfl

theorem wt_min (q n : ℕ) (s : Sym (Cls q n) q) :
    wt q (n + 1) (Op.min, s) = q ^ n + (s.1.map (wt q n)).sup := rfl

theorem cons_val {α : Type*} {k : ℕ} (a : α) (s : Sym α k) : (Sym.cons a s).1 = a ::ₘ s.1 :=
  Sym.coe_cons s a

theorem map_val {α β : Type*} {k : ℕ} (f : α → β) (s : Sym α k) : (s.map f).1 = s.1.map f :=
  Sym.coe_map s f

theorem rep_val {α : Type*} (k : ℕ) (a : α) : (Sym.replicate k a).1 = Multiset.replicate k a :=
  Sym.coe_replicate

theorem sup0 {α : Type*} (m : Multiset α) (f : α → ℕ) (h : ∀ x ∈ m, f x = 0) :
    (m.map f).sup = 0 := by
  have : (m.map f).sup ≤ 0 := by
    apply Multiset.sup_le.2
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hb
    exact (h x hx).le
  omega

/-- The unique class of weight zero. -/
def zc (q : ℕ) : (n : ℕ) → Cls q n
  | 0 => ()
  | n + 1 => (Op.plus, Sym.replicate q (zc q n))

theorem zc_succ (q n : ℕ) : zc q (n + 1) = (Op.plus, Sym.replicate q (zc q n)) := rfl

theorem wt_zc (q n : ℕ) : wt q n (zc q n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zc_succ, wt_plus, rep_val, Multiset.map_replicate, ih]
    simp

theorem zc_unique (q : ℕ) (hq : 1 ≤ q) : ∀ (n : ℕ) (c : Cls q n), wt q n c = 0 → c = zc q n := by
  intro n
  induction n with
  | zero => intro c _; rfl
  | succ n ih =>
    rintro ⟨op, s⟩ h
    cases op with
    | plus =>
      rw [wt_plus] at h
      have h1 := Multiset.sum_eq_zero_iff.1 h
      have h2 : ∀ b ∈ s.1, b = zc q n := by
        intro b hb
        exact ih b (h1 _ (Multiset.mem_map_of_mem _ hb))
      have h3 := Multiset.eq_replicate_of_mem h2
      rw [s.2] at h3
      rw [zc_succ]
      congr 1
      exact Sym.ext (by rw [Sym.coe_replicate]; exact h3)
    | min =>
      rw [wt_min] at h
      have : 0 < q ^ n := pow_pos (by omega) n
      omega

/-- Add a zero-weight child, in arity `q + 1`. -/
def io (q : ℕ) : (n : ℕ) → Cls q n → Cls (q + 1) n
  | 0, _ => ()
  | n + 1, (op, s) => (op, Sym.cons (zc (q + 1) n) (s.map (io q n)))

theorem io_succ (q n : ℕ) (op : Op) (s : Sym (Cls q n) q) :
    io q (n + 1) (op, s) = (op, Sym.cons (zc (q + 1) n) (s.map (io q n))) := rfl

theorem io_inj (q : ℕ) : ∀ n, Function.Injective (io q n) := by
  intro n
  induction n with
  | zero => intro a b _; rfl
  | succ n ih =>
    rintro ⟨a, s⟩ ⟨b, t⟩ h
    rw [io_succ, io_succ] at h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj h
    have h3 := (Sym.cons_inj_right _ _ _).1 h2
    have h4 := Sym.map_injective ih _ h3
    rw [h4]

theorem wt_io (q : ℕ) (hq : 2 ≤ q) : ∀ (n : ℕ) (c : Cls q n), wt q n c < q →
    wt (q + 1) n (io q n c) = wt q n c := by
  intro n
  induction n with
  | zero => intro c _; rfl
  | succ n ih =>
    rintro ⟨op, s⟩ h
    cases op with
    | plus =>
      rw [wt_plus] at h
      rw [io_succ, wt_plus, wt_plus, cons_val, map_val, Multiset.map_cons, Multiset.sum_cons,
        wt_zc, zero_add, Multiset.map_map]
      have : s.1.map (wt (q + 1) n ∘ io q n) = s.1.map (wt q n) := by
        apply Multiset.map_congr rfl
        intro c hc
        apply ih c
        exact lt_of_le_of_lt (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hc)) h
      rw [this]
    | min =>
      rw [wt_min] at h
      have hn : n = 0 := by
        by_contra hn
        have : q ≤ q ^ n := Nat.le_self_pow hn q
        omega
      subst hn
      rw [io_succ, wt_min, wt_min, sup0 _ (wt (q + 1) 0) (fun _ _ => rfl),
        sup0 _ (wt q 0) (fun _ _ => rfl)]
      simp

theorem lift_ms {α β : Type*} (f : α → β) (u : α → ℕ) (v : β → ℕ) (m : Multiset β)
    (h : ∀ b ∈ m, ∃ a, f a = b ∧ u a = v b) :
    ∃ m0 : Multiset α, m0.map f = m ∧ m0.map u = m.map v := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons b m ih =>
    obtain ⟨a, ha1, ha2⟩ := h b (Multiset.mem_cons_self b m)
    obtain ⟨m0, h1, h2⟩ := ih (fun c hc => h c (Multiset.mem_cons_of_mem hc))
    exact ⟨a ::ₘ m0, by simp [h1, ha1], by simp [h2, ha2]⟩

theorem io_surj (q : ℕ) (hq : 2 ≤ q) : ∀ (n : ℕ) (c' : Cls (q + 1) n), wt (q + 1) n c' ≤ q →
    ∃ c : Cls q n, io q n c = c' ∧ wt q n c = wt (q + 1) n c' := by
  intro n
  induction n with
  | zero => intro c' _; exact ⟨(), rfl, rfl⟩
  | succ n ih =>
    rintro ⟨op, s'⟩ h
    cases op with
    | plus =>
      rw [wt_plus] at h
      have hz : ∃ b ∈ s'.1, wt (q + 1) n b = 0 := by
        by_contra hne
        push Not at hne
        have h1 : ∀ x ∈ s'.1.map (wt (q + 1) n), 1 ≤ x := by
          intro x hx
          obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
          have := hne b hb
          omega
        have h2 := Multiset.card_nsmul_le_sum h1
        rw [Multiset.card_map, s'.2] at h2
        simp only [smul_eq_mul, mul_one] at h2
        have h3 : q + 1 ≤ (s'.1.map (wt (q + 1) n)).sum := h2
        exact absurd (lt_of_lt_of_le (Nat.lt_succ_of_le h) h3) (lt_irrefl _)
      obtain ⟨b, hb, hb0⟩ := hz
      have hbz : b = zc (q + 1) n := zc_unique (q + 1) (by omega) n b hb0
      subst hbz
      set m := s'.1.erase (zc (q + 1) n) with hm
      have hcons : s'.1 = zc (q + 1) n ::ₘ m := (Multiset.cons_erase hb).symm
      have hcard : Multiset.card m = q := by
        have := s'.2
        rw [hcons, Multiset.card_cons] at this
        omega
      have hsum : (s'.1.map (wt (q + 1) n)).sum = (m.map (wt (q + 1) n)).sum := by
        rw [hcons, Multiset.map_cons, Multiset.sum_cons, wt_zc, zero_add]
      have hchild : ∀ b ∈ m, ∃ a : Cls q n, io q n a = b ∧ wt q n a = wt (q + 1) n b := by
        intro b hb
        apply ih b
        have hb' : b ∈ m := hb
        refine le_trans (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hb')) ?_
        rw [← hsum]; exact h
      obtain ⟨m0, hm0, hm0w⟩ := lift_ms (io q n) (wt q n) (wt (q + 1) n) m hchild
      have hc0 : Multiset.card m0 = q := by
        rw [← Multiset.card_map (io q n) m0, hm0]; exact hcard
      obtain ⟨s0, hs0⟩ : ∃ s0 : Sym (Cls q n) q, s0.1 = m0 := ⟨⟨m0, hc0⟩, rfl⟩
      refine ⟨(Op.plus, s0), ?_, ?_⟩
      · rw [io_succ]
        congr 1
        apply Sym.ext
        rw [Sym.coe_cons, Sym.coe_map]
        show zc (q + 1) n ::ₘ s0.1.map (io q n) = s'.1
        rw [hs0, hm0, hcons]
      · rw [wt_plus, wt_plus, hs0, hm0w, hsum]
    | min =>
      rw [wt_min] at h
      have hn : n = 0 := by
        by_contra hn
        have : q + 1 ≤ (q + 1) ^ n := Nat.le_self_pow hn (q + 1)
        omega
      subst hn
      refine ⟨(Op.min, Sym.replicate q (zc q 0)), ?_, ?_⟩
      · rw [io_succ]
        congr 1
        apply Sym.ext
        have hX := (Sym.cons (zc (q + 1) 0) (Sym.map (io q 0) (Sym.replicate q (zc q 0)))).2
        have e1 : (Sym.cons (zc (q + 1) 0) (Sym.map (io q 0) (Sym.replicate q (zc q 0)))).1 =
            Multiset.replicate (q + 1) (zc (q + 1) 0) :=
          Multiset.eq_replicate.2 ⟨hX, fun _ _ => rfl⟩
        have e2 : s'.1 = Multiset.replicate (q + 1) (zc (q + 1) 0) :=
          Multiset.eq_replicate.2 ⟨s'.2, fun _ _ => rfl⟩
        exact e1.trans e2.symm
      · rw [wt_min, wt_min, sup0 _ (wt (q + 1) 0) (fun _ _ => rfl),
          sup0 _ (wt q 0) (fun _ _ => rfl)]
        simp

theorem A_eq_card (q N j : ℕ) (hq : 2 ≤ q) :
    A q N j = (Finset.univ.filter (fun c : Cls q N => wt q N c = j)).card := by
  unfold A
  congr 1
  apply Finset.filter_congr
  intro c _
  have h := val_wt q hq N c
  have hq1 : 0 < q - 1 := by omega
  constructor
  · intro h2
    have : (q - 1) * wt q N c = (q - 1) * j := by omega
    exact Nat.eq_of_mul_eq_mul_left hq1 this
  · intro h2
    rw [← h2]
    exact h


def cs (q : ℕ) (hq : 1 ≤ q) {α : Type} (a b : α) : Sym α q :=
  ⟨a ::ₘ Multiset.replicate (q - 1) b, by simp; omega⟩

theorem cs_val (q : ℕ) (hq : 1 ≤ q) {α : Type} (a b : α) :
    (cs q hq a b).1 = a ::ₘ Multiset.replicate (q - 1) b := rfl

/-- The special class: a min node of height 2 with all children zero, under a chain of plus nodes. -/
def sp (q : ℕ) (hq : 2 ≤ q) : (m : ℕ) → Cls q (m + 2)
  | 0 => (Op.min, Sym.replicate q (zc q 1))
  | m + 1 => (Op.plus, cs q (by omega) (sp q hq m) (zc q (m + 2)))

theorem wt_sp (q : ℕ) (hq : 2 ≤ q) : ∀ m, wt q (m + 2) (sp q hq m) = q := by
  intro m
  induction m with
  | zero =>
    have h : wt q (0 + 2) (sp q hq 0) = q ^ 1 + ((Sym.replicate q (zc q 1)).1.map (wt q 1)).sup :=
      wt_min q 1 _
    rw [h, sup0 _ (wt q 1) (fun x hx => by
      rw [rep_val] at hx
      rw [Multiset.eq_of_mem_replicate hx]
      exact wt_zc q 1)]
    simp
  | succ m ih =>
    have h : wt q (m + 1 + 2) (sp q hq (m + 1)) =
        ((cs q (by omega) (sp q hq m) (zc q (m + 2))).1.map (wt q (m + 2))).sum :=
      wt_plus q (m + 2) _
    rw [h, cs_val, Multiset.map_cons, Multiset.sum_cons, ih, Multiset.map_replicate, wt_zc]
    simp

theorem io_sp_ge (q : ℕ) (hq : 2 ≤ q) : ∀ m, q + 1 ≤ wt (q + 1) (m + 2) (io q (m + 2) (sp q hq m)) := by
  intro m
  induction m with
  | zero =>
    have h : wt (q + 1) (0 + 2) (io q (0 + 2) (sp q hq 0)) =
        (q + 1) ^ 1 + ((Sym.cons (zc (q + 1) 1) (Sym.map (io q 1) (Sym.replicate q (zc q 1)))).1.map
          (wt (q + 1) 1)).sup := wt_min (q + 1) 1 _
    rw [h, pow_one]
    exact Nat.le_add_right _ _
  | succ m ih =>
    have h : wt (q + 1) (m + 1 + 2) (io q (m + 1 + 2) (sp q hq (m + 1))) =
        ((Sym.cons (zc (q + 1) (m + 2)) (Sym.map (io q (m + 2))
          (cs q (by omega) (sp q hq m) (zc q (m + 2))))).1.map (wt (q + 1) (m + 2))).sum :=
      wt_plus (q + 1) (m + 2) _
    rw [h]
    refine le_trans ih ?_
    have hm : (wt (q + 1) (m + 2) (io q (m + 2) (sp q hq m))) ∈
        ((Sym.cons (zc (q + 1) (m + 2)) (Sym.map (io q (m + 2))
          (cs q (by omega) (sp q hq m) (zc q (m + 2))))).1.map (wt (q + 1) (m + 2))) := by
      rw [cons_val, map_val, cs_val, Multiset.map_cons, Multiset.map_cons]
      apply Multiset.mem_cons_of_mem
      simp
    exact Multiset.le_sum_of_mem hm

theorem wt_le_one (q : ℕ) (hq : 1 ≤ q) (c : Cls q 1) : wt q 1 c ≤ 1 := by
  obtain ⟨op, s⟩ := c
  cases op with
  | plus =>
    have h := wt_plus q 0 s
    have h0 : (s.1.map (wt q 0)).sum = 0 :=
      Multiset.sum_eq_zero (fun x hx => by
        obtain ⟨c, _, rfl⟩ := Multiset.mem_map.1 hx
        rfl)
    rw [h0] at h
    exact le_trans (le_of_eq h) (Nat.zero_le 1)
  | min =>
    have h := wt_min q 0 s
    rw [sup0 _ (wt q 0) (fun _ _ => rfl)] at h
    exact le_trans (le_of_eq h) (by simp)

theorem wt_io_sp (q : ℕ) (hq : 2 ≤ q) : ∀ (m : ℕ) (c : Cls q (m + 2)), wt q (m + 2) c ≤ q →
    c ≠ sp q hq m → wt (q + 1) (m + 2) (io q (m + 2) c) = wt q (m + 2) c := by
  intro m
  induction m with
  | zero =>
    rintro ⟨op, s⟩ h hne
    cases op with
    | plus =>
      have hch : ∀ c ∈ s.1, wt (q + 1) 1 (io q 1 c) = wt q 1 c := by
        intro c _
        apply wt_io q hq 1 c
        exact lt_of_le_of_lt (wt_le_one q (by omega) c) (by omega)
      rw [io_succ, wt_plus, wt_plus, cons_val, map_val, Multiset.map_cons, Multiset.sum_cons,
        wt_zc, zero_add, Multiset.map_map]
      have : s.1.map (wt (q + 1) 1 ∘ io q 1) = s.1.map (wt q 1) :=
        Multiset.map_congr rfl hch
      rw [this]
    | min =>
      exfalso
      apply hne
      have h2 : q ^ 1 + (s.1.map (wt q 1)).sup ≤ q := h
      rw [pow_one] at h2
      have h1 : (s.1.map (wt q 1)).sup = 0 := by omega
      have h2 : ∀ b ∈ s.1, b = zc q 1 := by
        intro b hb
        apply zc_unique q (by omega) 1 b
        have := Multiset.le_sup (Multiset.mem_map_of_mem (wt q 1) hb)
        omega
      have h3 := Multiset.eq_replicate.2 (⟨s.2, h2⟩ : Multiset.card s.1 = q ∧ ∀ b ∈ s.1, b = zc q 1)
      show (Op.min, s) = (Op.min, Sym.replicate q (zc q 1))
      congr 1
      apply Sym.ext
      rw [Sym.coe_replicate]
      exact h3
  | succ m ih =>
    rintro ⟨op, s⟩ h hne
    cases op with
    | min =>
      exfalso
      have h5 : q ^ (m + 2) + (s.1.map (wt q (m + 2))).sup ≤ q := h
      have h1 : q ^ 2 ≤ q ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : q ^ 2 = q * q := sq q
      have h3 : q * 2 ≤ q * q := Nat.mul_le_mul_left q hq
      omega
    | plus =>
      have h5 : (s.1.map (wt q (m + 2))).sum ≤ q := h
      by_cases hex : ∃ c0 ∈ s.1, c0 = sp q hq m
      · exfalso
        apply hne
        obtain ⟨c0, hc0, rfl⟩ := hex
        have hw := wt_sp q hq m
        have hcons : s.1 = sp q hq m ::ₘ s.1.erase (sp q hq m) := (Multiset.cons_erase hc0).symm
        have hsum : (s.1.map (wt q (m + 2))).sum =
            q + ((s.1.erase (sp q hq m)).map (wt q (m + 2))).sum := by
          conv_lhs => rw [hcons]
          rw [Multiset.map_cons, Multiset.sum_cons, hw]
        have hrest : ((s.1.erase (sp q hq m)).map (wt q (m + 2))).sum = 0 := by omega
        have hz : ∀ b ∈ s.1.erase (sp q hq m), b = zc q (m + 2) := by
          intro b hb
          apply zc_unique q (by omega) (m + 2) b
          have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (wt q (m + 2)) hb)
          omega
        have hcard : Multiset.card (s.1.erase (sp q hq m)) = q - 1 := by
          have := s.2
          rw [hcons, Multiset.card_cons] at this
          omega
        have hrep := Multiset.eq_replicate_of_mem hz
        rw [hcard] at hrep
        show (Op.plus, s) = (Op.plus, cs q (by omega) (sp q hq m) (zc q (m + 2)))
        congr 1
        apply Sym.ext
        rw [hrep] at hcons
        exact hcons
      · have hch : ∀ c ∈ s.1, wt (q + 1) (m + 2) (io q (m + 2) c) = wt q (m + 2) c := by
          intro c hc
          exact ih c (le_trans (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hc)) h5)
            (fun hc' => hex ⟨c, hc, hc'⟩)
        rw [io_succ, wt_plus, wt_plus, cons_val, map_val, Multiset.map_cons, Multiset.sum_cons,
          wt_zc, zero_add, Multiset.map_map]
        have : s.1.map (wt (q + 1) (m + 2) ∘ io q (m + 2)) = s.1.map (wt q (m + 2)) :=
          Multiset.map_congr rfl hch
        rw [this]

theorem first_aux (q m : ℕ) (hq : 2 ≤ q) : A q (m + 2) q = A (q + 1) (m + 2) q + 1 := by
  rw [A_eq_card q (m + 2) q hq, A_eq_card (q + 1) (m + 2) q (by omega)]
  have h1 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun c : Cls q (m + 2) => wt q (m + 2) c = q))
    (fun c => wt (q + 1) (m + 2) (io q (m + 2) c) = q)
  have h2 : (Finset.univ.filter (fun c : Cls q (m + 2) => wt q (m + 2) c = q)).filter
      (fun c => ¬ wt (q + 1) (m + 2) (io q (m + 2) c) = q) = {sp q hq m} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h3, h4⟩
      by_contra hne
      exact h4 (by rw [wt_io_sp q hq m c (le_of_eq h3) hne]; exact h3)
    · rintro rfl
      refine ⟨wt_sp q hq m, ?_⟩
      have := io_sp_ge q hq m
      omega
  have h3 : ((Finset.univ.filter (fun c : Cls q (m + 2) => wt q (m + 2) c = q)).filter
      (fun c => wt (q + 1) (m + 2) (io q (m + 2) c) = q)).card =
      (Finset.univ.filter (fun c : Cls (q + 1) (m + 2) => wt (q + 1) (m + 2) c = q)).card := by
    apply Finset.card_bij (fun c _ => io q (m + 2) c)
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact hc.2
    · intro a _ b _ h
      exact io_inj q (m + 2) h
    · intro c' hc'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
      obtain ⟨c, h5, h6⟩ := io_surj q hq (m + 2) c' (by omega)
      refine ⟨c, ?_, h5⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rw [h6, hc'], ?_⟩
      rw [h5, hc']
  rw [h2, Finset.card_singleton] at h1
  omega

theorem first_correction (q N : ℕ) (hq : 2 ≤ q) (hN : 2 ≤ N) :
    A q N q = A (q + 1) N q + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  exact first_aux q m hq

theorem _root_.solution (q N : ℕ) (hq : 2 ≤ q) (hN : 2 ≤ N) : A q N q = A (q + 1) N q + 1 := by
  apply @Mendonca2026.first_correction <;> assumption

end Mendonca2026
