-- Prove2me | solution 1 for HousingImprove.preprocess_spec
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T17:17:57.830751+00:00
-- url     : https://prove2.me/submissions/85bfc256-7443-4932-9030-e7faed98a1a7

import Mathlib
import Definitions.hex_4d.hex_f2.Def_HousingImprove_ttcProg

open HousingImprove

namespace PreprocessProof

lemma run_pure {α : Type} (a : α) (c : ℕ) : (pure a : Prog α).run c = (a, c) := rfl
lemma run_bind {α β : Type} (p : Prog α) (f : α → Prog β) (c : ℕ) :
    (p >>= f).run c = (f (p.run c).1).run (p.run c).2 := rfl
lemma run_tick (k c : ℕ) : (tick k).run c = ((), c + k) := rfl
lemma run_opn {α : Type} (k : ℕ) (a : α) (c : ℕ) : (opn k a).run c = (a, c + k) := rfl
lemma run_alloc {α : Type} (k : ℕ) (v : α) (c : ℕ) :
    (alloc k v).run c = (Array.replicate k v, c + k) := rfl
lemma run_rd {α : Type} (A : Array α) (i : ℕ) (d : α) (c : ℕ) :
    (rd A i d).run c = (A.getD i d, c + 1) := rfl
lemma run_wr {α : Type} (A : Array α) (i : ℕ) (v : α) (c : ℕ) :
    (wr A i v).run c = (A.setIfInBounds i v, c + 1) := rfl
lemma run_pushAt {α : Type} (A : Array (Array α)) (i : ℕ) (v : α) (c : ℕ) :
    (pushAt A i v).run c = (A.modify i (·.push v), c + 1) := rfl

lemma forL_ind_aux {α β : Type} (l : List α) (f : β → α → Prog β)
    (P : List α → List α → β → ℕ → Prop)
    (hstep : ∀ pre a suf b c, pre ++ a :: suf = l → P pre (a :: suf) b c →
      P (pre ++ [a]) suf ((f b a).run (c + 1)).1 ((f b a).run (c + 1)).2) :
    ∀ suf pre b c, pre ++ suf = l → P pre suf b c →
      P l [] ((forL suf b f).run c).1 ((forL suf b f).run c).2
  | [], pre, b, c, hpre, hP => by
    simp only [List.append_nil] at hpre; subst hpre; exact hP
  | a :: suf, pre, b, c, hpre, hP => by
    have h1 := hstep pre a suf b c hpre hP
    have hpre' : (pre ++ [a]) ++ suf = l := by simp [List.append_assoc, hpre]
    have hrun : (forL (a :: suf) b f).run c =
        (forL suf ((f b a).run (c + 1)).1 f).run ((f b a).run (c + 1)).2 := rfl
    rw [hrun]
    exact forL_ind_aux l f P hstep suf (pre ++ [a]) _ _ hpre' h1

lemma forL_ind {α β : Type} (l : List α) (b : β) (c : ℕ) (f : β → α → Prog β)
    (P : List α → List α → β → ℕ → Prop)
    (h0 : P [] l b c)
    (hstep : ∀ pre a suf b c, pre ++ a :: suf = l → P pre (a :: suf) b c →
      P (pre ++ [a]) suf ((f b a).run (c + 1)).1 ((f b a).run (c + 1)).2) :
    P l [] ((forL l b f).run c).1 ((forL l b f).run c).2 :=
  forL_ind_aux l f P hstep l [] b c rfl h0

lemma forL_shift {α β : Type} (l : List α) (f : β → α → Prog β)
    (hf : ∀ b a c, (f b a).run c = (((f b a).run 0).1, c + ((f b a).run 0).2)) :
    ∀ b c, (forL l b f).run c = (((forL l b f).run 0).1, c + ((forL l b f).run 0).2) := by
  induction l with
  | nil => intro b c; simp only [forL, run_pure, Nat.add_zero]
  | cons a suf ih =>
    intro b c
    have h1 : (forL (a :: suf) b f).run c =
        (forL suf ((f b a).run (c + 1)).1 f).run ((f b a).run (c + 1)).2 := rfl
    have h0 : (forL (a :: suf) b f).run 0 =
        (forL suf ((f b a).run 1).1 f).run ((f b a).run 1).2 := rfl
    rw [h1, h0, hf b a (c + 1), hf b a 1]
    simp only [Nat.add_comm 1 _]
    rw [ih _ (c + 1 + ((f b a).run 0).2), ih _ (((f b a).run 0).2 + 1)]
    congr 1; omega

lemma lengthP_run {α : Type} (l : List α) (c : ℕ) :
    (lengthP l).run c = (l.length, c + 2 * l.length) := by
  have h := forL_ind l 0 c (fun k _ => opn 1 (k + 1))
    (fun pre _ k c' => k = pre.length ∧ c' = c + 2 * pre.length)
    ⟨rfl, by simp⟩
    (fun pre a suf k c1 _ ⟨hk, hc1⟩ => by
      simp only [run_opn, List.length_append, List.length_singleton]
      exact ⟨by omega, by omega⟩)
  exact Prod.ext h.1 h.2

lemma preprocess_shift {n : ℕ} (I : HassePres n) (c : ℕ) :
    ((preprocess I).run c).1 = ((preprocess I).run 0).1 := by
  have hL1 : ∀ b c', (forL (List.finRange n) b fun (off, m) a => do
      let len ← lengthP (I.verts a)
      let m' ← opn 1 (m + len)
      let off ← wr off (a.val + 1) m'
      pure (off, m')).run c' =
      (((forL (List.finRange n) b fun (off, m) a => do
        let len ← lengthP (I.verts a)
        let m' ← opn 1 (m + len)
        let off ← wr off (a.val + 1) m'
        pure (off, m')).run 0).1,
       c' + ((forL (List.finRange n) b fun (off, m) a => do
        let len ← lengthP (I.verts a)
        let m' ← opn 1 (m + len)
        let off ← wr off (a.val + 1) m'
        pure (off, m')).run 0).2) :=
    forL_shift _ _ fun (off, m) a c1 => by
      simp only [run_bind, lengthP_run, run_opn, run_wr, run_pure]
      congr 1; omega
  have hL2 : ∀ off b c', (forL (List.finRange n) b fun (pos, gid, own, upF, dnF) a => do
      let o ← rd off a.val 0
      let (pos, gid, own, _) ← forL (I.verts a) (pos, gid, own, 0) fun (pos, gid, own, i) b => do
        let pos ← wr pos b.val i
        let gid ← wr gid (o + i) b.val
        let own ← wr own (o + i) a.val
        opn 1 (pos, gid, own, i + 1)
      let (upF, dnF, _) ← forL (I.verts a) (upF, dnF, 0) fun (upF, dnF, i) b => do
        let (upF, dnF) ← forL (I.up a b) (upF, dnF) fun (upF, dnF) c => do
          let j ← rd pos c.val 0
          let upF ← pushAt upF (o + i) (o + j)
          let dnF ← pushAt dnF (o + j) (o + i)
          pure (upF, dnF)
        opn 1 (upF, dnF, i + 1)
      pure (pos, gid, own, upF, dnF)).run c' =
      (((forL (List.finRange n) b fun (pos, gid, own, upF, dnF) a => do
        let o ← rd off a.val 0
        let (pos, gid, own, _) ← forL (I.verts a) (pos, gid, own, 0) fun (pos, gid, own, i) b => do
          let pos ← wr pos b.val i
          let gid ← wr gid (o + i) b.val
          let own ← wr own (o + i) a.val
          opn 1 (pos, gid, own, i + 1)
        let (upF, dnF, _) ← forL (I.verts a) (upF, dnF, 0) fun (upF, dnF, i) b => do
          let (upF, dnF) ← forL (I.up a b) (upF, dnF) fun (upF, dnF) c => do
            let j ← rd pos c.val 0
            let upF ← pushAt upF (o + i) (o + j)
            let dnF ← pushAt dnF (o + j) (o + i)
            pure (upF, dnF)
          opn 1 (upF, dnF, i + 1)
        pure (pos, gid, own, upF, dnF)).run 0).1,
       c' + ((forL (List.finRange n) b fun (pos, gid, own, upF, dnF) a => do
        let o ← rd off a.val 0
        let (pos, gid, own, _) ← forL (I.verts a) (pos, gid, own, 0) fun (pos, gid, own, i) b => do
          let pos ← wr pos b.val i
          let gid ← wr gid (o + i) b.val
          let own ← wr own (o + i) a.val
          opn 1 (pos, gid, own, i + 1)
        let (upF, dnF, _) ← forL (I.verts a) (upF, dnF, 0) fun (upF, dnF, i) b => do
          let (upF, dnF) ← forL (I.up a b) (upF, dnF) fun (upF, dnF) c => do
            let j ← rd pos c.val 0
            let upF ← pushAt upF (o + i) (o + j)
            let dnF ← pushAt dnF (o + j) (o + i)
            pure (upF, dnF)
          opn 1 (upF, dnF, i + 1)
        pure (pos, gid, own, upF, dnF)).run 0).2) := by
    intro off
    refine forL_shift _ _ fun (pos, gid, own, upF, dnF) a c1 => ?_
    have h2a := forL_shift (I.verts a) (fun (pos, gid, own, i) (b : Fin n) => do
      let pos ← wr pos b.val i
      let gid ← wr gid (off.getD a.val 0 + i) b.val
      let own ← wr own (off.getD a.val 0 + i) a.val
      opn 1 (pos, gid, own, i + 1)) (fun (pos, gid, own, i) b c2 => by
      simp only [run_bind, run_wr, run_opn])
    have h2b : ∀ pos', ∀ b0 c2, (forL (I.verts a) b0 fun (upF, dnF, i) b => do
        let (upF, dnF) ← forL (I.up a b) (upF, dnF) fun (upF, dnF) c => do
          let j ← rd pos' c.val 0
          let upF ← pushAt upF (off.getD a.val 0 + i) (off.getD a.val 0 + j)
          let dnF ← pushAt dnF (off.getD a.val 0 + j) (off.getD a.val 0 + i)
          pure (upF, dnF)
        opn 1 (upF, dnF, i + 1)).run c2 =
        (((forL (I.verts a) b0 fun (upF, dnF, i) b => do
          let (upF, dnF) ← forL (I.up a b) (upF, dnF) fun (upF, dnF) c => do
            let j ← rd pos' c.val 0
            let upF ← pushAt upF (off.getD a.val 0 + i) (off.getD a.val 0 + j)
            let dnF ← pushAt dnF (off.getD a.val 0 + j) (off.getD a.val 0 + i)
            pure (upF, dnF)
          opn 1 (upF, dnF, i + 1)).run 0).1,
         c2 + ((forL (I.verts a) b0 fun (upF, dnF, i) b => do
          let (upF, dnF) ← forL (I.up a b) (upF, dnF) fun (upF, dnF) c => do
            let j ← rd pos' c.val 0
            let upF ← pushAt upF (off.getD a.val 0 + i) (off.getD a.val 0 + j)
            let dnF ← pushAt dnF (off.getD a.val 0 + j) (off.getD a.val 0 + i)
            pure (upF, dnF)
          opn 1 (upF, dnF, i + 1)).run 0).2) := by
      intro pos'
      refine forL_shift _ _ fun (upF, dnF, i) b c3 => ?_
      have hinner := forL_shift (I.up a b) (fun (upF, dnF) (c : Fin n) => do
        let j ← rd pos' c.val 0
        let upF ← pushAt upF (off.getD a.val 0 + i) (off.getD a.val 0 + j)
        let dnF ← pushAt dnF (off.getD a.val 0 + j) (off.getD a.val 0 + i)
        pure (upF, dnF)) (fun (upF, dnF) c c4 => by
        simp only [run_bind, run_rd, run_pushAt, run_pure])
      simp only [run_bind, run_opn]
      rw [hinner (upF, dnF) c3, hinner (upF, dnF) 0]
      simp only [Nat.add_zero]
      exact Prod.ext rfl (by omega)
    simp only [run_bind, run_rd, run_pure]
    rw [h2a (pos, gid, own, 0) (c1 + 1), h2a (pos, gid, own, 0) (0 + 1)]
    dsimp only
    rw [h2b _ (upF, dnF, 0) (c1 + 1 + _), h2b _ (upF, dnF, 0) (0 + 1 + _)]
    exact Prod.ext rfl (by omega)
  simp only [preprocess, run_bind, run_alloc, run_pure]
  rw [hL1 (Array.replicate (n + 1) 0, 0) (c + (n + 1)),
      hL1 (Array.replicate (n + 1) 0, 0) (0 + (n + 1))]
  dsimp only
  set r1 := (forL (List.finRange n) (Array.replicate (n + 1) 0, 0) fun (off, m) a => do
    let len ← lengthP (I.verts a)
    let m' ← opn 1 (m + len)
    let off ← wr off (a.val + 1) m'
    pure (off, m')).run 0
  set st0 := (Array.replicate n 0, Array.replicate r1.1.2 0, Array.replicate r1.1.2 0,
    Array.replicate r1.1.2 (#[] : Array ℕ), Array.replicate r1.1.2 (#[] : Array ℕ))
  rw [hL2 r1.1.1 st0 (c + (n + 1) + r1.2 + n + r1.1.2 + r1.1.2 + r1.1.2 + r1.1.2),
      hL2 r1.1.1 st0 (0 + (n + 1) + r1.2 + n + r1.1.2 + r1.1.2 + r1.1.2 + r1.1.2)]

lemma getD_replicate {α : Type} (k : ℕ) (v d : α) (i : ℕ) :
    (Array.replicate k v).getD i d = if i < k then v else d := by
  simp [Array.getD]

lemma getD_setIfInBounds {α : Type} (A : Array α) (i j : ℕ) (v d : α) :
    (A.setIfInBounds i v).getD j d = if j = i ∧ i < A.size then v else A.getD j d := by
  by_cases hi : i < A.size
  · by_cases hji : j = i
    · subst hji; simp [Array.getD, hi]
    · by_cases hj : j < A.size <;> simp [Array.getD, hi, hj, hji, Ne.symm hji]
  · simp [Array.getD, hi, Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt hi)]

lemma getD_modify {α : Type} (A : Array α) (i j : ℕ) (f : α → α) (d : α) :
    (A.modify i f).getD j d = if j = i ∧ i < A.size then f (A.getD i d) else A.getD j d := by
  by_cases hi : i < A.size
  · by_cases hji : j = i
    · subst hji; simp [Array.getD, hi, Array.getElem_modify_self]
    · by_cases hj : j < A.size <;> simp [Array.getD, hi, hj, hji, Array.getElem_modify_of_ne (Ne.symm hji)]
  · by_cases hj : j < A.size
    · have hne : i ≠ j := by omega
      simp [Array.getD, hi, hj, Array.getElem_modify_of_ne hne]
    · simp [Array.getD, hi, hj]

lemma finRange_split_val {n : ℕ} {pre suf : List (Fin n)} {a : Fin n}
    (h : pre ++ a :: suf = List.finRange n) : a.val = pre.length := by
  have hlen : pre.length < n := by
    have := congrArg List.length h; simp [List.length_finRange] at this; omega
  have h1 : (pre ++ a :: suf)[pre.length]'(by simp) = a := by simp
  have h2 : (List.finRange n)[pre.length]'(by simp [hlen]) = ⟨pre.length, hlen⟩ := by simp
  have heq : (pre ++ a :: suf)[pre.length]'(by simp) = (List.finRange n)[pre.length]'(by simp [hlen]) := by
    congr 1
  rw [h1, h2] at heq
  exact congrArg Fin.val heq

lemma finRange_split_lt {n : ℕ} {pre suf : List (Fin n)} {a : Fin n}
    (h : pre ++ a :: suf = List.finRange n) {x : Fin n} (hx : x ∈ pre) : x.val < a.val := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have hlen : pre.length < n := by
    have := congrArg List.length h; simp [List.length_finRange] at this; omega
  have h1 : (pre ++ a :: suf)[k]'(by simp; omega) = pre[k] := List.getElem_append_left hk
  have h2 : (List.finRange n)[k]'(by simp; omega) = ⟨k, by omega⟩ := by simp
  have heq : (pre ++ a :: suf)[k]'(by simp; omega) = (List.finRange n)[k]'(by simp; omega) := by
    congr 1
  rw [h1, h2] at heq
  have ha := finRange_split_val h
  have : pre[k].val = k := congrArg Fin.val heq
  omega

lemma sum_fin_modify_push {M : ℕ} (A : Array (Array ℕ)) (hsz : A.size = M)
    (v : ℕ) (hv : v < M) (x : ℕ) :
    ∑ u : Fin M, ((A.modify v (·.push x)).getD u.val #[]).size =
    (∑ u : Fin M, (A.getD u.val #[]).size) + 1 := by
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun u : Fin M => ((A.modify v (·.push x)).getD u.val #[]).size) (Finset.mem_univ ⟨v, hv⟩)
  have hsplit2 := Finset.add_sum_erase Finset.univ
    (fun u : Fin M => (A.getD u.val #[]).size) (Finset.mem_univ ⟨v, hv⟩)
  rw [← hsplit, ← hsplit2]
  have hrest : ∑ u ∈ (Finset.univ : Finset (Fin M)).erase ⟨v, hv⟩,
        ((A.modify v (·.push x)).getD u.val #[]).size =
      ∑ u ∈ (Finset.univ : Finset (Fin M)).erase ⟨v, hv⟩, (A.getD u.val #[]).size := by
    apply Finset.sum_congr rfl
    intro u hu
    have hne : u.val ≠ v := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
    rw [getD_modify]; simp [hne]
  rw [hrest, getD_modify]
  simp only [true_and, hsz, hv, ↓reduceIte, Array.size_push]
  omega

private lemma cost_arith {c c1 c2 n M E S : ℕ}
    (hc1 : c1 = c + (n + 1) + 3 * n + 2 * M)
    (hc2 : c2 = (c1 + n + M + M + M + M) + 2 * n + 7 * M + 4 * E)
    (hnM : n ≤ M) (hME : M + E = S) : c2 ≤ c + 20 * S + 1 := by
  omega

private def preBody1 {n : ℕ} (I : HassePres n) (om : Array ℕ × ℕ) (a : Fin n) : Prog (Array ℕ × ℕ) := do
  let len ← lengthP (I.verts a)
  let m' ← opn 1 (om.2 + len)
  let off ← wr om.1 (a.val + 1) m'
  pure (off, m')

private lemma preLoop1_spec {n : ℕ} (H : Market (Fin n)) (I : HassePres n) (c : ℕ) (hI : Represents I H) :
    let c1_start := c + (n + 1)
    let res1 := (forL (List.finRange n) (Array.replicate (n + 1) 0, 0) (preBody1 I)).run c1_start
    let off := res1.1.1
    let M := res1.1.2
    off.size = n + 1 ∧
    off.getD 0 0 = 0 ∧
    off.getD n 0 = M ∧
    M = ∑ a : Fin n, (I.verts a).length ∧
    res1.2 = c1_start + 3 * n + 2 * M ∧
    (∀ a : Fin n, off.getD (a.val + 1) 0 = off.getD a.val 0 + (I.verts a).length) ∧
    (∀ i j, i ≤ j → j ≤ n → off.getD i 0 ≤ off.getD j 0) ∧
    n ≤ M := by
  let c1_start := c + (n + 1)
  have hL1 := forL_ind (List.finRange n) (Array.replicate (n + 1) 0, 0) c1_start (preBody1 I)
    (fun pre _ st c' =>
      st.1.size = n + 1 ∧
      st.1.getD 0 0 = 0 ∧
      st.1.getD pre.length 0 = st.2 ∧
      st.2 = (pre.map fun a => (I.verts a).length).sum ∧
      c' = c1_start + 3 * pre.length + 2 * st.2 ∧
      (∀ (k : ℕ) (hk : k < pre.length),
        ∃ hk' : k < n, st.1.getD (k + 1) 0 = st.1.getD k 0 + (I.verts ⟨k, hk'⟩).length))
    (⟨by simp, by simp [getD_replicate], by simp [getD_replicate], rfl, by simp,
      fun _ hk => by simp at hk⟩)
    (fun pre a suf st c1 hpre ⟨hsz, h0, hcur, hsum, hc1, hsteps⟩ => by
      have ha_val := finRange_split_val hpre
      have hbody : (preBody1 I st a).run (c1 + 1) =
          ((st.1.setIfInBounds (a.val + 1) (st.2 + (I.verts a).length),
            st.2 + (I.verts a).length), c1 + 1 + 2 * (I.verts a).length + 2) := by
        simp only [preBody1, run_bind, lengthP_run, run_opn, run_wr, run_pure]
      rw [hbody]
      refine ⟨by simp [hsz], ?_, ?_, ?_, ?_, ?_⟩
      · rw [getD_setIfInBounds]; simp [h0]
      · simp only [List.length_append, List.length_singleton]
        rw [← ha_val, getD_setIfInBounds]
        have : a.val + 1 < st.1.size := by omega
        simp [this]
      · simp [hsum]
      · simp only [List.length_append, List.length_singleton]; omega
      · intro k hk
        simp only [List.length_append, List.length_singleton] at hk
        by_cases hkeq : k = pre.length
        · subst hkeq
          have hklt : pre.length < n := by omega
          refine ⟨hklt, ?_⟩
          have hfin : (⟨pre.length, hklt⟩ : Fin n) = a := Fin.ext ha_val.symm
          rw [hfin, getD_setIfInBounds, getD_setIfInBounds]
          have h1 : a.val + 1 < st.1.size := by omega
          have h2 : pre.length ≠ a.val + 1 := by omega
          have h3 : pre.length + 1 = a.val + 1 := by omega
          simp only [h1, h2, h3, and_true, false_and, ↓reduceIte, hcur]
        · have hklt : k < pre.length := by omega
          obtain ⟨hk', hsk⟩ := hsteps k hklt
          refine ⟨hk', ?_⟩
          rw [getD_setIfInBounds, getD_setIfInBounds]
          have h1 : k + 1 ≠ a.val + 1 := by omega
          have h2 : k ≠ a.val + 1 := by omega
          simp only [h1, h2, false_and, ↓reduceIte, hsk])
  set res1 := (forL (List.finRange n) (Array.replicate (n + 1) 0, 0) (preBody1 I)).run c1_start
  set off := res1.1.1
  set M := res1.1.2
  have hoff_sz : off.size = n + 1 := hL1.1
  have hoff_0 : off.getD 0 0 = 0 := hL1.2.1
  have hoff_end : off.getD n 0 = M := by
    have := hL1.2.2.1; rw [List.length_finRange] at this; exact this
  have hM_sum : M = ∑ a : Fin n, (I.verts a).length := by
    have := hL1.2.2.2.1; rw [Fin.sum_univ_def]; exact this
  have hc1_eq : res1.2 = c1_start + 3 * n + 2 * M := by
    have := hL1.2.2.2.2.1; rw [List.length_finRange] at this; exact this
  have hoff_step : ∀ a : Fin n, off.getD (a.val + 1) 0 = off.getD a.val 0 + (I.verts a).length := by
    intro a
    obtain ⟨_, h⟩ := hL1.2.2.2.2.2 a.val (by rw [List.length_finRange]; exact a.isLt)
    exact h
  have hoff_mono : ∀ i j, i ≤ j → j ≤ n → off.getD i 0 ≤ off.getD j 0 := by
    intro i j hij hjn
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      rw [hi0]
    | succ j ih =>
      by_cases h : i ≤ j
      · have h1 := ih h (by omega)
        have h2 := hoff_step ⟨j, by omega⟩
        simp only [Fin.val_mk] at h2
        omega
      · have hij' : i = j + 1 := by omega
        rw [hij']
  have hn_le_M : n ≤ M := by
    rw [hM_sum]
    calc n = ∑ _a : Fin n, 1 := by simp
      _ ≤ ∑ a : Fin n, (I.verts a).length := Finset.sum_le_sum fun a _ =>
          List.length_pos_of_mem (((hI a).2.1 a).mpr ((H.isStrictOrder a).irrefl a))
  exact ⟨hoff_sz, hoff_0, hoff_end, hM_sum, hc1_eq, hoff_step, hoff_mono, hn_le_M⟩

private def preBody2a {n : ℕ} (a : Fin n) (o : ℕ)
    (s : Array ℕ × Array ℕ × Array ℕ × ℕ) (b : Fin n) : Prog (Array ℕ × Array ℕ × Array ℕ × ℕ) := do
  let pos ← wr s.1 b.val s.2.2.2
  let gid ← wr s.2.1 (o + s.2.2.2) b.val
  let own ← wr s.2.2.1 (o + s.2.2.2) a.val
  opn 1 (pos, gid, own, s.2.2.2 + 1)

private lemma preLoop2a_spec {n : ℕ} {H : Market (Fin n)} {I : HassePres n} (hI : Represents I H)
    (a : Fin n) (M o c_it : ℕ) (ho_end : o + (I.verts a).length ≤ M)
    (pos0 gid0 own0 : Array ℕ) (hpos_sz : pos0.size = n) (hgid_sz : gid0.size = M) (hown_sz : own0.size = M) :
    let res2a := (forL (I.verts a) (pos0, gid0, own0, 0) (preBody2a a o)).run (c_it + 2)
    res2a.1.1.size = n ∧ res2a.1.2.1.size = M ∧ res2a.1.2.2.1.size = M ∧
    res2a.2 = c_it + 2 + 5 * (I.verts a).length ∧
    (∀ (k : ℕ) (hk : k < (I.verts a).length),
      res2a.1.1.getD ((I.verts a)[k]).val 0 = k ∧
      res2a.1.2.1.getD (o + k) 0 = ((I.verts a)[k]).val ∧
      res2a.1.2.2.1.getD (o + k) 0 = a.val) ∧
    (∀ v < o, res2a.1.2.1.getD v 0 = gid0.getD v 0 ∧ res2a.1.2.2.1.getD v 0 = own0.getD v 0) := by
  have h2a := forL_ind (I.verts a) (pos0, gid0, own0, 0) (c_it + 2) (preBody2a a o)
    (fun p1 _ s1 c1 =>
      s1.1.size = n ∧ s1.2.1.size = M ∧ s1.2.2.1.size = M ∧ s1.2.2.2 = p1.length ∧
      c1 = c_it + 2 + 5 * p1.length ∧
      (∀ (k : ℕ) (hk : k < p1.length),
        s1.1.getD (p1[k]).val 0 = k ∧
        s1.2.1.getD (o + k) 0 = (p1[k]).val ∧
        s1.2.2.1.getD (o + k) 0 = a.val) ∧
      (∀ v < o, s1.2.1.getD v 0 = gid0.getD v 0 ∧ s1.2.2.1.getD v 0 = own0.getD v 0))
    (⟨hpos_sz, hgid_sz, hown_sz, rfl, by simp, fun _ hk => by simp at hk, fun _ _ => ⟨rfl, rfl⟩⟩)
    (fun p1 b _ s1 c_s hp1 ⟨hps, hgs, hos, hi, hcs, hfilled, hold⟩ => by
      have hstep : (preBody2a a o s1 b).run (c_s + 1) =
          ((s1.1.setIfInBounds b.val p1.length,
            s1.2.1.setIfInBounds (o + p1.length) b.val,
            s1.2.2.1.setIfInBounds (o + p1.length) a.val, p1.length + 1), c_s + 5) := by
        simp only [preBody2a, run_bind, run_wr, run_opn, hi]
      rw [hstep]
      have hplen_lt : p1.length < (I.verts a).length := by
        have := congrArg List.length hp1; simp at this; omega
      have hov_lt : o + p1.length < M := by omega
      have hb_not_p1 : b ∉ p1 := by
        have hnd := (hI a).1; rw [← hp1] at hnd
        intro hm; exact (List.nodup_append.mp hnd).2.2 b hm b (List.mem_cons_self ..) rfl
      refine ⟨by simp [hps], by simp [hgs], by simp [hos], by simp, by simp; omega, ?_, ?_⟩
      · intro k hk
        simp only [List.length_append, List.length_singleton] at hk
        by_cases hkeq : k = p1.length
        · subst hkeq
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
          rw [getD_setIfInBounds, getD_setIfInBounds, getD_setIfInBounds]
          simp only [hps, hgs, hos, b.isLt, hov_lt, and_self, ↓reduceIte, and_self]
        · have hklt : k < p1.length := by omega
          simp only [List.getElem_append_left hklt]
          have hne_b : (p1[k]).val ≠ b.val := fun h =>
            hb_not_p1 (Fin.ext h ▸ List.getElem_mem hklt)
          have ⟨hf1, hf2, hf3⟩ := hfilled k hklt
          rw [getD_setIfInBounds, getD_setIfInBounds, getD_setIfInBounds]
          have hne_o : o + k ≠ o + p1.length := by omega
          simp only [hne_b, hne_o, false_and, ↓reduceIte]
          exact ⟨hf1, hf2, hf3⟩
      · intro v hv
        rw [getD_setIfInBounds, getD_setIfInBounds]
        have hne : v ≠ o + p1.length := by omega
        simp only [hne, false_and, ↓reduceIte]
        exact hold v hv)
  obtain ⟨h1, h2, h3, _, h4, h5, h6⟩ := h2a
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private def preBody2b {n : ℕ} (I : HassePres n) (a : Fin n) (o : ℕ) (pos : Array ℕ)
    (s : Array (Array ℕ) × Array (Array ℕ) × ℕ) (b : Fin n) :
    Prog (Array (Array ℕ) × Array (Array ℕ) × ℕ) := do
  let (upF, dnF) ← forL (I.up a b) (s.1, s.2.1) fun (upF, dnF) c => do
    let j ← rd pos c.val 0
    let upF ← pushAt upF (o + s.2.2) (o + j)
    let dnF ← pushAt dnF (o + j) (o + s.2.2)
    pure (upF, dnF)
  opn 1 (upF, dnF, s.2.2 + 1)

private lemma preLoop2b_spec {n : ℕ} {H : Market (Fin n)} {I : HassePres n} (hI : Represents I H)
    (a : Fin n) (M o c_start ePrev : ℕ) (ho_end : o + (I.verts a).length ≤ M)
    (pos : Array ℕ) (hpos_spec : ∀ (k : ℕ) (hk : k < (I.verts a).length), pos.getD ((I.verts a)[k]).val 0 = k)
    (up0 dn0 : Array (Array ℕ)) (hup_sz : up0.size = M) (hdn_sz : dn0.size = M)
    (hsum_up : (∑ v : Fin M, (up0.getD v.val #[]).size) = ePrev)
    (hsum_dn : (∑ v : Fin M, (dn0.getD v.val #[]).size) = ePrev)
    (hzero : ∀ i < (I.verts a).length, up0.getD (o + i) #[] = #[] ∧ dn0.getD (o + i) #[] = #[]) :
    let res2b := (forL (I.verts a) (up0, dn0, 0) (preBody2b I a o pos)).run c_start
    let eA := ((I.verts a).map fun b => (I.up a b).length).sum
    res2b.1.1.size = M ∧ res2b.1.2.1.size = M ∧
    res2b.2 = c_start + 2 * (I.verts a).length + 4 * eA ∧
    (∑ v : Fin M, (res2b.1.1.getD v.val #[]).size) = ePrev + eA ∧
    (∑ v : Fin M, (res2b.1.2.1.getD v.val #[]).size) = ePrev + eA ∧
    (∀ v, (v < o ∨ o + (I.verts a).length ≤ v) →
      res2b.1.1.getD v #[] = up0.getD v #[] ∧ res2b.1.2.1.getD v #[] = dn0.getD v #[]) ∧
    (∀ (i : ℕ) (hi : i < (I.verts a).length),
      (res2b.1.1.getD (o + i) #[]).toList.Nodup ∧
      (∀ w, w ∈ (res2b.1.1.getD (o + i) #[]).toList ↔
        ∃ (j : ℕ) (hj : j < (I.verts a).length),
          w = o + j ∧ (I.verts a)[j] ∈ I.up a (I.verts a)[i])) ∧
    (∀ (j : ℕ) (hj : j < (I.verts a).length),
      (res2b.1.2.1.getD (o + j) #[]).toList.Nodup ∧
      (∀ w, w ∈ (res2b.1.2.1.getD (o + j) #[]).toList ↔
        ∃ (i : ℕ) (hi : i < (I.verts a).length),
          w = o + i ∧ (I.verts a)[j] ∈ I.up a (I.verts a)[i])) := by
  have h2b := forL_ind (I.verts a) (up0, dn0, 0) c_start (preBody2b I a o pos)
    (fun p1 _ s2 c2 =>
      let e1 := (p1.map fun b => (I.up a b).length).sum
      s2.1.size = M ∧ s2.2.1.size = M ∧ s2.2.2 = p1.length ∧
      c2 = c_start + 2 * p1.length + 4 * e1 ∧
      (∑ v : Fin M, (s2.1.getD v.val #[]).size) = ePrev + e1 ∧
      (∑ v : Fin M, (s2.2.1.getD v.val #[]).size) = ePrev + e1 ∧
      (∀ v, (v < o ∨ o + (I.verts a).length ≤ v) →
        s2.1.getD v #[] = up0.getD v #[] ∧ s2.2.1.getD v #[] = dn0.getD v #[]) ∧
      (∀ i, p1.length ≤ i → i < (I.verts a).length → s2.1.getD (o + i) #[] = #[]) ∧
      (∀ (i : ℕ) (hi : i < p1.length),
        (s2.1.getD (o + i) #[]).toList.Nodup ∧
        (∀ w, w ∈ (s2.1.getD (o + i) #[]).toList ↔
          ∃ (j : ℕ) (hj : j < (I.verts a).length),
            w = o + j ∧ (I.verts a)[j] ∈ I.up a p1[i])) ∧
      (∀ (j : ℕ) (hj : j < (I.verts a).length),
        (s2.2.1.getD (o + j) #[]).toList.Nodup ∧
        (∀ w, w ∈ (s2.2.1.getD (o + j) #[]).toList ↔
          ∃ (i : ℕ) (hi : i < p1.length),
            w = o + i ∧ (I.verts a)[j] ∈ I.up a p1[i])))
    (by
      refine ⟨hup_sz, hdn_sz, rfl, by simp,
        by simp only [List.map_nil, List.sum_nil, Nat.add_zero]; exact hsum_up,
        by simp only [List.map_nil, List.sum_nil, Nat.add_zero]; exact hsum_dn,
        fun _ _ => ⟨rfl, rfl⟩,
        fun i _ hi => (hzero i hi).1,
        fun _ hi => by simp at hi,
        fun j hj => ?_⟩
      rw [(hzero j hj).2]; exact ⟨List.nodup_nil, fun _ => by simp⟩)
    (fun p1 b _ s2 c_s hp1 ⟨hu_sz, hd_sz, hi_eq, hc_s, hsu, hsd, hout, hup_zero, hup_done, hdn_done⟩ => by
      set i := p1.length
      have hi_lt : i < (I.verts a).length := by
        have := congrArg List.length hp1; simp [i] at this; omega
      have hoi_lt : o + i < M := by omega
      let finn := fun (ud : Array (Array ℕ) × Array (Array ℕ)) (c : Fin n) => do
        let j ← rd pos c.val 0
        let upF ← pushAt ud.1 (o + i) (o + j)
        let dnF ← pushAt ud.2 (o + j) (o + i)
        pure (upF, dnF)
      have hinner := forL_ind (I.up a b) (s2.1, s2.2.1) (c_s + 1) finn
        (fun q1 _ ud c_q =>
          ud.1.size = M ∧ ud.2.size = M ∧
          c_q = c_s + 1 + 4 * q1.length ∧
          (∑ v : Fin M, (ud.1.getD v.val #[]).size) =
            (∑ v : Fin M, (s2.1.getD v.val #[]).size) + q1.length ∧
          (∑ v : Fin M, (ud.2.getD v.val #[]).size) =
            (∑ v : Fin M, (s2.2.1.getD v.val #[]).size) + q1.length ∧
          (∀ v, (v < o ∨ o + (I.verts a).length ≤ v) →
            ud.1.getD v #[] = up0.getD v #[] ∧ ud.2.getD v #[] = dn0.getD v #[]) ∧
          (∀ v, v ≠ o + i → ud.1.getD v #[] = s2.1.getD v #[]) ∧
          (ud.1.getD (o + i) #[]).toList.Nodup ∧
          (∀ w, w ∈ (ud.1.getD (o + i) #[]).toList ↔
            ∃ (j : ℕ) (hj : j < (I.verts a).length), w = o + j ∧ (I.verts a)[j] ∈ q1) ∧
          (∀ (j : ℕ) (hj : j < (I.verts a).length),
            (ud.2.getD (o + j) #[]).toList.Nodup ∧
            (∀ w, w ∈ (ud.2.getD (o + j) #[]).toList ↔
              w ∈ (s2.2.1.getD (o + j) #[]).toList ∨ (w = o + i ∧ (I.verts a)[j] ∈ q1))))
        (by
          have huz := hup_zero i le_rfl hi_lt
          refine ⟨hu_sz, hd_sz, by simp, by simp, by simp, hout, fun _ _ => rfl,
            by rw [huz]; exact List.nodup_nil,
            fun _ => by rw [huz]; simp,
            fun j hj => ⟨(hdn_done j hj).1, fun _ => by simp⟩⟩)
        (fun q1 c _ ud c_q hq1 ⟨hus, hds, hcq, hsu_q, hsd_q, houtq, hup_other, hup_nd, hup_m, hdn_m⟩ => by
          have hc_mem_up : c ∈ I.up a b := by rw [← hq1]; simp
          have hc_acc : H.Acceptable a c := by
            have ⟨hb_acc, hbc, _⟩ := ((hI a).2.2.1 b c).mp hc_mem_up
            exact fun hca => hb_acc ((H.isStrictOrder a).trans b c a hbc hca)
          obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem (((hI a).2.1 c).mpr hc_acc)
          have hpos_c : pos.getD c.val 0 = j := by rw [← hcj]; exact hpos_spec j hj
          have hoj_lt : o + j < M := by omega
          have hc_not_q1 : c ∉ q1 := by
            have hnd := (hI a).2.2.2.2.1 b; rw [← hq1] at hnd
            intro hm; exact (List.nodup_append.mp hnd).2.2 c hm c (List.mem_cons_self ..) rfl
          have hstep_q : (finn ud c).run (c_q + 1) =
              ((ud.1.modify (o + i) (·.push (o + j)), ud.2.modify (o + j) (·.push (o + i))), c_q + 4) := by
            simp only [finn, run_bind, run_rd, run_pushAt, run_pure, hpos_c]
          rw [hstep_q]
          refine ⟨by simp [hus], by simp [hds], by simp; omega,
            by rw [sum_fin_modify_push ud.1 hus (o + i) hoi_lt, hsu_q]; simp only [List.length_append, List.length_singleton]; omega,
            by rw [sum_fin_modify_push ud.2 hds (o + j) hoj_lt, hsd_q]; simp only [List.length_append, List.length_singleton]; omega,
            ?_, ?_, ?_, ?_, ?_⟩
          · intro v hv
            rw [getD_modify, getD_modify]
            have h1 : v ≠ o + i := by omega
            have h2 : v ≠ o + j := by omega
            simp only [h1, h2, false_and, ↓reduceIte]
            exact houtq v hv
          · intro v hv; rw [getD_modify]; simp only [hv, false_and, ↓reduceIte]; exact hup_other v hv
          · rw [getD_modify]; simp only [true_and, hus, hoi_lt, ↓reduceIte, Array.toList_push, List.nodup_append]
            refine ⟨hup_nd, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
            simp at hy; subst hy; subst hxy
            obtain ⟨j', hj', heq, hmem⟩ := (hup_m (o + j)).mp hx
            have : j' = j := by omega
            subst this; rw [hcj] at hmem; exact hc_not_q1 hmem
          · intro w
            rw [getD_modify]; simp only [true_and, hus, hoi_lt, ↓reduceIte, Array.toList_push,
              List.mem_append, List.mem_singleton]
            constructor
            · rintro (hw | rfl)
              · obtain ⟨j', hj', rfl, hmem⟩ := (hup_m w).mp hw
                exact ⟨j', hj', rfl, Or.inl hmem⟩
              · exact ⟨j, hj, rfl, Or.inr hcj⟩
            · rintro ⟨j', hj', rfl, hmem | hceq⟩
              · exact Or.inl ((hup_m _).mpr ⟨j', hj', rfl, hmem⟩)
              · have : j' = j := (List.Nodup.getElem_inj_iff (hI a).1).mp (hceq.trans hcj.symm)
                exact Or.inr (by omega)
          · intro j' hj'
            rw [getD_modify]
            by_cases hjeq : j' = j
            · subst hjeq
              simp only [true_and, hds, hoj_lt, ↓reduceIte, Array.toList_push]
              have hnot_in : o + i ∉ (ud.2.getD (o + j') #[]).toList := by
                intro hmem
                rcases (hdn_m j' hj').2 (o + i) |>.mp hmem with h1 | ⟨_, h2⟩
                · obtain ⟨i', hi', heq, _⟩ := (hdn_done j' hj').2 (o + i) |>.mp h1; omega
                · rw [hcj] at h2; exact hc_not_q1 h2
              refine ⟨?_, fun w => ?_⟩
              · rw [List.nodup_append]
                exact ⟨(hdn_m j' hj').1, List.nodup_singleton _,
                  fun x hx y hy hxy => by simp at hy; subst hy; subst hxy; exact hnot_in hx⟩
              · simp only [List.mem_append, List.mem_singleton, (hdn_m j' hj').2]
                constructor
                · rintro ((h1 | ⟨rfl, h2⟩) | rfl)
                  · exact Or.inl h1
                  · exact Or.inr ⟨rfl, Or.inl h2⟩
                  · exact Or.inr ⟨rfl, Or.inr hcj⟩
                · rintro (h1 | ⟨rfl, h2 | _⟩)
                  · exact Or.inl (Or.inl h1)
                  · exact Or.inl (Or.inr ⟨rfl, h2⟩)
                  · exact Or.inr rfl
            · have hne : o + j' ≠ o + j := by omega
              simp only [hne, false_and, ↓reduceIte]
              refine ⟨(hdn_m j' hj').1, fun w => ?_⟩
              rw [(hdn_m j' hj').2]
              have hne_c : (I.verts a)[j'] ≠ c := fun h =>
                hjeq ((List.Nodup.getElem_inj_iff (hI a).1).mp (h.trans hcj.symm))
              simp [hne_c])
      set res_inn := (forL (I.up a b) (s2.1, s2.2.1) finn).run (c_s + 1)
      have hstep2b : (preBody2b I a o pos s2 b).run (c_s + 1) =
          ((res_inn.1.1, res_inn.1.2, i + 1), res_inn.2 + 1) := by
        simp only [preBody2b, run_bind, run_opn, hi_eq]; rfl
      rw [hstep2b]
      obtain ⟨hus, hds, hcq, hsu_q, hsd_q, houtq, hup_other, hup_nd, hup_m, hdn_m⟩ := hinner
      refine ⟨hus, hds, by simp [i], by simp; omega,
        by rw [hsu_q, hsu]; simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]; omega,
        by rw [hsd_q, hsd]; simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]; omega,
        houtq, ?_, ?_, ?_⟩
      · intro k hk1 hk2
        simp only [List.length_append, List.length_singleton] at hk1
        rw [hup_other (o + k) (by omega)]
        exact hup_zero k (by omega) hk2
      · intro k hk
        simp only [List.length_append, List.length_singleton] at hk
        by_cases hkeq : k = i
        · subst hkeq
          simp only [i, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
          exact ⟨hup_nd, hup_m⟩
        · have hklt : k < i := by omega
          simp only [List.getElem_append_left hklt]
          rw [hup_other (o + k) (by omega)]
          exact hup_done k hklt
      · intro j hj
        refine ⟨(hdn_m j hj).1, fun w => ?_⟩
        rw [(hdn_m j hj).2, (hdn_done j hj).2]
        constructor
        · rintro (⟨k, hk, rfl, hmem⟩ | ⟨rfl, hmem⟩)
          · exact ⟨k, by simp; omega, rfl, by simp [List.getElem_append_left hk, hmem]⟩
          · exact ⟨i, by simp [i], rfl, by simp [i, hmem]⟩
        · rintro ⟨k, hk, rfl, hmem⟩
          simp only [List.length_append, List.length_singleton] at hk
          by_cases hkeq : k = i
          · subst hkeq
            simp only [i, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton] at hmem
            exact Or.inr ⟨rfl, hmem⟩
          · have hklt : k < i := by omega
            simp only [List.getElem_append_left hklt] at hmem
            exact Or.inl ⟨k, hklt, rfl, hmem⟩)
  obtain ⟨h1, h2, _, h3, h4, h5, h6, _, h7, h8⟩ := h2b
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

private def preBody2 {n : ℕ} (I : HassePres n) (off : Array ℕ)
    (st : Array ℕ × Array ℕ × Array ℕ × Array (Array ℕ) × Array (Array ℕ)) (a : Fin n) :
    Prog (Array ℕ × Array ℕ × Array ℕ × Array (Array ℕ) × Array (Array ℕ)) := do
  let o ← rd off a.val 0
  let (pos, gid, own, _) ← forL (I.verts a) (st.1, st.2.1, st.2.2.1, 0) (preBody2a a o)
  let (upF, dnF, _) ← forL (I.verts a) (st.2.2.2.1, st.2.2.2.2, 0) (preBody2b I a o pos)
  pure (pos, gid, own, upF, dnF)

private lemma preLoop2_spec {n : ℕ} {H : Market (Fin n)} {I : HassePres n} (hI : Represents I H)
    (off : Array ℕ) (M c2_start : ℕ)
    (hoff_end : off.getD n 0 = M)
    (hoff_step : ∀ a : Fin n, off.getD (a.val + 1) 0 = off.getD a.val 0 + (I.verts a).length)
    (hoff_mono : ∀ i j, i ≤ j → j ≤ n → off.getD i 0 ≤ off.getD j 0) :
    let st2_init : Array ℕ × Array ℕ × Array ℕ × Array (Array ℕ) × Array (Array ℕ) :=
      (Array.replicate n 0, Array.replicate M 0, Array.replicate M 0,
       Array.replicate M #[], Array.replicate M #[])
    let res2 := (forL (List.finRange n) st2_init (preBody2 I off)).run c2_start
    let mTot := ((List.finRange n).map fun a => (I.verts a).length).sum
    let eTot := ((List.finRange n).map fun a => ((I.verts a).map fun b => (I.up a b).length).sum).sum
    res2.1.2.1.size = M ∧ res2.1.2.2.1.size = M ∧
    res2.1.2.2.2.1.size = M ∧ res2.1.2.2.2.2.size = M ∧
    res2.2 = c2_start + 2 * n + 7 * mTot + 4 * eTot ∧
    (∑ v : Fin M, (res2.1.2.2.2.1.getD v.val #[]).size) = eTot ∧
    (∑ v : Fin M, (res2.1.2.2.2.2.getD v.val #[]).size) = eTot ∧
    (∀ a : Fin n, ∀ (i : ℕ) (hi : i < (I.verts a).length),
      let v := off.getD a.val 0 + i
      res2.1.2.1.getD v 0 = ((I.verts a)[i]).val ∧ res2.1.2.2.1.getD v 0 = a.val) ∧
    (∀ a : Fin n, ∀ (i : ℕ) (hi : i < (I.verts a).length),
      (res2.1.2.2.2.1.getD (off.getD a.val 0 + i) #[]).toList.Nodup ∧
      (res2.1.2.2.2.2.getD (off.getD a.val 0 + i) #[]).toList.Nodup ∧
      (∀ w, w ∈ (res2.1.2.2.2.1.getD (off.getD a.val 0 + i) #[]).toList ↔
        ∃ (j : ℕ) (hj : j < (I.verts a).length),
          w = off.getD a.val 0 + j ∧ (I.verts a)[j] ∈ I.up a (I.verts a)[i]) ∧
      (∀ w, w ∈ (res2.1.2.2.2.2.getD (off.getD a.val 0 + i) #[]).toList ↔
        ∃ (j : ℕ) (hj : j < (I.verts a).length),
          w = off.getD a.val 0 + j ∧ (I.verts a)[i] ∈ I.up a (I.verts a)[j])) := by
  let st2_init : Array ℕ × Array ℕ × Array ℕ × Array (Array ℕ) × Array (Array ℕ) :=
    (Array.replicate n 0, Array.replicate M 0, Array.replicate M 0,
     Array.replicate M #[], Array.replicate M #[])
  have hL2 := forL_ind (List.finRange n) st2_init c2_start (preBody2 I off)
    (fun pre _ st c' =>
      let pos := st.1; let gid := st.2.1; let own := st.2.2.1
      let upF := st.2.2.2.1; let dnF := st.2.2.2.2
      let mPre := (pre.map fun a => (I.verts a).length).sum
      let ePre := (pre.map fun a => ((I.verts a).map fun b => (I.up a b).length).sum).sum
      pos.size = n ∧ gid.size = M ∧ own.size = M ∧ upF.size = M ∧ dnF.size = M ∧
      c' = c2_start + 2 * pre.length + 7 * mPre + 4 * ePre ∧
      (∑ v : Fin M, (upF.getD v.val #[]).size) = ePre ∧
      (∑ v : Fin M, (dnF.getD v.val #[]).size) = ePre ∧
      (∀ a ∈ pre, ∀ (i : ℕ) (hi : i < (I.verts a).length),
        let v := off.getD a.val 0 + i
        gid.getD v 0 = ((I.verts a)[i]).val ∧ own.getD v 0 = a.val) ∧
      (∀ v, off.getD pre.length 0 ≤ v → v < M → upF.getD v #[] = #[] ∧ dnF.getD v #[] = #[]) ∧
      (∀ a ∈ pre, ∀ (i : ℕ) (hi : i < (I.verts a).length),
        (upF.getD (off.getD a.val 0 + i) #[]).toList.Nodup ∧
        (dnF.getD (off.getD a.val 0 + i) #[]).toList.Nodup ∧
        (∀ w, w ∈ (upF.getD (off.getD a.val 0 + i) #[]).toList ↔
          ∃ (j : ℕ) (hj : j < (I.verts a).length),
            w = off.getD a.val 0 + j ∧ (I.verts a)[j] ∈ I.up a (I.verts a)[i]) ∧
        (∀ w, w ∈ (dnF.getD (off.getD a.val 0 + i) #[]).toList ↔
          ∃ (j : ℕ) (hj : j < (I.verts a).length),
            w = off.getD a.val 0 + j ∧ (I.verts a)[i] ∈ I.up a (I.verts a)[j])))
    (⟨by simp [st2_init], by simp [st2_init], by simp [st2_init], by simp [st2_init],
      by simp [st2_init], by simp,
      by simp [st2_init, getD_replicate],
      by simp [st2_init, getD_replicate],
      fun _ h => by simp at h,
      fun v _ hv => by simp [st2_init, getD_replicate, hv],
      fun _ h => by simp at h⟩)
    (fun pre a suf st c_it hpre hP => by
      obtain ⟨hpos_sz, hgid_sz, hown_sz, hup_sz, hdn_sz, hc_it, hsum_up, hsum_dn,
        hnodes, hzero, hgraphs⟩ := hP
      have ha_val := finRange_split_val hpre
      set o := off.getD a.val 0
      have ho_end : o + (I.verts a).length ≤ M := by
        have h1 := hoff_step a
        have h2 := hoff_mono (a.val + 1) n a.isLt le_rfl
        omega
      have h2a := preLoop2a_spec hI a M o c_it ho_end st.1 st.2.1 st.2.2.1 hpos_sz hgid_sz hown_sz
      set res2a := (forL (I.verts a) (st.1, st.2.1, st.2.2.1, 0) (preBody2a a o)).run (c_it + 2)
      obtain ⟨hpos1_sz, hgid1_sz, hown1_sz, hc2a, hpos_spec, hgid_old⟩ := h2a
      have h2b := preLoop2b_spec hI a M o res2a.2
        ((pre.map fun x => ((I.verts x).map fun b => (I.up x b).length).sum).sum)
        ho_end res2a.1.1 (fun k hk => (hpos_spec k hk).1)
        st.2.2.2.1 st.2.2.2.2 hup_sz hdn_sz hsum_up hsum_dn
        (fun i hi => hzero (o + i) (by rw [← ha_val]; omega) (by omega))
      set res2b := (forL (I.verts a) (st.2.2.2.1, st.2.2.2.2, 0) (preBody2b I a o res2a.1.1)).run res2a.2
      have hbody2 : (preBody2 I off st a).run (c_it + 1) =
          ((res2a.1.1, res2a.1.2.1, res2a.1.2.2.1, res2b.1.1, res2b.1.2.1), res2b.2) := by
        simp only [preBody2, run_bind, run_rd, run_pure]; rfl
      rw [hbody2]
      dsimp only
      obtain ⟨hu_sz, hd_sz, hc2b, hsu_b, hsd_b, hout_2b, hup_2b, hdn_2b⟩ := h2b
      refine ⟨hpos1_sz, hgid1_sz, hown1_sz, hu_sz, hd_sz,
        by simp; omega,
        by rw [hsu_b]; simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton],
        by rw [hsd_b]; simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton],
        ?_, ?_, ?_⟩
      · intro x hx i hi
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · have hxlt := finRange_split_lt hpre hx
          have hv_lt : off.getD x.val 0 + i < o := by
            have h1 := hoff_step x; have h2 := hoff_mono (x.val + 1) a.val hxlt (le_of_lt a.isLt); omega
          rw [(hgid_old _ hv_lt).1, (hgid_old _ hv_lt).2]
          exact hnodes x hx i hi
        · exact ⟨(hpos_spec i hi).2.1, (hpos_spec i hi).2.2⟩
      · intro v hv1 hv2
        simp only [List.length_append, List.length_singleton] at hv1
        have hstep_a : off.getD (pre.length + 1) 0 = o + (I.verts a).length := by
          rw [← ha_val]; exact hoff_step a
        rw [hstep_a] at hv1
        have := hout_2b v (Or.inr hv1)
        rw [this.1, this.2]
        exact hzero v (by rw [← ha_val]; omega) hv2
      · intro x hx i hi
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · have hxlt := finRange_split_lt hpre hx
          have hv_lt : off.getD x.val 0 + i < o := by
            have h1 := hoff_step x; have h2 := hoff_mono (x.val + 1) a.val hxlt (le_of_lt a.isLt); omega
          rw [(hout_2b _ (Or.inl hv_lt)).1, (hout_2b _ (Or.inl hv_lt)).2]
          exact hgraphs x hx i hi
        · exact ⟨(hup_2b i hi).1, (hdn_2b i hi).1, (hup_2b i hi).2, (hdn_2b i hi).2⟩)
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, _, h9⟩ := hL2
  rw [List.length_finRange] at h5
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun a => h8 a (List.mem_finRange a), fun a => h9 a (List.mem_finRange a)⟩

private lemma node_decomp {n : ℕ} (I : HassePres n) (off : Array ℕ) (M : ℕ)
    (hoff_0 : off.getD 0 0 = 0) (hoff_end : off.getD n 0 = M)
    (hoff_step : ∀ a : Fin n, off.getD (a.val + 1) 0 = off.getD a.val 0 + (I.verts a).length)
    (v : ℕ) (hv : v < M) :
    ∃ (a : Fin n) (i : ℕ) (_ : i < (I.verts a).length), v = off.getD a.val 0 + i := by
  have hex : ∃ k ≤ n, v < off.getD k 0 := ⟨n, le_rfl, hoff_end.symm ▸ hv⟩
  set k := Nat.find hex
  have hk_spec : k ≤ n ∧ v < off.getD k 0 := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have h2 := hk_spec.2
    rw [hk0, hoff_0] at h2; omega
  have hk_prev : off.getD (k - 1) 0 ≤ v := by
    by_contra hlt
    exact Nat.find_min hex (by omega : k - 1 < k) ⟨by omega, by omega⟩
  let a : Fin n := ⟨k - 1, by omega⟩
  have hstep := hoff_step a
  have hav : a.val = k - 1 := rfl
  have hk_eq : a.val + 1 = k := by omega
  rw [hk_eq] at hstep
  have hk_prev' : off.getD a.val 0 ≤ v := by rw [hav]; exact hk_prev
  exact ⟨a, v - off.getD a.val 0, by omega, by omega⟩

end PreprocessProof

theorem solution :
    ∀ (n : ℕ) (H : Market (Fin n)) (I : HassePres n) (c : ℕ),
      Represents I H →
      let res := (preprocess I).run c
      let F := res.1
      F = ((preprocess I).run 0).1 ∧
      res.2 ≤ c + 20 * I.size + 1 ∧
      F.off.size = n + 1 ∧
      F.gid.size = F.M ∧
      F.own.size = F.M ∧
      F.upF.size = F.M ∧
      F.dnF.size = F.M ∧
      F.off.getD 0 0 = 0 ∧
      F.off.getD n 0 = F.M ∧
      (∀ a : Fin n, F.off.getD (a.val + 1) 0 = F.off.getD a.val 0 + (I.verts a).length) ∧
      (∀ (a : Fin n) (i : ℕ) (hi : i < (I.verts a).length),
        let v := F.off.getD a.val 0 + i
        v < F.M ∧ F.own.getD v 0 = a.val ∧ F.gid.getD v 0 = ((I.verts a)[i]).val) ∧
      (∀ v < F.M, (F.upF.getD v #[]).toList.Nodup) ∧
      (∀ v < F.M, (F.dnF.getD v #[]).toList.Nodup) ∧
      (∀ (a : Fin n) (i : ℕ) (hi : i < (I.verts a).length) (w : ℕ),
        w ∈ (F.upF.getD (F.off.getD a.val 0 + i) #[]).toList ↔
          ∃ (j : ℕ) (hj : j < (I.verts a).length),
            w = F.off.getD a.val 0 + j ∧ (I.verts a)[j] ∈ I.up a (I.verts a)[i]) ∧
      (∀ v < F.M, ∀ w,
        v ∈ (F.dnF.getD w #[]).toList ↔ w < F.M ∧ w ∈ (F.upF.getD v #[]).toList) ∧
      (∀ w < F.M, ∀ v ∈ (F.dnF.getD w #[]).toList, v < F.M) ∧
      F.M + ∑ v : Fin F.M, (F.upF.getD v.val #[]).size = I.size ∧
      ∑ v : Fin F.M, (F.dnF.getD v.val #[]).size = ∑ v : Fin F.M, (F.upF.getD v.val #[]).size := by
  open PreprocessProof in
  intro n H I c hI
  set res1 := (forL (List.finRange n) (Array.replicate (n + 1) 0, 0) (preBody1 I)).run (c + (n + 1))
  set off := res1.1.1
  set M := res1.1.2
  have h1 := preLoop1_spec H I c hI
  change off.size = n + 1 ∧ off.getD 0 0 = 0 ∧ off.getD n 0 = M ∧
    M = ∑ a : Fin n, (I.verts a).length ∧ res1.2 = c + (n + 1) + 3 * n + 2 * M ∧
    (∀ a : Fin n, off.getD (a.val + 1) 0 = off.getD a.val 0 + (I.verts a).length) ∧
    (∀ i j, i ≤ j → j ≤ n → off.getD i 0 ≤ off.getD j 0) ∧ n ≤ M at h1
  obtain ⟨hoff_sz, hoff_0, hoff_end, hM_sum, hc1_eq, hoff_step, hoff_mono, hn_le_M⟩ := h1
  let st2_init : Array ℕ × Array ℕ × Array ℕ × Array (Array ℕ) × Array (Array ℕ) :=
    (Array.replicate n 0, Array.replicate M 0, Array.replicate M 0,
     Array.replicate M #[], Array.replicate M #[])
  set res2 := (forL (List.finRange n) st2_init (preBody2 I off)).run (res1.2 + n + M + M + M + M)
  have h2 := preLoop2_spec hI off M (res1.2 + n + M + M + M + M) hoff_end hoff_step hoff_mono
  change res2.1.2.1.size = M ∧ res2.1.2.2.1.size = M ∧
    res2.1.2.2.2.1.size = M ∧ res2.1.2.2.2.2.size = M ∧
    res2.2 = (res1.2 + n + M + M + M + M) + 2 * n +
      7 * ((List.finRange n).map fun a => (I.verts a).length).sum +
      4 * ((List.finRange n).map fun a => ((I.verts a).map fun b => (I.up a b).length).sum).sum ∧
    (∑ v : Fin M, (res2.1.2.2.2.1.getD v.val #[]).size) =
      ((List.finRange n).map fun a => ((I.verts a).map fun b => (I.up a b).length).sum).sum ∧
    (∑ v : Fin M, (res2.1.2.2.2.2.getD v.val #[]).size) =
      ((List.finRange n).map fun a => ((I.verts a).map fun b => (I.up a b).length).sum).sum ∧
    (∀ a : Fin n, ∀ (i : ℕ) (hi : i < (I.verts a).length),
      let v := off.getD a.val 0 + i
      res2.1.2.1.getD v 0 = ((I.verts a)[i]).val ∧ res2.1.2.2.1.getD v 0 = a.val) ∧
    (∀ a : Fin n, ∀ (i : ℕ) (hi : i < (I.verts a).length),
      (res2.1.2.2.2.1.getD (off.getD a.val 0 + i) #[]).toList.Nodup ∧
      (res2.1.2.2.2.2.getD (off.getD a.val 0 + i) #[]).toList.Nodup ∧
      (∀ w, w ∈ (res2.1.2.2.2.1.getD (off.getD a.val 0 + i) #[]).toList ↔
        ∃ (j : ℕ) (hj : j < (I.verts a).length),
          w = off.getD a.val 0 + j ∧ (I.verts a)[j] ∈ I.up a (I.verts a)[i]) ∧
      (∀ w, w ∈ (res2.1.2.2.2.2.getD (off.getD a.val 0 + i) #[]).toList ↔
        ∃ (j : ℕ) (hj : j < (I.verts a).length),
          w = off.getD a.val 0 + j ∧ (I.verts a)[i] ∈ I.up a (I.verts a)[j])) at h2
  obtain ⟨hgid_sz, hown_sz, hup_sz, hdn_sz, hc2_eq, hsum_up, hsum_dn, hnodes, hgraphs⟩ := h2
  have hpre_run : (preprocess I).run c =
      ({ M := M, off := off, gid := res2.1.2.1, own := res2.1.2.2.1,
         upF := res2.1.2.2.2.1, dnF := res2.1.2.2.2.2 }, res2.2) := by
    simp only [preprocess, run_bind, run_alloc, run_pure]; rfl
  have hE_sum : ((List.finRange n).map fun a => ((I.verts a).map fun b => (I.up a b).length).sum).sum =
      ∑ a : Fin n, ((I.verts a).map fun b => (I.up a b).length).sum := by
    rw [Fin.sum_univ_def]
  have hM_E : M + ∑ a : Fin n, ((I.verts a).map fun b => (I.up a b).length).sum = I.size := by
    rw [hM_sum, HassePres.size, Finset.sum_add_distrib]
  have hshift := preprocess_shift I c
  rw [hpre_run] at hshift ⊢
  refine ⟨hshift, ?_, hoff_sz, hgid_sz, hown_sz, hup_sz, hdn_sz, hoff_0, hoff_end, hoff_step,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hm1 : ((List.finRange n).map fun a => (I.verts a).length).sum = M := by
      rw [hM_sum, Fin.sum_univ_def]
    rw [hm1, hE_sum] at hc2_eq
    exact cost_arith hc1_eq hc2_eq hn_le_M hM_E
  · intro a i hi
    have hlt : off.getD a.val 0 + i < M := by
      have ha1 := hoff_step a; have ha2 := hoff_mono (a.val + 1) n a.isLt le_rfl; omega
    have ⟨hg, ho⟩ := hnodes a i hi
    exact ⟨hlt, ho, hg⟩
  · intro v hv
    obtain ⟨a, i, hi, rfl⟩ := node_decomp I off M hoff_0 hoff_end hoff_step v hv
    exact (hgraphs a i hi).1
  · intro v hv
    obtain ⟨a, i, hi, rfl⟩ := node_decomp I off M hoff_0 hoff_end hoff_step v hv
    exact (hgraphs a i hi).2.1
  · intro a i hi w
    exact (hgraphs a i hi).2.2.1 w
  · intro v hv w
    constructor
    · intro hmem
      have hw : w < M := by
        by_contra hge
        have : res2.1.2.2.2.2.getD w #[] = #[] := by simp [Array.getD, hdn_sz, hge]
        rw [this] at hmem; simp at hmem
      obtain ⟨aw, j, hj, rfl⟩ := node_decomp I off M hoff_0 hoff_end hoff_step w hw
      obtain ⟨i, hi, hv_eq, hup⟩ := (hgraphs aw j hj).2.2.2 v |>.mp hmem
      refine ⟨hw, ?_⟩
      rw [hv_eq]
      exact (hgraphs aw i hi).2.2.1 _ |>.mpr ⟨j, hj, rfl, hup⟩
    · rintro ⟨hw, hup⟩
      obtain ⟨av, i, hi, rfl⟩ := node_decomp I off M hoff_0 hoff_end hoff_step v hv
      obtain ⟨j, hj, rfl, hmem⟩ := (hgraphs av i hi).2.2.1 w |>.mp hup
      exact (hgraphs av j hj).2.2.2 _ |>.mpr ⟨i, hi, rfl, hmem⟩
  · intro w hw v hv
    dsimp only at hw ⊢
    obtain ⟨aw, j, hj, rfl⟩ := node_decomp I off M hoff_0 hoff_end hoff_step w hw
    obtain ⟨i, hi, rfl, _⟩ := (hgraphs aw j hj).2.2.2 v |>.mp hv
    have ha1 := hoff_step aw; have ha2 := hoff_mono (aw.val + 1) n aw.isLt le_rfl; omega
  · rw [hsum_up, hE_sum, hM_E]
  · rw [hsum_dn, hsum_up]
