-- Prove2me | solution 1 for SPGT.S9C.knot_major_saturated
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:43:08.088057+00:00
-- url     : https://prove2.me/submissions/bcc3ede4-83f8-498c-8c4f-67a53067f1cb

import Mathlib
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_64.hex_1b.Def_StrongPerfectGraph_DoubleSplit_IsKnot
import Definitions.hex_f0.hex_4a.Def_StrongPerfectGraph_DoubleSplit_KnotOutcomes
import Theorems.hex_64.hex_5b.Thm_StrongPerfectGraph_DoubleSplit_knot_odd_lengths
open StrongPerfectGraph.Main StrongPerfectGraph.DoubleSplit
theorem S9C_ipr {V : Type*} {G : SimpleGraph V} {P : List V} (h : IsInducedPath G P) :
    IsInducedPath G P.reverse := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hadj ⟨P.length - 1 - i, by omega⟩ ⟨P.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]; omega
theorem S9C_getD_mem {V : Type*} (P : List V) (d : V) (t : ℕ) (ht : t < P.length) :
    P.getD t d ∈ P := by
  rw [SPGT.RR.getD_eq_getElem' d ht]; exact List.getElem_mem _
theorem S9C_mem_getD {V : Type*} (P : List V) (d v : V) (hv : v ∈ P) :
    ∃ t, t < P.length ∧ P.getD t d = v := by
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
  exact ⟨t, ht, SPGT.RR.getD_eq_getElem' d ht⟩
theorem S9C_head_getD {V : Type*} (P : List V) (d v : V) (h : P.head? = some v) :
    P.getD 0 d = v := SPGT.RR.getD_of_getElem? (by rwa [← List.head?_eq_getElem?])
theorem S9C_last_getD {V : Type*} (P : List V) (d v : V) (h : P.getLast? = some v) :
    P.getD (P.length - 1) d = v := SPGT.RR.getD_of_getElem? (by rw [← List.getLast?_eq_getElem?]; exact h)
theorem S9C_getD_head_iff {V : Type*} (P : List V) (hnd : P.Nodup) (d : V) (t : ℕ) (ht : t < P.length) :
    P.head? = some (P.getD t d) ↔ t = 0 := by
  rw [SPGT.RR.getD_eq_getElem' d ht, List.head?_eq_getElem?]
  constructor
  · intro h
    rw [List.getElem?_eq_getElem (by omega)] at h
    exact ((hnd.getElem_inj_iff).mp (Option.some.inj h)).symm
  · rintro rfl; rw [List.getElem?_eq_getElem (by omega)]
theorem S9C_getD_last_iff {V : Type*} (P : List V) (hnd : P.Nodup) (d : V) (t : ℕ) (ht : t < P.length) :
    P.getLast? = some (P.getD t d) ↔ t = P.length - 1 := by
  rw [SPGT.RR.getD_eq_getElem' d ht, List.getLast?_eq_getElem?]
  constructor
  · intro h
    rw [List.getElem?_eq_getElem (by omega)] at h
    exact ((hnd.getElem_inj_iff).mp (Option.some.inj h)).symm
  · rintro rfl; rw [List.getElem?_eq_getElem (by omega)]
theorem S9C_hole3 {V : Type*} {H : SimpleGraph V} (hB : ∀ c : List V, IsHole H c → Even c.length)
    (P : List V) (hP : IsInducedPath H P) (u w z : V) (hu : u ∉ P) (hw : w ∉ P) (hz : z ∉ P)
    (huw : u ≠ w) (huz : u ≠ z) (hwz : w ≠ z)
    (hu1 : ∀ v ∈ P, (H.Adj u v ↔ P.head? = some v)) (hw1 : ∀ v ∈ P, (H.Adj w v ↔ P.getLast? = some v))
    (hz1 : ∀ v ∈ P, ¬ H.Adj z v) (hzu : H.Adj z u) (hzw : H.Adj z w) (hnuw : ¬ H.Adj u w) :
    Even (P.length + 3) := by
  have hpos : 0 < P.length := List.length_pos_iff.mpr hP.1
  set k := P.length - 1 with hk
  set p : ℕ → V := fun t => P.getD t u with hpdef
  have hIP : SPGT.RR.IP H p k := SPGT.RR.IP_of_isInducedPath hP u
  have pmem : ∀ t, t ≤ k → p t ∈ P := fun t ht => S9C_getD_mem P u t (by omega)
  have h1 := SPGT.RR.IP.append (SPGT.RR.IP.single H u) hIP
    (fun i j _ hj h => hu (h ▸ pmem j hj))
    (fun i j hi hj => by
      have hi0 : i = 0 := by omega
      subst hi0
      rw [hu1 _ (pmem j hj), S9C_getD_head_iff P hP.2.1 u j (by omega)]
      omega)
  set q := SPGT.RR.app (fun _ => u) 0 p with hq
  have qval : ∀ t, 1 ≤ t → t ≤ k + 1 → q t = p (t - 1) := fun t h1 _ => by
    rw [hq, SPGT.RR.app_gt (by omega)]; congr 1
  have q0 : q 0 = u := by rw [hq, SPGT.RR.app_le (le_refl 0)]
  have h2 := SPGT.RR.IP.append (k := 0 + k + 1) (l := 0) h1 (SPGT.RR.IP.single H w)
    (fun i j hi _ h => by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact huw (q0 ▸ h)
      · rw [qval i hi0 (by omega)] at h; exact hw (h ▸ pmem (i - 1) (by omega)))
    (fun i j hi hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [q0]; simp only [hnuw, false_iff]; omega
      · rw [qval i hi0 (by omega), H.adj_comm, hw1 _ (pmem _ (by omega)),
          S9C_getD_last_iff P hP.2.1 u _ (by omega)]
        omega)
  set r := SPGT.RR.app q (0 + k + 1) (fun _ => w) with hr
  have rlow : ∀ t, t ≤ k + 1 → r t = q t := fun t ht => by rw [hr, SPGT.RR.app_le (by omega)]
  have rtop : r (k + 2) = w := by rw [hr, SPGT.RR.app_gt (by omega)]
  have hev := SPGT.RR.apex_even (H := H) (fun L hL => hB L hL) h2 (by omega) z
    (fun t ht h => by
      rcases Nat.lt_or_ge t (k + 2) with h' | h'
      · rw [rlow t (by omega)] at h
        rcases Nat.eq_zero_or_pos t with rfl | ht0
        · exact huz (q0 ▸ h).symm
        · rw [qval t ht0 (by omega)] at h; exact hz (h ▸ pmem (t - 1) (by omega))
      · have : t = 0 + k + 1 + 0 + 1 := by omega
        rw [this, show 0 + k + 1 + 0 + 1 = k + 2 by omega, rtop] at h
        exact hwz h.symm)
    (by rw [rlow 0 (by omega), q0]; exact hzu)
    (by rw [show 0 + k + 1 + 0 + 1 = k + 2 by omega, rtop]; exact hzw)
    (fun t ht0 htl => by
      rw [rlow t (by omega), qval t ht0 (by omega)]
      exact hz1 _ (pmem _ (by omega)))
  have : 0 + k + 1 + 0 + 1 = P.length + 1 := by omega
  rw [this] at hev
  rcases hev with ⟨r', hr'⟩
  exact ⟨r' + 1, by omega⟩
theorem S9C_head_iff_idx {V : Type*} {l : List V} (hnd : l.Nodup) (t : ℕ) (ht : t < l.length) :
    l.head? = some l[t] ↔ t = 0 := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq]
  constructor
  · intro h; exact ((hnd.getElem_inj_iff).mp h).symm
  · rintro rfl; rfl
theorem S9C_cons_ip {V : Type*} {G : SimpleGraph V} {x : V} {l : List V}
    (h : IsInducedPath G (x :: l)) (hl : l ≠ []) :
    IsInducedPath G l ∧ ∀ v ∈ l, (G.Adj x v ↔ l.head? = some v) := by
  obtain ⟨-, hnd, hadj⟩ := h
  have hnd' := (List.nodup_cons.mp hnd).2
  refine ⟨⟨hl, hnd', fun i j => ?_⟩, fun v hv => ?_⟩
  · have := hadj ⟨i.1 + 1, by simp⟩ ⟨j.1 + 1, by simp⟩
    simp only [List.get_eq_getElem, List.getElem_cons_succ] at this
    simp only [List.get_eq_getElem]
    rw [this]; omega
  · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
    have := hadj ⟨0, by simp⟩ ⟨t + 1, by simp; omega⟩
    simp only [List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero] at this
    rw [this, S9C_head_iff_idx hnd' t ht]; omega
theorem S9C_last_iff_idx {V : Type*} {l : List V} (hnd : l.Nodup) (t : ℕ) (ht : t < l.length) :
    l.getLast? = some l[t] ↔ t = l.length - 1 := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq]
  constructor
  · intro h; exact ((hnd.getElem_inj_iff).mp h).symm
  · intro h; subst h; rfl
theorem S9C_ip_cons {V : Type*} {H : SimpleGraph V} {x : V} {l : List V} (hl : IsInducedPath H l)
    (hx : x ∉ l) (hadj : ∀ v ∈ l, (H.Adj x v ↔ l.head? = some v)) : IsInducedPath H (x :: l) := by
  obtain ⟨hne, hnd, hl⟩ := hl
  refine ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hx, hnd⟩, ?_⟩
  rintro ⟨i, hi⟩ ⟨j, hj⟩
  simp only [List.get_eq_getElem, List.length_cons] at hi hj ⊢
  rcases i with _ | i <;> rcases j with _ | j
  · simp
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [hadj _ (List.getElem_mem _), S9C_head_iff_idx hnd j (by omega)]; omega
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [H.adj_comm, hadj _ (List.getElem_mem _), S9C_head_iff_idx hnd i (by omega)]; omega
  · simp only [List.getElem_cons_succ]
    have := hl ⟨i, by omega⟩ ⟨j, by omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]; omega
theorem S9C_getLast_cons {V : Type*} {Q : List V} (b y : V) (hy : Q.getLast? = some y) :
    (b :: Q).getLast? = some y := by
  cases Q with
  | nil => simp at hy
  | cons q t => rw [List.getLast?_cons_cons]; exact hy
theorem S9C_wpath {V : Type*} {H : SimpleGraph V} {Q : List V} (hQ : IsInducedPath H Q) {a b x y : V}
    (hx : Q.head? = some x) (hy : Q.getLast? = some y) (haQ : a ∉ Q) (hbQ : b ∉ Q) (hab : a ≠ b)
    (hnab : ¬ H.Adj a b)
    (ha : ∀ w ∈ Q, (H.Adj a w ↔ w = y)) (hb : ∀ w ∈ Q, (H.Adj b w ↔ w = x)) :
    IsInducedPath H (a :: (b :: Q).reverse) := by
  have h1 : IsInducedPath H (b :: Q) := S9C_ip_cons hQ hbQ (fun w hw => by
    rw [hb w hw, hx, Option.some.injEq]; exact eq_comm)
  have hh : (b :: Q).reverse.head? = some y := by
    rw [List.head?_reverse]; exact S9C_getLast_cons b y hy
  have hyQ : y ∈ Q := List.mem_of_getLast? hy
  refine S9C_ip_cons (S9C_ipr h1) ?_ (fun w hw => ?_)
  · simp only [List.mem_reverse, List.mem_cons, not_or]; exact ⟨hab, haQ⟩
  · rw [hh, Option.some.injEq]
    simp only [List.mem_reverse, List.mem_cons] at hw
    rcases hw with rfl | hw
    · simp only [hnab, false_iff]; intro h; exact hbQ (h ▸ hyQ)
    · rw [ha w hw]; exact eq_comm
theorem S9C_wl_len {V : Type*} (Q : List V) (a b : V) : (a :: (b :: Q).reverse).length = Q.length + 2 := by
  simp
theorem S9C_wl_idx {V : Type*} {Q : List V} (hnd : Q.Nodup) (a b w : V) (hw : w ∈ Q) :
    ∃ i, (a :: (b :: Q).reverse)[i]? = some w ∧ 1 ≤ i ∧ i ≤ Q.length ∧
      (i = 1 ↔ Q.getLast? = some w) ∧ (i = Q.length ↔ Q.head? = some w) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
  refine ⟨Q.length - j, ?_, by omega, by omega, ?_, ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i, Q.length - j = i + 1 := ⟨Q.length - j - 1, by omega⟩
    rw [hi, List.getElem?_cons_succ, List.getElem?_reverse (by simp; omega)]
    simp only [List.length_cons]
    rw [show Q.length + 1 - 1 - i = j + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_eq_getElem hj]
  · rw [S9C_last_iff_idx hnd j hj]; omega
  · rw [S9C_head_iff_idx hnd j hj]; omega
theorem S9C_wl_mem {V : Type*} (Q : List V) (a b : V) (i : ℕ) (v : V) (h1 : 1 ≤ i) (h2 : i ≤ Q.length)
    (h : (a :: (b :: Q).reverse)[i]? = some v) : v ∈ Q := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [List.getElem?_cons_succ, List.getElem?_reverse (by simp; omega)] at h
  simp only [List.length_cons] at h
  rw [show Q.length + 1 - 1 - k = (Q.length - 1 - k) + 1 by omega, List.getElem?_cons_succ] at h
  exact List.mem_of_getElem? h
theorem S9C_wl_zero {V : Type*} (Q : List V) (a b : V) : (a :: (b :: Q).reverse)[0]? = some a := rfl
theorem S9C_wl_one {V : Type*} {Q : List V} (a b y : V) (hy : Q.getLast? = some y) :
    (a :: (b :: Q).reverse)[1]? = some y := by
  rw [List.getElem?_cons_succ, ← List.head?_eq_getElem?, List.head?_reverse]
  exact S9C_getLast_cons b y hy
theorem S9C_wl_two {V : Type*} {Q : List V} (h2 : Q.length = 2) (a b x : V) (hx : Q.head? = some x) :
    (a :: (b :: Q).reverse)[2]? = some x := by
  match Q, h2, hx with
  | [p, q], _, hx => simp at hx; subst hx; simp
theorem S9C_compl_adj_iff {V : Type*} {G : SimpleGraph V} {u w : V} (h : u ≠ w) :
    Gᶜ.Adj u w ↔ ¬ G.Adj u w := by
  rw [SimpleGraph.compl_adj]; exact ⟨fun h => h.2, fun h' => ⟨h, h'⟩⟩
theorem S9C_pair_adj {V : Type*} {H : SimpleGraph V} {Q : List V} (hQ : IsInducedPath H Q)
    (h2 : Q.length = 2) {x y : V} (hx : Q.head? = some x) (hy : Q.getLast? = some y) : H.Adj x y := by
  match Q, h2, hx, hy with
  | [a, b], _, hx, hy =>
    simp at hx hy; subst hx; subst hy
    have := (hQ.2.2 ⟨0, by simp⟩ ⟨1, by simp⟩).mpr (Or.inl rfl)
    simpa using this
theorem S9C_ends_ne {V : Type*} {H : SimpleGraph V} {Q : List V} (hQ : IsInducedPath H Q)
    (h2 : 2 ≤ Q.length) {x y : V} (hx : Q.head? = some x) (hy : Q.getLast? = some y) : x ≠ y := by
  intro hxy; subst hxy
  rw [List.head?_eq_getElem?] at hx
  rw [List.getLast?_eq_getElem?] at hy
  rw [List.getElem?_eq_getElem (by omega)] at hx hy
  have := hQ.2.1.getElem_inj_iff.mp ((Option.some.inj hx).trans (Option.some.inj hy).symm)
  omega
theorem S9C_len2_mem {V : Type*} {Q : List V} (h2 : Q.length = 2) {x y : V} (hx : Q.head? = some x)
    (hy : Q.getLast? = some y) (v : V) (hv : v ∈ Q) : v = x ∨ v = y := by
  match Q, h2, hx, hy with
  | [a, b], _, hx, hy => simp at hx hy hv; subst hx; subst hy; exact hv
theorem S9C_head_some {V : Type*} {Q : List V} (h : Q ≠ []) : ∃ x, Q.head? = some x := by
  cases Q with
  | nil => exact absurd rfl h
  | cons a t => exact ⟨a, rfl⟩
theorem S9C_last_some {V : Type*} {Q : List V} (h : Q ≠ []) : ∃ x, Q.getLast? = some x :=
  ⟨Q.getLast h, List.getLast?_eq_getLast h⟩
theorem S9C_berge_compl {V : Type*} {G : SimpleGraph V} (hG : IsBerge G) : IsBerge Gᶜ :=
  ⟨hG.2, by simpa using hG.1⟩
theorem S9C_wleap {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : IsBerge G)
    (F : Finset V) (hF : (G.induce (F : Set V)).Connected)
    {Q : List V} (hQ : IsInducedPath Gᶜ Q) (hQe : Even Q.length) {a b x y : V}
    (hx : Q.head? = some x) (hy : Q.getLast? = some y) (haQ : a ∉ Q) (hbQ : b ∉ Q) (hab : a ≠ b)
    (hGab : G.Adj a b)
    (ha : ∀ w ∈ Q, (¬ G.Adj a w ↔ w = y)) (hb : ∀ w ∈ Q, (¬ G.Adj b w ↔ w = x))
    (haF : a ∉ F) (hbF : b ∉ F) (haF' : ∀ f ∈ F, ¬ G.Adj a f) (hbF' : ∀ f ∈ F, ¬ G.Adj b f)
    (hQF : ∀ w ∈ Q, w ∉ F) (hint : ∀ w ∈ Q, ∃ f ∈ F, G.Adj w f) :
    (∃ g1 ∈ F, ∃ g2 ∈ F, g1 ≠ g2 ∧ G.Adj g1 g2 ∧ (∀ w ∈ Q, (Gᶜ.Adj g1 w ↔ w = y)) ∧
        (∀ w ∈ Q, (Gᶜ.Adj g2 w ↔ w = x))) ∨
    (Q.length = 2 ∧ ∃ R : List V, IsInducedPath G R ∧ Even R.length ∧ R.head? = some y ∧
        R.getLast? = some x ∧ ∀ (i : ℕ) (v : V), R[i]? = some v → 0 < i → i + 1 < R.length → v ∈ F) := by
  have hGc := S9C_berge_compl hG
  have hQ2 : 2 ≤ Q.length := by
    have := List.length_pos_iff.mpr hQ.1
    obtain ⟨r, hr⟩ := hQe; omega
  have ha' : ∀ w ∈ Q, (Gᶜ.Adj a w ↔ w = y) := fun w hw => by
    rw [S9C_compl_adj_iff (fun h => haQ (by rw [h]; exact hw))]; exact ha w hw
  have hb' : ∀ w ∈ Q, (Gᶜ.Adj b w ↔ w = x) := fun w hw => by
    rw [S9C_compl_adj_iff (fun h => hbQ (by rw [h]; exact hw))]; exact hb w hw
  have hP := S9C_wpath hQ hx hy haQ hbQ hab (by simp [SimpleGraph.compl_adj, hGab]) ha' hb'
  have hlast : (a :: (b :: Q).reverse).getLast? = some b := by
    rw [List.getLast?_cons, List.getLast?_reverse]; simp
  have hcon : ((Gᶜ)ᶜ.induce (F : Set V)).Connected := by simpa using hF
  have hW := SPGT.RR.wonderful_lists (G := Gᶜ) hGc hcon hP
    (by rw [S9C_wl_len]; exact hQe.add even_two)
    (fun v hv => by
      simp only [List.mem_cons, List.mem_reverse] at hv
      rcases hv with rfl | rfl | hv
      · exact haF
      · exact hbF
      · exact hQF v hv)
    (S9C_wl_zero Q a b) hlast
    (fun f hf => (S9C_compl_adj_iff (fun h => haF (by rw [h]; exact hf))).mpr (haF' f hf))
    (fun f hf => (S9C_compl_adj_iff (fun h => hbF (by rw [h]; exact hf))).mpr (hbF' f hf))
  have hlen := S9C_wl_len Q a b
  rcases hW with ⟨i, u, w, hu, hw, hcu, hcw⟩ | ⟨h6, g, hg, g', hg', hne, hnadj, hA, hB⟩ |
      ⟨h4, R, hR, hRe, ⟨v1, v2, h1, h2, hR1, hR2⟩, hRF⟩
  · exfalso
    have hi1 := (List.getElem?_eq_some_iff.mp hw).1
    rw [hlen] at hi1
    by_cases hi0 : i = 0
    · subst hi0
      have hwQ := S9C_wl_mem Q a b 1 w le_rfl (by omega) hw
      obtain ⟨f, hf, hwf⟩ := hint w hwQ
      exact (hcw f hf).2 hwf
    · have huQ := S9C_wl_mem Q a b i u (by omega) (by omega) hu
      obtain ⟨f, hf, huf⟩ := hint u huQ
      exact (hcu f hf).2 huf
  · left
    have hgg : G.Adj g g' := by
      by_contra h; exact hnadj ((S9C_compl_adj_iff hne).mpr h)
    refine ⟨g, hg, g', hg', hne, hgg, fun w hw => ?_, fun w hw => ?_⟩
    · obtain ⟨i, hi, hi1, hi2, hl1, -⟩ := S9C_wl_idx hQ.2.1 a b w hw
      rw [hA i w hi, hlen]
      rw [hy, Option.some.injEq] at hl1
      constructor
      · intro h; exact (hl1.mp (by omega)).symm
      · intro h; exact Or.inr (Or.inl (hl1.mpr h.symm))
    · obtain ⟨i, hi, hi1, hi2, -, hl2⟩ := S9C_wl_idx hQ.2.1 a b w hw
      rw [hB i w hi, hlen]
      rw [hx, Option.some.injEq] at hl2
      constructor
      · intro h; exact (hl2.mp (by omega)).symm
      · intro h; exact Or.inr (Or.inl (by have := hl2.mpr h.symm; omega))
  · right
    have hQl : Q.length = 2 := by omega
    have e1 := S9C_wl_one a b y hy
    have e2 := S9C_wl_two hQl a b x hx
    rw [e1, Option.some.injEq] at h1
    rw [e2, Option.some.injEq] at h2
    subst h1; subst h2
    exact ⟨hQl, R, by simpa using hR, hRe, hR1, hR2, fun i v hv h0 h1 => hRF i v hv h0 h1⟩
theorem S9C_nocommon {V : Type*} {G : SimpleGraph V} (hG : IsBerge G) {Qs : List V}
    (hQs : IsInducedPath Gᶜ Qs) (hse : Even Qs.length)
    {xs ys g1 g2 q : V} (hx : Qs.head? = some xs) (hy : Qs.getLast? = some ys)
    (hg1Q : g1 ∉ Qs) (hg2Q : g2 ∉ Qs) (hqQ : q ∉ Qs) (h12 : g1 ≠ g2) (hq1 : q ≠ g1) (hq2 : q ≠ g2)
    (hgg : G.Adj g1 g2) (h1 : ∀ w ∈ Qs, (Gᶜ.Adj g1 w ↔ w = ys)) (h2 : ∀ w ∈ Qs, (Gᶜ.Adj g2 w ↔ w = xs))
    (hqc : ∀ w ∈ Qs, G.Adj q w) (hq1' : ¬ G.Adj q g1) (hq2' : ¬ G.Adj q g2) : False := by
  have H := S9C_hole3 (H := Gᶜ) hG.2 Qs.reverse (S9C_ipr hQs) g1 g2 q (by simpa using hg1Q)
    (by simpa using hg2Q) (by simpa using hqQ) h12 hq1.symm hq2.symm
    (fun v hv => by
      rw [List.mem_reverse] at hv
      rw [List.head?_reverse, hy, h1 v hv, Option.some.injEq]; exact eq_comm)
    (fun v hv => by
      rw [List.mem_reverse] at hv
      rw [List.getLast?_reverse, hx, h2 v hv, Option.some.injEq]; exact eq_comm)
    (fun v hv => by
      rw [List.mem_reverse] at hv
      rw [SimpleGraph.compl_adj]; exact fun h => h.2 (hqc v hv))
    ⟨hq1, hq1'⟩ ⟨hq2, hq2'⟩ (fun h => h.2 hgg)
  rw [List.length_reverse] at H
  have := Nat.even_add.mp H
  exact absurd (this.mp hse) (by decide)
theorem S9C_short_contra {V : Type*} {G : SimpleGraph V} (hG : IsBerge G) (F : Finset V)
    {R : List V} (hR : IsInducedPath G R) (hRe : Even R.length) {x y v : V}
    (hy : R.head? = some y) (hx : R.getLast? = some x) (hxy : x ≠ y) (hnxy : ¬ G.Adj y x)
    (hRF : ∀ (i : ℕ) (u : V), R[i]? = some u → 0 < i → i + 1 < R.length → u ∈ F)
    (hvF : v ∉ F) (hvx : v ≠ x) (hvy : v ≠ y) (hvx' : G.Adj v x) (hvy' : G.Adj v y)
    (hvF' : ∀ f ∈ F, ¬ G.Adj v f) : False := by
  have hpos : 0 < R.length := List.length_pos_iff.mpr hR.1
  have hne1 : R.length ≠ 1 := by
    intro h1
    match R, h1, hy, hx with
    | [a], _, hy, hx => simp at hy hx; exact hxy (hx.symm.trans hy)
  have hne2 : R.length ≠ 2 := fun h2 => hnxy (S9C_pair_adj hR h2 hy hx)
  have hIP := SPGT.RR.IP_of_isInducedPath hR v
  have hmidF : ∀ t, 0 < t → t < R.length - 1 → R.getD t v ∈ F := fun t h0 h1 =>
    hRF t _ (SPGT.RR.getElem?_getD_of_lt v (by omega)) h0 (by omega)
  have hE := SPGT.RR.apex_even (H := G) hG.1 hIP (by omega) v
    (fun t ht h => by
      rcases Nat.eq_zero_or_pos t with rfl | h0
      · exact hvy (h.trans (S9C_head_getD R v y hy))
      · rcases (show t = R.length - 1 ∨ t < R.length - 1 by omega) with rfl | h1
        · exact hvx (h.trans (S9C_last_getD R v x hx))
        · exact hvF (h ▸ hmidF t h0 h1))
    (by rw [S9C_head_getD R v y hy]; exact hvy')
    (by rw [S9C_last_getD R v x hx]; exact hvx')
    (fun t h0 h1 => hvF' _ (hmidF t h0 h1))
  obtain ⟨r, hr⟩ := hRe
  obtain ⟨s, hs⟩ := hE
  omega
theorem S9C_ip4 {V : Type*} {G : SimpleGraph V} {p0 p1 p2 p3 : V} (h : IsInducedPath G [p0, p1, p2, p3]) :
    G.Adj p0 p1 ∧ G.Adj p2 p3 ∧ ¬ G.Adj p0 p2 ∧ ¬ G.Adj p1 p3 ∧ p1 ≠ p2 := by
  have e := h.2.2
  have a01 := (e ⟨0, by simp⟩ ⟨1, by simp⟩).mpr (by simp)
  have a23 := (e ⟨2, by simp⟩ ⟨3, by simp⟩).mpr (by simp)
  have n02 : ¬ G.Adj p0 p2 := fun hh => by
    have := (e ⟨0, by simp⟩ ⟨2, by simp⟩).mp (by simpa using hh); simp at this
  have n13 : ¬ G.Adj p1 p3 := fun hh => by
    have := (e ⟨1, by simp⟩ ⟨3, by simp⟩).mp (by simpa using hh); simp at this
  have hnd := h.2.1
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  exact ⟨by simpa using a01, by simpa using a23, n02, n13, hnd.2.1.1⟩
theorem S9C_core4 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : IsBerge G)
    (F : Finset V) (hF : (G.induce (F : Set V)).Connected)
    {a b : V} (hab : a ≠ b) (hGab : G.Adj a b) (haF : a ∉ F) (hbF : b ∉ F)
    (haF' : ∀ f ∈ F, ¬ G.Adj a f) (hbF' : ∀ f ∈ F, ¬ G.Adj b f)
    {Qs Qo : List V} (hQs : IsInducedPath Gᶜ Qs) (hQo : IsInducedPath Gᶜ Qo) (hse : Even Qs.length)
    (hoe : Even Qo.length) (hs4 : Qs.length ≠ 2)
    {xs ys xo yo : V} (hxs : Qs.head? = some xs) (hys : Qs.getLast? = some ys)
    (hxo : Qo.head? = some xo) (hyo : Qo.getLast? = some yo)
    (haQs : a ∉ Qs) (hbQs : b ∉ Qs) (haQo : a ∉ Qo) (hbQo : b ∉ Qo)
    (hsa : ∀ w ∈ Qs, (¬ G.Adj a w ↔ w = ys)) (hsb : ∀ w ∈ Qs, (¬ G.Adj b w ↔ w = xs))
    (hoa : ∀ w ∈ Qo, (¬ G.Adj a w ↔ w = yo)) (hob : ∀ w ∈ Qo, (¬ G.Adj b w ↔ w = xo))
    (hFs : ∀ w ∈ Qs, w ∉ F) (hFo : ∀ w ∈ Qo, w ∉ F) (hdisj : ∀ w ∈ Qo, w ∉ Qs)
    (hcomp : ∀ u ∈ Qs, ∀ w ∈ Qo, G.Adj u w)
    (hints : ∀ w ∈ Qs, ∃ f ∈ F, G.Adj w f) :
    ∃ g1 ∈ F, ∃ g2 ∈ F, g1 ≠ g2 ∧ G.Adj g1 g2 ∧ (∀ w ∈ Qs, (Gᶜ.Adj g1 w ↔ w = ys)) ∧
      (∀ w ∈ Qs, (Gᶜ.Adj g2 w ↔ w = xs)) ∧
      (((∀ w ∈ Qo, (Gᶜ.Adj g1 w ↔ w = yo)) ∧ (∀ w ∈ Qo, (Gᶜ.Adj g2 w ↔ w = xo))) ∨
       ((∀ w ∈ Qo, (Gᶜ.Adj g1 w ↔ w = xo)) ∧ (∀ w ∈ Qo, (Gᶜ.Adj g2 w ↔ w = yo)))) := by
  rcases S9C_wleap hG F hF hQs hse hxs hys haQs hbQs hab hGab hsa hsb haF hbF haF' hbF' hFs hints with
    ⟨g1, hg1, g2, hg2, h12, hgg, h1, h2⟩ | ⟨hl2, -⟩
  swap; · exact absurd hl2 hs4
  refine ⟨g1, hg1, g2, hg2, h12, hgg, h1, h2, ?_⟩
  have hcon : (G.induce ((({g1, g2} : Finset V)) : Set V)).Connected := by
    rw [Finset.coe_pair]; exact SimpleGraph.induce_pair_connected_of_adj hgg
  have hg1o : g1 ∉ Qo := fun h => hFo g1 h hg1
  have hg2o : g2 ∉ Qo := fun h => hFo g2 h hg2
  have hinto : ∀ w ∈ Qo, ∃ f ∈ ({g1, g2} : Finset V), G.Adj w f := by
    intro w hw
    by_contra hc
    push_neg at hc
    exact S9C_nocommon hG hQs hse hxs hys (fun h => hFs g1 h hg1) (fun h => hFs g2 h hg2)
      (hdisj w hw) h12 (fun h => hFo w hw (h ▸ hg1)) (fun h => hFo w hw (h ▸ hg2)) hgg h1 h2
      (fun u hu => (hcomp u hu w hw).symm) (hc g1 (by simp)) (hc g2 (by simp))
  have hpair : ∀ v, v ∈ ({g1, g2} : Finset V) → v = g1 ∨ v = g2 := fun v hv => by simpa using hv
  rcases S9C_wleap hG {g1, g2} hcon hQo hoe hxo hyo haQo hbQo hab hGab hoa hob
      (fun h => haF (by rcases hpair a h with rfl | rfl <;> assumption))
      (fun h => hbF (by rcases hpair b h with rfl | rfl <;> assumption))
      (fun f hf => by rcases hpair f hf with rfl | rfl <;> [exact haF' _ hg1; exact haF' _ hg2])
      (fun f hf => by rcases hpair f hf with rfl | rfl <;> [exact hbF' _ hg1; exact hbF' _ hg2])
      (fun w hw h => by rcases hpair w h with rfl | rfl <;> [exact hg1o hw; exact hg2o hw])
      hinto with
    ⟨k1, hk1, k2, hk2, hk12, -, e1, e2⟩ | ⟨hl2, R, hR, hRe, hRh, hRl, hRF⟩
  · rcases hpair k1 hk1 with rfl | rfl <;> rcases hpair k2 hk2 with rfl | rfl
    · exact absurd rfl hk12
    · exact Or.inl ⟨e1, e2⟩
    · exact Or.inr ⟨e2, e1⟩
    · exact absurd rfl hk12
  · 
    have hxy : xo ≠ yo := S9C_ends_ne hQo (by omega) hxo hyo
    have hcxy : Gᶜ.Adj xo yo := S9C_pair_adj hQo hl2 hxo hyo
    have hpos : 0 < R.length := List.length_pos_iff.mpr hR.1
    have hne1 : R.length ≠ 1 := by
      intro h1
      match R, h1, hRh, hRl with
      | [r], _, hy, hx => simp at hy hx; exact hxy (hx.symm.trans hy)
    have hne2 : R.length ≠ 2 := fun h2 => hcxy.2 (S9C_pair_adj hR h2 hRh hRl).symm
    have hR4 : R.length = 4 := by
      by_contra h4
      obtain ⟨r, hr⟩ := hRe
      have hl6 : 6 ≤ R.length := by omega
      have m : ∀ t (h0 : 0 < t) (h1 : t < 4), R[t]'(by omega) = g1 ∨ R[t]'(by omega) = g2 := fun t h0 h1 =>
        hpair _ (hRF t _ (List.getElem?_eq_getElem (by omega)) h0 (by omega))
      have inj : ∀ s t (hs : s < R.length) (ht : t < R.length), R[s] = R[t] → s = t :=
        fun s t hs ht h => hR.2.1.getElem_inj_iff.mp h
      rcases m 1 (by omega) (by omega) with h1 | h1 <;> rcases m 2 (by omega) (by omega) with h2 | h2 <;>
        rcases m 3 (by omega) (by omega) with h3 | h3
      all_goals first
        | exact absurd (inj 1 2 (by omega) (by omega) (h1.trans h2.symm)) (by omega)
        | exact absurd (inj 1 3 (by omega) (by omega) (h1.trans h3.symm)) (by omega)
        | exact absurd (inj 2 3 (by omega) (by omega) (h2.trans h3.symm)) (by omega)
    match R, hR4, hR, hRh, hRl, hRF with
    | [p0, r1, r2, p3], _, hR, hRh, hRl, hRF =>
      simp only [List.head?_cons, Option.some.injEq] at hRh
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hRl
      subst p0; subst p3
      obtain ⟨a01, a23, n02, n13, h12'⟩ := S9C_ip4 hR
      have hr1 := hpair r1 (hRF 1 r1 rfl (by omega) (by simp))
      have hr2 := hpair r2 (hRF 2 r2 rfl (by omega) (by simp))
      have hr1F : r1 ∈ F := by rcases hr1 with rfl | rfl <;> assumption
      have hr2F : r2 ∈ F := by rcases hr2 with rfl | rfl <;> assumption
      have hxoF : xo ∉ F := hFo xo (List.mem_of_head? hxo)
      have hyoF : yo ∉ F := hFo yo (List.mem_of_getLast? hyo)
      have er1 : ∀ w ∈ Qo, (Gᶜ.Adj r1 w ↔ w = xo) := fun w hw => by
        rcases S9C_len2_mem hl2 hxo hyo w hw with rfl | rfl
        · simp only [iff_true]
          exact (S9C_compl_adj_iff (fun h => hxoF (by rw [← h]; exact hr1F))).mpr n13
        · simp only [hxy.symm, iff_false]
          exact fun h => h.2 a01.symm
      have er2 : ∀ w ∈ Qo, (Gᶜ.Adj r2 w ↔ w = yo) := fun w hw => by
        rcases S9C_len2_mem hl2 hxo hyo w hw with rfl | rfl
        · simp only [hxy, iff_false]
          exact fun h => h.2 a23
        · simp only [iff_true]
          exact (S9C_compl_adj_iff (fun h => hyoF (by rw [← h]; exact hr2F))).mpr (fun h => n02 h.symm)
      rcases hr1 with rfl | rfl <;> rcases hr2 with rfl | rfl
      · exact absurd rfl h12'
      · exact Or.inr ⟨er1, er2⟩
      · exact Or.inl ⟨er2, er1⟩
      · exact absurd rfl h12'
theorem S9C_clear {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : IsBerge G)
    (F : Finset V) (hF : (G.induce (F : Set V)).Connected)
    {a b : V} (hab : a ≠ b) (hGab : G.Adj a b) (haF : a ∉ F) (hbF : b ∉ F)
    (haF' : ∀ f ∈ F, ¬ G.Adj a f) (hbF' : ∀ f ∈ F, ¬ G.Adj b f)
    {Qa Qb : List V} (hQa : IsInducedPath Gᶜ Qa) (hae : Even Qa.length) {xa ya : V}
    (hxa : Qa.head? = some xa) (hya : Qa.getLast? = some ya) (haQa : a ∉ Qa) (hbQa : b ∉ Qa)
    (hsa : ∀ w ∈ Qa, (¬ G.Adj a w ↔ w = ya)) (hsb : ∀ w ∈ Qa, (¬ G.Adj b w ↔ w = xa))
    (hFa : ∀ w ∈ Qa, w ∉ F) (hinta : ∀ w ∈ Qa, ∃ f ∈ F, G.Adj w f)
    (hFb : ∀ w ∈ Qb, w ∉ F) (hdisj : ∀ w ∈ Qb, w ∉ Qa) (hcomp : ∀ u ∈ Qa, ∀ w ∈ Qb, G.Adj u w) :
    ∀ w ∈ Qb, ∃ f ∈ F, G.Adj w f := by
  intro w hw
  by_contra hc
  push_neg at hc
  rcases S9C_wleap hG F hF hQa hae hxa hya haQa hbQa hab hGab hsa hsb haF hbF haF' hbF' hFa hinta with
    ⟨g1, hg1, g2, hg2, h12, hgg, h1, h2⟩ | ⟨hl2, R, hR, hRe, hRh, hRl, hRF⟩
  · exact S9C_nocommon hG hQa hae hxa hya (fun h => hFa g1 h hg1) (fun h => hFa g2 h hg2)
      (hdisj w hw) h12 (fun h => hFb w hw (h ▸ hg1)) (fun h => hFb w hw (h ▸ hg2)) hgg h1 h2
      (fun u hu => (hcomp u hu w hw).symm) (hc g1 hg1) (hc g2 hg2)
  · have hxy : xa ≠ ya := S9C_ends_ne hQa (by omega) hxa hya
    have hcxy : Gᶜ.Adj xa ya := S9C_pair_adj hQa hl2 hxa hya
    have hxm : xa ∈ Qa := List.mem_of_head? hxa
    have hym : ya ∈ Qa := List.mem_of_getLast? hya
    exact S9C_short_contra hG F hR hRe hRh hRl hxy (fun h => hcxy.2 h.symm) hRF (hFb w hw)
      (fun h => hdisj w hw (h ▸ hxm)) (fun h => hdisj w hw (h ▸ hym))
      (hcomp xa hxm w hw).symm (hcomp ya hym w hw).symm hc
theorem S9C_tri_prop (A1 B1 A2 B2 X1 Y1 X2 Y2 : Prop) (t1 : (X1 ∧ B1) ∨ (X1 ∧ B2) ∨ (B1 ∧ B2))
    (t2 : (Y1 ∧ A1) ∨ (Y1 ∧ A2) ∨ (A1 ∧ A2)) (t3 : (X2 ∧ B1) ∨ (X2 ∧ A2) ∨ (B1 ∧ A2))
    (t4 : (Y2 ∧ A1) ∨ (Y2 ∧ B2) ∨ (A1 ∧ B2)) :
    ((A1 ∧ B1) ∨ (A2 ∧ B2)) ∧ (¬ A1 → ¬ Y1 → False) ∧ (¬ B1 → ¬ X1 → False) ∧
    (¬ A1 → ¬ Y2 → False) ∧ (¬ B1 → ¬ X2 → False) ∧ (¬ A2 → ¬ Y1 → False) ∧
    (¬ B2 → ¬ X1 → False) ∧ (¬ A2 → ¬ X2 → False) ∧ (¬ B2 → ¬ Y2 → False) ∧
    (¬ X1 → ¬ Y1 → A1 ∧ B1 ∧ A2 ∧ B2) ∧ (¬ X2 → ¬ Y2 → A1 ∧ B1 ∧ A2 ∧ B2) := by
  tauto
theorem S9C_ip2 {V : Type*} {G : SimpleGraph V} {r1 r2 : V} (h12 : r1 ≠ r2) (hadj : G.Adj r1 r2) :
    IsInducedPath G [r1, r2] := by
  refine ⟨by simp, by simp [h12], fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [hadj, hadj.symm]
theorem S9C_mk_out3 {V : Type*} {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V} {F : Set V}
    {a b r1 r2 : V} (ha : P₁.head? = some a) (hb : P₁.getLast? = some b) (hr1F : r1 ∈ F) (hr2F : r2 ∈ F)
    (h12 : r1 ≠ r2) (hadj : G.Adj r1 r2)
    (i1 : ∀ w, (w ∈ P₂ ∨ w ∈ Q₁ ∨ w ∈ Q₂) → (G.Adj r1 w ↔ G.Adj a w))
    (i2 : ∀ w, (w ∈ P₂ ∨ w ∈ Q₁ ∨ w ∈ Q₂) → (G.Adj r2 w ↔ G.Adj b w))
    (hP : ∀ u ∈ P₁, ¬ G.Adj r1 u ∧ ¬ G.Adj r2 u) : KnotOutcome3 G P₁ P₂ Q₁ Q₂ F := by
  refine ⟨[r1, r2], a, b, r1, r2, ha, hb, S9C_ip2 h12 hadj, by simp, ?_, rfl, rfl, i1, i2, ?_, ?_⟩
  · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> assumption
  · intro v hv h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> contradiction
  · intro v hv u hu hvu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact absurd hvu (hP u hu).1
    · exact absurd hvu (hP u hu).2
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G) (P₁ P₂ Q₁ Q₂ : List V) (hK : IsKnot G P₁ P₂ Q₁ Q₂)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (F : Set V) (hFconn : StrongPerfectGraph.Main.IsConnectedSet G F)
    (hFdisj : Disjoint F (knotVerts P₁ P₂ Q₁ Q₂))
    (hFnl : ¬ IsLocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G (knotVerts P₁ P₂ Q₁ Q₂) F))
    (hP : P₁.length = 2 ∧ P₂.length = 2) (hQ : ¬ (Q₁.length = 2 ∧ Q₂.length = 2))
    (hX : (∀ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V, P₁.head? = some a₁ → P₁.getLast? = some b₁ →
        P₂.head? = some a₂ → P₂.getLast? = some b₂ → Q₁.head? = some x₁ → Q₁.getLast? = some y₁ →
        Q₂.head? = some x₂ → Q₂.getLast? = some y₂ →
        ((x₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (x₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v})) ∧
        ((y₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (y₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v})) ∧
        ((x₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (x₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v})) ∧
        ((y₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (y₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v})))) :
    (∃ f ∈ F, ResolvesKnot G P₁ P₂ Q₁ Q₂ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ G.Adj f v}) ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome2 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome3 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome4 G A B C D F) P₁ P₂ Q₁ Q₂
  := by
  classical
  have h91 := knot_odd_lengths G hG P₁ P₂ Q₁ Q₂ hK
  obtain ⟨i1, i2, i3, i4, d1, d2, d3, l1, l2, l3, l4, e1, e2, k1, k2, k3, k4⟩ := id hK
  obtain ⟨a₁, b₁, rfl⟩ := List.length_eq_two.mp hP.1
  obtain ⟨a₂, b₂, rfl⟩ := List.length_eq_two.mp hP.2
  obtain ⟨x₁, hx1⟩ := S9C_head_some i3.1
  obtain ⟨y₁, hy1⟩ := S9C_last_some i3.1
  obtain ⟨x₂, hx2⟩ := S9C_head_some i4.1
  obtain ⟨y₂, hy2⟩ := S9C_last_some i4.1
  have hx1m : x₁ ∈ Q₁ := List.mem_of_head? hx1
  have hy1m : y₁ ∈ Q₁ := List.mem_of_getLast? hy1
  have hx2m : x₂ ∈ Q₂ := List.mem_of_head? hx2
  have hy2m : y₂ ∈ Q₂ := List.mem_of_getLast? hy2
  have p11 := (k1 a₁ b₁ x₁ y₁ rfl rfl hx1 hy1).2
  have p12 := (k2 a₁ b₁ x₂ y₂ rfl rfl hx2 hy2).2
  have p21 := (k3 a₂ b₂ x₁ y₁ rfl rfl hx1 hy1).2
  have p22' := (k4 a₂ b₂ y₂ x₂ rfl rfl (by rw [List.head?_reverse]; exact hy2)
    (by rw [List.getLast?_reverse]; exact hx2)).2
  have p22 : ∀ w ∈ Q₂, (¬ G.Adj a₂ w ↔ w = x₂) ∧ (¬ G.Adj b₂ w ↔ w = y₂) :=
    fun w hw => p22' w (List.mem_reverse.mpr hw)
  have hev : ∀ Q : List V, 2 ≤ Q.length → Odd (Q.length - 1) → Even Q.length := fun Q h2 ho => by
    obtain ⟨k, hk⟩ := ho; exact ⟨k + 1, by omega⟩
  have hQ1e := hev Q₁ l3 h91.1.2.2.1
  have hQ2e := hev Q₂ l4 h91.1.2.2.2
  have hGab1 : G.Adj a₁ b₁ := S9C_pair_adj i1 rfl rfl rfl
  have hGab2 : G.Adj a₂ b₂ := S9C_pair_adj i2 rfl rfl rfl
  have hK : ∀ v, (v ∈ [a₁, b₁] ∨ v ∈ [a₂, b₂] ∨ v ∈ Q₁ ∨ v ∈ Q₂) →
      v ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ := fun v h => h
  have hFK : ∀ f ∈ F, ∀ v, (v ∈ [a₁, b₁] ∨ v ∈ [a₂, b₂] ∨ v ∈ Q₁ ∨ v ∈ Q₂) → f ≠ v :=
    fun f hf v hv h => Set.disjoint_left.mp hFdisj hf (h ▸ hK v hv)
  have ma1 : a₁ ∈ [a₁, b₁] := by simp
  have mb1 : b₁ ∈ [a₁, b₁] := by simp
  have ma2 : a₂ ∈ [a₂, b₂] := by simp
  have mb2 : b₂ ∈ [a₂, b₂] := by simp
  have hX' := hX a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ rfl rfl rfl rfl hx1 hy1 hx2 hy2
  have T := S9C_tri_prop _ _ _ _ _ _ _ _ hX'.1 hX'.2.1 hX'.2.2.1 hX'.2.2.2
  have memN : ∀ v, v ∈ {v | v ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} →
      ∀ f ∈ F, ¬ G.Adj f v := fun v h => h.2
  have step1 : (∀ w ∈ Q₁, ∃ f ∈ F, G.Adj w f) ∨ (∀ w ∈ Q₂, ∃ f ∈ F, G.Adj w f) := by
    by_contra hc
    push_neg at hc
    obtain ⟨⟨w1, hw1, hn1⟩, ⟨w2, hw2, hn2⟩⟩ := hc
    apply hFnl
    have nS : ∀ v ∈ attachments G (knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂) F,
        v ∉ {v | v ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} := by
      intro v hv hS
      obtain ⟨-, f, hf, hvf⟩ := hv
      exact memN v hS f hf hvf.symm
    refine ⟨fun v hv => hv.1, ?_, ?_, ?_, ?_⟩
    · rcases T.1 with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · left; intro v hv hva
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with h | h <;> rw [h] at hva
        · exact nS _ hva hA
        · exact nS _ hva hB
      · right; intro v hv hva
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with h | h <;> rw [h] at hva
        · exact nS _ hva hA
        · exact nS _ hva hB
    · intro h; obtain ⟨-, f, hf, hwf⟩ := h w1 hw1; exact hn1 f hf hwf
    · intro h; obtain ⟨-, f, hf, hwf⟩ := h w2 hw2; exact hn2 f hf hwf
    · intro u hu w hw hu' hw'
      by_contra hnadj
      have nu := nS u hu
      have nw := nS w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
      rcases hu' with (h | h) | (h | h) <;> rw [h] at nu hnadj <;> rcases hw' with hw' | hw'
      · rw [(p11 w hw').1.mp hnadj] at nw; exact T.2.1 nu nw
      · rw [(p12 w hw').1.mp hnadj] at nw; exact T.2.2.2.1 nu nw
      · rw [(p11 w hw').2.mp hnadj] at nw; exact T.2.2.1 nu nw
      · rw [(p12 w hw').2.mp hnadj] at nw; exact T.2.2.2.2.1 nu nw
      · rw [(p21 w hw').1.mp hnadj] at nw; exact T.2.2.2.2.2.1 nu nw
      · rw [(p22 w hw').1.mp hnadj] at nw; exact T.2.2.2.2.2.2.2.1 nu nw
      · rw [(p21 w hw').2.mp hnadj] at nw; exact T.2.2.2.2.2.2.1 nu nw
      · rw [(p22 w hw').2.mp hnadj] at nw; exact T.2.2.2.2.2.2.2.2.1 nu nw
  have hN : (∀ f ∈ F, ¬ G.Adj f a₁) ∧ (∀ f ∈ F, ¬ G.Adj f b₁) ∧ (∀ f ∈ F, ¬ G.Adj f a₂) ∧
      (∀ f ∈ F, ¬ G.Adj f b₂) := by
    have nA : ∀ w, (∃ f ∈ F, G.Adj w f) →
        w ∉ {v | v ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} := by
      rintro w ⟨f, hf, hwf⟩ hS; exact memN w hS f hf hwf.symm
    rcases step1 with h | h
    · obtain ⟨A1, B1, A2, B2⟩ := T.2.2.2.2.2.2.2.2.2.1 (nA x₁ (h x₁ hx1m)) (nA y₁ (h y₁ hy1m))
      exact ⟨memN _ A1, memN _ B1, memN _ A2, memN _ B2⟩
    · obtain ⟨A1, B1, A2, B2⟩ := T.2.2.2.2.2.2.2.2.2.2 (nA x₂ (h x₂ hx2m)) (nA y₂ (h y₂ hy2m))
      exact ⟨memN _ A1, memN _ B1, memN _ A2, memN _ B2⟩
  obtain ⟨Na1, Nb1, Na2, Nb2⟩ := hN
  set F' : Finset V := F.toFinset with hF'
  have hmem : ∀ f, f ∈ F' ↔ f ∈ F := fun f => Set.mem_toFinset
  have hFne : F.Nonempty := by
    rcases step1 with h | h
    · obtain ⟨f, hf, -⟩ := h x₁ hx1m; exact ⟨f, hf⟩
    · obtain ⟨f, hf, -⟩ := h x₂ hx2m; exact ⟨f, hf⟩
  have hFc : (G.induce (F' : Set V)).Connected := by
    rw [hF', Set.coe_toFinset]
    obtain ⟨f, hf⟩ := hFne
    exact (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      ⟨⟨f, hf⟩, fun v => hFconn f hf v.1 v.2⟩
  have hab : a₁ ≠ b₁ := G.ne_of_adj hGab1
  have haF : a₁ ∉ F' := fun h => hFK a₁ ((hmem a₁).mp h) a₁ (Or.inl ma1) rfl
  have hbF : b₁ ∉ F' := fun h => hFK b₁ ((hmem b₁).mp h) b₁ (Or.inl mb1) rfl
  have haF' : ∀ f ∈ F', ¬ G.Adj a₁ f := fun f hf h => Na1 f ((hmem f).mp hf) h.symm
  have hbF' : ∀ f ∈ F', ¬ G.Adj b₁ f := fun f hf h => Nb1 f ((hmem f).mp hf) h.symm
  have hF1 : ∀ w ∈ Q₁, w ∉ F' := fun w hw h => hFK w ((hmem w).mp h) w (Or.inr (Or.inr (Or.inl hw))) rfl
  have hF2 : ∀ w ∈ Q₂, w ∉ F' := fun w hw h => hFK w ((hmem w).mp h) w (Or.inr (Or.inr (Or.inr hw))) rfl
  have ha1Q1 := (d1 a₁ ma1).2.1
  have ha1Q2 := (d1 a₁ ma1).2.2
  have hb1Q1 := (d1 b₁ mb1).2.1
  have hb1Q2 := (d1 b₁ mb1).2.2
  have hd12 : ∀ w ∈ Q₂, w ∉ Q₁ := fun w hw h => d3 w h hw
  have hd21 : ∀ w ∈ Q₁, w ∉ Q₂ := fun w hw => d3 w hw
  have hcomp21 : ∀ u ∈ Q₂, ∀ w ∈ Q₁, G.Adj u w := fun u hu w hw => (e2 w hw u hu).symm
  have tr : ∀ {Q : List V}, (∀ w ∈ Q, ∃ f ∈ F, G.Adj w f) → ∀ w ∈ Q, ∃ f ∈ F', G.Adj w f :=
    fun h w hw => by obtain ⟨f, hf, h'⟩ := h w hw; exact ⟨f, (hmem f).mpr hf, h'⟩
  have tr' : ∀ {Q : List V}, (∀ w ∈ Q, ∃ f ∈ F', G.Adj w f) → ∀ w ∈ Q, ∃ f ∈ F, G.Adj w f :=
    fun h w hw => by obtain ⟨f, hf, h'⟩ := h w hw; exact ⟨f, (hmem f).mp hf, h'⟩
  have long : (Q₁.length ≠ 2 ∧ ∀ w ∈ Q₁, ∃ f ∈ F, G.Adj w f) ∨
      (Q₂.length ≠ 2 ∧ ∀ w ∈ Q₂, ∃ f ∈ F, G.Adj w f) := by
    rcases step1 with h | h
    · by_cases hl : Q₁.length = 2
      · right
        exact ⟨fun h' => hQ ⟨hl, h'⟩, tr' (S9C_clear hG F' hFc hab hGab1 haF hbF haF' hbF' i3 hQ1e hx1 hy1
          ha1Q1 hb1Q1 (fun w hw => (p11 w hw).1) (fun w hw => (p11 w hw).2) hF1 (tr h) hF2 hd12 e2)⟩
      · left; exact ⟨hl, h⟩
    · by_cases hl : Q₂.length = 2
      · left
        exact ⟨fun h' => hQ ⟨h', hl⟩, tr' (S9C_clear hG F' hFc hab hGab1 haF hbF haF' hbF' i4 hQ2e hx2 hy2
          ha1Q2 hb1Q2 (fun w hw => (p12 w hw).1) (fun w hw => (p12 w hw).2) hF2 (tr h) hF1 hd21 hcomp21)⟩
      · right; exact ⟨hl, h⟩
  have cv : ∀ r ∈ F, ∀ w, (w ∈ Q₁ ∨ w ∈ Q₂) → ∀ y, (Gᶜ.Adj r w ↔ w = y) → (G.Adj r w ↔ ¬ w = y) :=
    fun r hr w hw y hc => by
      have hne : r ≠ w := hFK r hr w (Or.inr (Or.inr hw))
      rw [← hc, S9C_compl_adj_iff hne, not_not]
  have ng : ∀ {A B : Prop}, (¬ A ↔ B) → (A ↔ ¬ B) := fun h => by rw [← h, not_not]
  have fin : ∀ r1 ∈ F, ∀ r2 ∈ F, r1 ≠ r2 → G.Adj r1 r2 →
      (∀ w ∈ Q₁, (Gᶜ.Adj r1 w ↔ w = y₁)) → (∀ w ∈ Q₁, (Gᶜ.Adj r2 w ↔ w = x₁)) →
      (((∀ w ∈ Q₂, (Gᶜ.Adj r1 w ↔ w = y₂)) ∧ (∀ w ∈ Q₂, (Gᶜ.Adj r2 w ↔ w = x₂))) ∨
       ((∀ w ∈ Q₂, (Gᶜ.Adj r1 w ↔ w = x₂)) ∧ (∀ w ∈ Q₂, (Gᶜ.Adj r2 w ↔ w = y₂)))) →
      UpToKnotSymmetry (fun A B C D => KnotOutcome3 G A B C D F) [a₁, b₁] [a₂, b₂] Q₁ Q₂ := by
    intro r1 hr1 r2 hr2 h12 hadj c1 c2 hor
    have q1 : ∀ w ∈ Q₁, (G.Adj r1 w ↔ ¬ w = y₁) := fun w hw => cv r1 hr1 w (Or.inl hw) y₁ (c1 w hw)
    have q2 : ∀ w ∈ Q₁, (G.Adj r2 w ↔ ¬ w = x₁) := fun w hw => cv r2 hr2 w (Or.inl hw) x₁ (c2 w hw)
    rcases hor with ⟨c3, c4⟩ | ⟨c3, c4⟩
    · left
      refine S9C_mk_out3 (a := a₁) (b := b₁) rfl rfl hr1 hr2 h12 hadj ?_ ?_ ?_
      · rintro w (hw | hw | hw)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          refine iff_of_false ?_ (e1 a₁ ma1 w (by simp [hw]))
          rcases hw with rfl | rfl
          · exact fun h => Na2 r1 hr1 h
          · exact fun h => Nb2 r1 hr1 h
        · exact (q1 w hw).trans (ng (p11 w hw).1).symm
        · exact (cv r1 hr1 w (Or.inr hw) y₂ (c3 w hw)).trans (ng (p12 w hw).1).symm
      · rintro w (hw | hw | hw)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          refine iff_of_false ?_ (e1 b₁ mb1 w (by simp [hw]))
          rcases hw with rfl | rfl
          · exact fun h => Na2 r2 hr2 h
          · exact fun h => Nb2 r2 hr2 h
        · exact (q2 w hw).trans (ng (p11 w hw).2).symm
        · exact (cv r2 hr2 w (Or.inr hw) x₂ (c4 w hw)).trans (ng (p12 w hw).2).symm
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact ⟨Na1 r1 hr1, Na1 r2 hr2⟩
        · exact ⟨Nb1 r1 hr1, Nb1 r2 hr2⟩
    · right; right; right
      refine S9C_mk_out3 (P₁ := [a₂, b₂]) (P₂ := [a₁, b₁].reverse) (Q₁ := Q₂.reverse) (Q₂ := Q₁)
        (a := a₂) (b := b₂) rfl rfl hr1 hr2 h12 hadj ?_ ?_ ?_
      · rintro w (hw | hw | hw)
        · simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            List.mem_cons, List.not_mem_nil, or_false] at hw
          refine iff_of_false ?_ (fun h => e1 w (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hw.symm) a₂ ma2 h.symm)
          rcases hw with rfl | rfl
          · exact fun h => Nb1 r1 hr1 h
          · exact fun h => Na1 r1 hr1 h
        · rw [List.mem_reverse] at hw
          exact (cv r1 hr1 w (Or.inr hw) x₂ (c3 w hw)).trans (ng (p22 w hw).1).symm
        · exact (q1 w hw).trans (ng (p21 w hw).1).symm
      · rintro w (hw | hw | hw)
        · simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            List.mem_cons, List.not_mem_nil, or_false] at hw
          refine iff_of_false ?_ (fun h => e1 w (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hw.symm) b₂ mb2 h.symm)
          rcases hw with rfl | rfl
          · exact fun h => Nb1 r2 hr2 h
          · exact fun h => Na1 r2 hr2 h
        · rw [List.mem_reverse] at hw
          exact (cv r2 hr2 w (Or.inr hw) y₂ (c4 w hw)).trans (ng (p22 w hw).2).symm
        · exact (q2 w hw).trans (ng (p21 w hw).2).symm
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact ⟨Na2 r1 hr1, Na2 r2 hr2⟩
        · exact ⟨Nb2 r1 hr1, Nb2 r2 hr2⟩
  right; right; left
  rcases long with ⟨hl, h⟩ | ⟨hl, h⟩
  · obtain ⟨g1, hg1, g2, hg2, h12, hgg, c1, c2, hor⟩ := S9C_core4 hG F' hFc hab hGab1 haF hbF haF' hbF'
      i3 i4 hQ1e hQ2e hl hx1 hy1 hx2 hy2 ha1Q1 hb1Q1 ha1Q2 hb1Q2 (fun w hw => (p11 w hw).1)
      (fun w hw => (p11 w hw).2) (fun w hw => (p12 w hw).1) (fun w hw => (p12 w hw).2) hF1 hF2 hd12 e2 (tr h)
    exact fin g1 ((hmem g1).mp hg1) g2 ((hmem g2).mp hg2) h12 hgg c1 c2 hor
  · obtain ⟨g1, hg1, g2, hg2, h12, hgg, c1, c2, hor⟩ := S9C_core4 hG F' hFc hab hGab1 haF hbF haF' hbF'
      i4 i3 hQ2e hQ1e hl hx2 hy2 hx1 hy1 ha1Q2 hb1Q2 ha1Q1 hb1Q1 (fun w hw => (p12 w hw).1)
      (fun w hw => (p12 w hw).2) (fun w hw => (p11 w hw).1) (fun w hw => (p11 w hw).2) hF2 hF1 hd21
      hcomp21 (tr h)
    rcases hor with ⟨c3, c4⟩ | ⟨c3, c4⟩
    · exact fin g1 ((hmem g1).mp hg1) g2 ((hmem g2).mp hg2) h12 hgg c3 c4 (Or.inl ⟨c1, c2⟩)
    · exact fin g2 ((hmem g2).mp hg2) g1 ((hmem g1).mp hg1) h12.symm hgg.symm c4 c3 (Or.inr ⟨c2, c1⟩)
