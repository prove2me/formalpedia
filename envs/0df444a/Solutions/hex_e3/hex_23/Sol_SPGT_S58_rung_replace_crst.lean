-- Prove2me | solution 1 for SPGT.S58.rung_replace_crst
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:06:09.499396+00:00
-- url     : https://prove2.me/submissions/675d7809-4950-4c15-995e-a305ef0f83d7

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_3d.hex_0e.Def_SPGT_S58f
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Theorems.hex_b3.hex_c5.Thm_SPGT_S58_lemma_7_1
import Theorems.hex_92.hex_80.Thm_SPGT_S58_crst_7_5_claim1
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {V : Type*}
theorem ip_single (G : SimpleGraph V) (w : V) : IsInducedPath G [w] := by
  refine ⟨by simp, by simp, ?_⟩
  intro i j
  fin_cases i; fin_cases j; simp
theorem head_iff {l : List V} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l.head? = some l[i] ↔ i = 0 := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  constructor
  · intro h
    exact ((hnd.getElem_inj_iff).mp (Option.some_inj.mp h)).symm
  · rintro rfl; rfl
theorem last_iff {l : List V} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l.getLast? = some l[i] ↔ i + 1 = l.length := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  constructor
  · intro h
    have := (hnd.getElem_inj_iff).mp (Option.some_inj.mp h)
    omega
  · intro h
    congr 2
    omega
theorem ip_append {G : SimpleGraph V} {p q : List V} (hp : IsInducedPath G p)
    (hq : IsInducedPath G q) (hd : ∀ x ∈ p, x ∉ q)
    (hc : ∀ x ∈ p, ∀ y ∈ q, G.Adj x y ↔ (p.getLast? = some x ∧ q.head? = some y)) :
    IsInducedPath G (p ++ q) := by
  obtain ⟨hne, hnd, hA⟩ := hp
  obtain ⟨hne', hnd', hB⟩ := hq
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  have hpos' : 0 < q.length := List.length_pos_iff.mpr hne'
  refine ⟨by simp [hne], ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd, hnd', ?_⟩
    intro x hx z hz
    rintro rfl
    exact hd x hx hz
  · have key : ∀ i (hi : i < p.length) k (hk : k < q.length),
        (G.Adj p[i] q[k] ↔ i + 1 = p.length ∧ k = 0) := by
      intro i hi k hk
      rw [hc _ (List.getElem_mem hi) _ (List.getElem_mem hk), last_iff hnd hi, head_iff hnd' hk]
    intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_append] at hi hj
    simp only [List.get_eq_getElem]
    rcases Nat.lt_or_ge i.1 p.length with hil | hil <;>
      rcases Nat.lt_or_ge j.1 p.length with hjl | hjl
    · rw [List.getElem_append_left hil, List.getElem_append_left hjl]
      exact hA ⟨i, hil⟩ ⟨j, hjl⟩
    · rw [List.getElem_append_left hil, List.getElem_append_right hjl, key _ hil _ (by omega)]
      omega
    · rw [List.getElem_append_right hil, List.getElem_append_left hjl, G.adj_comm,
        key _ hjl _ (by omega)]
      omega
    · rw [List.getElem_append_right hil, List.getElem_append_right hjl]
      have := hB ⟨i - p.length, by omega⟩ ⟨j - p.length, by omega⟩
      simp only [List.get_eq_getElem] at this
      rw [this]
      omega
theorem ip_reverse {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) :
    IsInducedPath G p.reverse := by
  obtain ⟨hne, hnd, hA⟩ := hp
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2
  have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hA ⟨p.length - 1 - i, by omega⟩ ⟨p.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]
  omega
theorem ip_drop {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) {t : ℕ}
    (ht : t < p.length) : IsInducedPath G (p.drop t) := by
  obtain ⟨hne, hnd, hA⟩ := hp
  refine ⟨?_, hnd.sublist (List.drop_sublist _ _), ?_⟩
  · intro h
    have := congrArg List.length h
    simp at this
    omega
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_drop] at hi hj
    simp only [List.get_eq_getElem, List.getElem_drop]
    have := hA ⟨t + i, by omega⟩ ⟨t + j, by omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]
    omega
theorem ip_take {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) {t : ℕ}
    (ht : 0 < t) : IsInducedPath G (p.take t) := by
  obtain ⟨hne, hnd, hA⟩ := hp
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  refine ⟨?_, hnd.sublist (List.take_sublist _ _), ?_⟩
  · rw [Ne, List.take_eq_nil_iff]
    rintro (h | h)
    · omega
    · exact hne h
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_take] at hi hj
    simp only [List.get_eq_getElem, List.getElem_take]
    exact hA ⟨i, by omega⟩ ⟨j, by omega⟩
theorem ip_cons {G : SimpleGraph V} {l : List V} {w : V} (h : IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj w x ↔ l.head? = some x) :
    IsInducedPath G (w :: l) := by
  have := ip_append (ip_single G w) h (by simpa using hw) (by
    intro x hx y hy
    simp at hx; subst hx
    simp [hadj y hy])
  simpa using this
theorem ip_append_single {G : SimpleGraph V} {l : List V} {w : V} (h : IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj x w ↔ l.getLast? = some x) :
    IsInducedPath G (l ++ [w]) :=
  ip_append h (ip_single G w) (by intro x hx hx'; simp at hx'; subst hx'; exact hw hx) (by
    intro x hx y hy
    simp at hy; subst hy
    simp [hadj x hx])
theorem hole_even {G : SimpleGraph V} (hG : IsBerge G) {p q : List V} (hp : IsInducedPath G p)
    (hq : IsInducedPath G q) (hd : ∀ x ∈ p, x ∉ q)
    (hc : ∀ x ∈ p, ∀ y ∈ q, G.Adj x y ↔
      (p.getLast? = some x ∧ q.head? = some y) ∨ (p.head? = some x ∧ q.getLast? = some y))
    (h4 : 4 ≤ p.length + q.length) : Even (p.length + q.length) := by
  obtain ⟨d, -⟩ := List.exists_mem_of_ne_nil _ hp.1
  have hpos : 0 < p.length := List.length_pos_iff.mpr hp.1
  have hpos' : 0 < q.length := List.length_pos_iff.mpr hq.1
  have h1 := SPGT.RR.IP_of_isInducedPath hp d
  have h2 := SPGT.RR.IP_of_isInducedPath hq d
  have hh := SPGT.RR.hole_of_append h1 h2 (by
      intro i j hi hj
      rw [SPGT.RR.getD_eq_getElem' d (by omega), SPGT.RR.getD_eq_getElem' d (by omega)]
      intro he
      have hm : q[j] ∈ q := List.getElem_mem _
      rw [← he] at hm
      exact hd _ (List.getElem_mem _) hm)
    (by
      intro i j hi hj
      rw [SPGT.RR.getD_eq_getElem' d (by omega), SPGT.RR.getD_eq_getElem' d (by omega),
        hc _ (List.getElem_mem _) _ (List.getElem_mem _), last_iff hp.2.1, head_iff hq.2.1,
        head_iff hp.2.1, last_iff hq.2.1]
      omega) (by omega)
  have := hh.even hG.1
  have e : p.length - 1 + (q.length - 1) + 2 = p.length + q.length := by omega
  rw [e] at this
  exact this
theorem mem_interior {l : List V} (hnd : l.Nodup) {v : V} :
    v ∈ l.tail.dropLast ↔ v ∈ l ∧ l.head? ≠ some v ∧ l.getLast? ≠ some v := by
  rcases l with _ | ⟨x, t⟩
  · simp
  · simp only [List.tail_cons, List.head?_cons, ne_eq, Option.some.injEq, List.mem_cons]
    rcases List.eq_nil_or_concat t with ht | ⟨m, y, ht⟩
    · subst ht; simp [eq_comm]
    · rw [List.concat_eq_append] at ht
      subst ht
      have hl : (x :: (m ++ [y])).getLast? = some y := by
        rw [← List.cons_append, List.getLast?_append]; simp
      rw [hl]
      simp only [List.dropLast_concat, Option.some.injEq]
      rw [List.nodup_cons, List.nodup_append] at hnd
      simp only [List.mem_append, List.mem_singleton, not_or] at hnd
      constructor
      · intro hv
        refine ⟨Or.inr (List.mem_append_left _ hv), ?_, ?_⟩
        · rintro rfl; exact hnd.1.1 hv
        · rintro rfl; exact hnd.2.2.2 _ hv _ (by simp) rfl
      · rintro ⟨h1 | h1, h2, h3⟩
        · exact absurd h1.symm h2
        · rw [List.mem_append] at h1
          rcases h1 with h1 | h1
          · exact h1
          · simp at h1; exact absurd h1.symm h3
theorem mem_split {l : List V} {v : V} (hv : v ∈ l) :
    l.head? = some v ∨ l.getLast? = some v ∨ v ∈ l.tail.dropLast := by
  rcases l with _ | ⟨x, t⟩
  · simp at hv
  · rcases List.mem_cons.mp hv with rfl | hv'
    · left; rfl
    · right
      rcases List.eq_nil_or_concat t with ht | ⟨m, y, ht⟩
      · subst ht; simp at hv'
      · rw [List.concat_eq_append] at ht
        subst ht
        rw [List.mem_append] at hv'
        rcases hv' with h | h
        · right; simpa using h
        · left; simp at h; subst h
          rw [← List.cons_append, List.getLast?_append]; simp
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {W V : Type*}
section App
variable {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem app_ip (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) : IsInducedPath G (R u v) :=
  (hR.1 u v h).1
theorem app_rev (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) : R v u = (R u v).reverse :=
  (hR.1 u v h).2
theorem app_ne (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) : R u v ≠ [] :=
  (app_ip hR h).1
theorem app_mem_rev (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) {y : V} :
    y ∈ R v u ↔ y ∈ R u v := by
  rw [app_rev hR h, List.mem_reverse]
theorem app_disj (hR : IsAppearance J G R) {u v w x : W} (h1 : J.Adj u v) (h2 : J.Adj w x)
    (hne : s(u, v) ≠ s(w, x)) {y : V} (hy : y ∈ R u v) : y ∉ R w x :=
  hR.2.1 u v w x h1 h2 hne y hy
theorem app_far (hR : IsAppearance J G R) {u v w x : W} (h1 : J.Adj u v) (h2 : J.Adj w x)
    (a : u ≠ w) (b : u ≠ x) (c : v ≠ w) (d : v ≠ x) {y z : V} (hy : y ∈ R u v)
    (hz : z ∈ R w x) : ¬ G.Adj y z :=
  hR.2.2.1 u v w x h1 h2 a b c d y hy z hz
theorem app_near (hR : IsAppearance J G R) {u v w : W} (h1 : J.Adj u v) (h2 : J.Adj u w)
    (hvw : v ≠ w) {y z : V} (hy : y ∈ R u v) (hz : z ∈ R u w) :
    G.Adj y z ↔ (R u v).head? = some y ∧ (R u w).head? = some z :=
  hR.2.2.2.1 u v w h1 h2 hvw y hy z hz
theorem app_head_rev (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) :
    (R v u).head? = (R u v).getLast? := by
  rw [app_rev hR h, List.head?_reverse]
theorem app_last_rev (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) :
    (R v u).getLast? = (R u v).head? := by
  rw [app_rev hR h, List.getLast?_reverse]
theorem app_memN (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) {z : V} (hz : z ∈ R u v) :
    z ∈ appN J R u ↔ (R u v).head? = some z := by
  constructor
  · rintro ⟨w, huw, hh⟩
    by_cases hvw : v = w
    · subst hvw; exact hh
    · exfalso
      have hne : s(u, v) ≠ s(u, w) := by
        intro he
        rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨h, -⟩
        · exact hvw h
        · exact huw.ne h
      exact app_disj hR huv huw hne hz (List.mem_of_head? hh)
  · intro hh; exact ⟨v, huv, hh⟩
theorem app_memN' (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) {z : V}
    (hz : z ∈ R u v) : z ∈ appN J R v ↔ (R u v).getLast? = some z := by
  rw [app_memN hR huv.symm ((app_mem_rev hR huv).mpr hz), app_head_rev hR huv]
end App
def edges (T : List W) : List (W × W) := T.zip T.tail
theorem edges_cons2 (a b : W) (t : List W) : edges (a :: b :: t) = (a, b) :: edges (b :: t) := by
  simp [edges]
theorem edges_single (a : W) : edges [a] = [] := by simp [edges]
theorem edges_nil : edges ([] : List W) = [] := by simp [edges]
theorem trackPath_eq (R : W → W → List V) (T : List W) :
    trackPath R T = (edges T).flatMap (fun e => R e.1 e.2) := rfl
theorem trackPath_cons2 (R : W → W → List V) (a b : W) (t : List W) :
    trackPath R (a :: b :: t) = R a b ++ trackPath R (b :: t) := by
  simp [trackPath_eq, edges_cons2]
theorem trackPath_single (R : W → W → List V) (a : W) : trackPath R [a] = [] := by
  simp [trackPath_eq, edges_single]
theorem mem_trackPath {R : W → W → List V} {T : List W} {v : V} :
    v ∈ trackPath R T ↔ ∃ e ∈ edges T, v ∈ R e.1 e.2 := by
  simp [trackPath_eq, List.mem_flatMap]
theorem edges_mem {T : List W} {e : W × W} (he : e ∈ edges T) : e.1 ∈ T ∧ e.2 ∈ T := by
  induction T with
  | nil => simp [edges_nil] at he
  | cons a t ih =>
    rcases t with _ | ⟨b, t⟩
    · simp [edges_single] at he
    · rw [edges_cons2, List.mem_cons] at he
      rcases he with rfl | he
      · simp
      · have := ih he
        exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
theorem edges_adj {J : SimpleGraph W} {T : List W} (hT : T.IsChain J.Adj) {e : W × W}
    (he : e ∈ edges T) : J.Adj e.1 e.2 := by
  induction T with
  | nil => simp [edges_nil] at he
  | cons a t ih =>
    rcases t with _ | ⟨b, t⟩
    · simp [edges_single] at he
    · rw [edges_cons2, List.mem_cons] at he
      rw [List.isChain_cons_cons] at hT
      rcases he with rfl | he
      · exact hT.1
      · exact ih hT.2 he
theorem edges_head {T : List W} (hnd : T.Nodup) {c : W} (hc : T.head? = some c) {e : W × W}
    (he : e ∈ edges T) (hce : e.1 = c ∨ e.2 = c) : e.1 = c ∧ T[1]? = some e.2 := by
  rcases T with _ | ⟨a, t⟩
  · simp [edges_nil] at he
  rcases t with _ | ⟨b, t⟩
  · simp [edges_single] at he
  simp only [List.head?_cons, Option.some.injEq] at hc
  subst hc
  rw [edges_cons2, List.mem_cons] at he
  rcases he with rfl | he
  · simp
  · exfalso
    have hm := edges_mem he
    rw [List.nodup_cons] at hnd
    rcases hce with h | h
    · exact hnd.1 (h ▸ hm.1)
    · exact hnd.1 (h ▸ hm.2)
theorem edges_last {T : List W} (hnd : T.Nodup) {c : W} (hc : T.getLast? = some c) {e : W × W}
    (he : e ∈ edges T) (hce : e.1 = c ∨ e.2 = c) : e.2 = c ∧ T.dropLast.getLast? = some e.1 := by
  induction T with
  | nil => simp [edges_nil] at he
  | cons a t ih =>
    rcases t with _ | ⟨b, t⟩
    · simp [edges_single] at he
    rw [edges_cons2, List.mem_cons] at he
    have hc' : (b :: t).getLast? = some c := by
      rw [List.getLast?_cons_cons] at hc; exact hc
    have hcm : c ∈ b :: t := List.mem_of_getLast? hc'
    rw [List.nodup_cons] at hnd
    rcases he with rfl | he
    · 
      rcases hce with h | h
      · simp only at h; subst h; exact absurd hcm hnd.1
      · simp only at h
        subst h
        have ht : t = [] := by
          rcases t with _ | ⟨d, t⟩
          · rfl
          · exfalso
            rw [List.getLast?_cons_cons] at hc'
            have := List.mem_of_getLast? hc'
            rw [List.nodup_cons] at hnd
            exact hnd.2.1 this
        subst ht
        simp
    · have := ih hnd.2 hc' he
      refine ⟨this.1, ?_⟩
      rcases t with _ | ⟨d, t⟩
      · simp [edges_single] at he
      · rw [show (a :: b :: d :: t).dropLast = a :: (b :: d :: t).dropLast by simp]
        rw [show (b :: d :: t).dropLast = b :: (d :: t).dropLast by simp] at this ⊢
        rw [List.getLast?_cons_cons]
        exact this.2
section TrackPath
variable {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem trackPath_head (hR : IsAppearance J G R) {a b : W} (hab : J.Adj a b) (t : List W) :
    (trackPath R (a :: b :: t)).head? = (R a b).head? := by
  rw [trackPath_cons2, List.head?_append_of_ne_nil _ (app_ne hR hab)]
theorem trackPath_ne (hR : IsAppearance J G R) {T : List W} (hT : T.IsChain J.Adj)
    (h2 : 2 ≤ T.length) : trackPath R T ≠ [] := by
  rcases T with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at h2
  · simp at h2
  · rw [trackPath_cons2]
    rw [List.isChain_cons_cons] at hT
    simp [app_ne hR hT.1]
theorem trackPath_last (hR : IsAppearance J G R) :
    ∀ {T : List W}, T.IsChain J.Adj → 2 ≤ T.length → ∀ {p c : W}, T.getLast? = some c →
      T.dropLast.getLast? = some p → (trackPath R T).getLast? = (R p c).getLast?
  | [], _, h2, _, _, _, _ => by simp at h2
  | [_], _, h2, _, _, _, _ => by simp at h2
  | [a, b], _, _, p, c, hc, hp => by
    simp at hc hp; subst hc; subst hp
    rw [trackPath_cons2, trackPath_single, List.append_nil]
  | a :: b :: d :: t, hT, _, p, c, hc, hp => by
    rw [List.isChain_cons_cons] at hT
    rw [trackPath_cons2, List.getLast?_append_of_ne_nil _ (trackPath_ne hR hT.2 (by simp))]
    apply trackPath_last hR hT.2 (by simp)
    · rw [List.getLast?_cons_cons] at hc; exact hc
    · rw [show (a :: b :: d :: t).dropLast = a :: (b :: d :: t).dropLast by simp,
        show (b :: d :: t).dropLast = b :: (d :: t).dropLast by simp, List.getLast?_cons_cons] at hp
      rw [show (b :: d :: t).dropLast = b :: (d :: t).dropLast by simp]
      exact hp
theorem trackPath_len (hR : IsAppearance J G R) (col : W → ZMod 2)
    (hcol : ∀ u v, J.Adj u v → col u + col v = ((R u v).length : ZMod 2)) :
    ∀ {T : List W}, T.IsChain J.Adj → 2 ≤ T.length → ∀ {a c : W}, T.head? = some a →
      T.getLast? = some c → ((trackPath R T).length : ZMod 2) = col a + col c
  | [], _, h2, _, _, _, _ => by simp at h2
  | [_], _, h2, _, _, _, _ => by simp at h2
  | [a, b], hT, _, x, c, hx, hc => by
    simp at hx hc; subst hx; subst hc
    rw [List.isChain_cons_cons] at hT
    rw [trackPath_cons2, trackPath_single, List.append_nil, hcol _ _ hT.1]
  | a :: b :: d :: t, hT, _, x, c, hx, hc => by
    simp only [List.head?_cons, Option.some.injEq] at hx; subst hx
    rw [List.isChain_cons_cons] at hT
    have hc' : (b :: d :: t).getLast? = some c := by rw [List.getLast?_cons_cons] at hc; exact hc
    have ih := trackPath_len hR col hcol hT.2 (by simp) (a := b) (by simp) hc'
    have h1 := hcol _ _ hT.1
    have h0 : col b + col b = 0 := CharTwo.add_self_eq_zero _
    rw [trackPath_cons2, List.length_append, Nat.cast_add, ih, ← h1]
    linear_combination h0
theorem trackPath_ip (hR : IsAppearance J G R) :
    ∀ {T : List W}, IsTrackIn J T → 2 ≤ T.length → IsInducedPath G (trackPath R T)
  | [], _, h2 => by simp at h2
  | [_], _, h2 => by simp at h2
  | [a, b], hT, _ => by
    rw [trackPath_cons2, trackPath_single, List.append_nil]
    exact app_ip hR (List.isChain_cons_cons.mp hT.2.2).1
  | a :: b :: d :: t, hT, _ => by
    obtain ⟨-, hnd, hch⟩ := hT
    rw [List.isChain_cons_cons] at hch
    have hT' : IsTrackIn J (b :: d :: t) := ⟨by simp, (List.nodup_cons.mp hnd).2, hch.2⟩
    have hQ := trackPath_ip hR hT' (by simp)
    have hab := hch.1
    have hbd := (List.isChain_cons_cons.mp hch.2).1
    rw [trackPath_cons2]
    have hnd' := List.nodup_cons.mp hnd
    have hnd'' := List.nodup_cons.mp hnd'.2
    have hloc : ∀ y ∈ trackPath R (b :: d :: t), y ∈ R b d ∨
        ∃ e ∈ edges (d :: t), y ∈ R e.1 e.2 ∧ e.1 ≠ a ∧ e.2 ≠ a ∧ e.1 ≠ b ∧ e.2 ≠ b ∧
          J.Adj e.1 e.2 := by
      intro y hy
      rw [trackPath_cons2, List.mem_append] at hy
      rcases hy with hy | hy
      · exact Or.inl hy
      · right
        obtain ⟨e, he, hye⟩ := mem_trackPath.mp hy
        have hm := edges_mem he
        refine ⟨e, he, hye, ?_, ?_, ?_, ?_, edges_adj (List.isChain_cons_cons.mp hch.2).2 he⟩
        · rintro h; rw [h] at hm; exact hnd'.1 (List.mem_cons_of_mem _ hm.1)
        · rintro h; rw [h] at hm; exact hnd'.1 (List.mem_cons_of_mem _ hm.2)
        · rintro h; rw [h] at hm; exact hnd''.1 hm.1
        · rintro h; rw [h] at hm; exact hnd''.1 hm.2
    have had : a ≠ d := fun h => hnd'.1 (by simp [h])
    apply ip_append (app_ip hR hab) hQ
    · intro x hx hxQ
      rcases hloc x hxQ with h | ⟨e, -, hye, h1, h2, -, -, he⟩
      · refine app_disj hR hab hbd ?_ hx h
        intro hs; rcases Sym2.eq_iff.mp hs with ⟨h, -⟩ | ⟨h, -⟩
        · exact hab.ne (h ▸ rfl) |>.elim
        · exact had h
      · refine app_disj hR hab he ?_ hx hye
        intro hs; rcases Sym2.eq_iff.mp hs with ⟨h, -⟩ | ⟨h, -⟩
        · exact h1 h.symm
        · exact h2 h.symm
    · intro x hx y hy
      rw [trackPath_head hR hbd]
      rcases hloc y hy with h | ⟨e, -, hye, h1, h2, h3, h4, he⟩
      · have hx' : x ∈ R b a := (app_mem_rev hR hab).mpr hx
        rw [app_near hR hab.symm hbd had hx' h, app_head_rev hR hab]
      · constructor
        · intro hadj
          exact absurd hadj (app_far hR hab he (Ne.symm h1) (Ne.symm h2) (Ne.symm h3) (Ne.symm h4) hx hye)
        · rintro ⟨-, hh⟩
          exfalso
          refine app_disj hR hbd he ?_ (List.mem_of_head? hh) hye
          intro hs; rcases Sym2.eq_iff.mp hs with ⟨h, -⟩ | ⟨h, -⟩
          · exact h3 h.symm
          · exact h4 h.symm
end TrackPath
theorem exists_last_edge : ∀ {T : List W}, 2 ≤ T.length → ∀ {c : W}, T.getLast? = some c →
    ∃ p, T.dropLast.getLast? = some p ∧ (p, c) ∈ edges T
  | [], h2, _, _ => by simp at h2
  | [_], h2, _, _ => by simp at h2
  | [a, b], _, c, hc => by
    simp at hc; subst hc; exact ⟨a, by simp, by simp [edges_cons2]⟩
  | a :: b :: d :: t, _, c, hc => by
    rw [List.getLast?_cons_cons] at hc
    obtain ⟨p, hp, he⟩ := exists_last_edge (T := b :: d :: t) (by simp) hc
    refine ⟨p, ?_, ?_⟩
    · rw [show (a :: b :: d :: t).dropLast = a :: (b :: d :: t).dropLast by simp,
        show (b :: d :: t).dropLast = b :: (d :: t).dropLast by simp, List.getLast?_cons_cons]
      rw [show (b :: d :: t).dropLast = b :: (d :: t).dropLast by simp] at hp
      exact hp
    · rw [edges_cons2]; exact List.mem_cons_of_mem _ he
theorem track_cons2 {T : List W} (h2 : 2 ≤ T.length) {c : W} (hc : T.head? = some c) :
    ∃ s t, T = c :: s :: t := by
  rcases T with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at h2
  · simp at h2
  · simp at hc; subst hc; exact ⟨b, t, rfl⟩
section Prism
variable {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem tracks_prism (hR : IsAppearance J G R) {c₁ c₂ : W} (T : Fin 3 → List W)
    (hT : ∀ i, IsTrackIn J (T i)) (h2 : ∀ i, 2 ≤ (T i).length)
    (hh : ∀ i, (T i).head? = some c₁) (hl : ∀ i, (T i).getLast? = some c₂)
    (hdisj : ∀ i j, i ≠ j → ∀ z ∈ T i, z ∈ T j → z = c₁ ∨ z = c₂)
    (hsec : ∀ i j, i ≠ j → (T i)[1]? ≠ (T j)[1]?)
    (hlen : ∀ i, 2 ≤ (trackPath R (T i)).length) :
    IsPrism G (fun i => trackPath R (T i)) := by
  have hedge : ∀ i j, i ≠ j → ∀ e ∈ edges (T i), ∀ e' ∈ edges (T j),
      s(e.1, e.2) ≠ s(e'.1, e'.2) := by
    intro i j hij e he e' he' hs
    have hm := edges_mem he
    have hm' := edges_mem he'
    have hadj := edges_adj (hT i).2.2 he
    have hadj' := edges_adj (hT j).2.2 he'
    have hin : ∀ z, (z = e.1 ∨ z = e.2) → z ∈ T j := by
      intro z hz
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hz with rfl | rfl
      · rw [h1]; exact hm'.1
      · rw [h2]; exact hm'.2
      · rw [h1]; exact hm'.2
      · rw [h2]; exact hm'.1
    have hc1 : e.1 = c₁ ∨ e.2 = c₁ := by
      rcases hdisj i j hij _ hm.1 (hin _ (Or.inl rfl)) with h | h
      · exact Or.inl h
      · rcases hdisj i j hij _ hm.2 (hin _ (Or.inr rfl)) with h' | h'
        · exact Or.inr h'
        · exact absurd (h.trans h'.symm) hadj.ne
    obtain ⟨he1, hsi⟩ := edges_head (hT i).2.1 (hh i) he hc1
    have he2 : e.2 = c₂ := by
      rcases hdisj i j hij _ hm.2 (hin _ (Or.inr rfl)) with h | h
      · exact absurd (he1.trans h.symm) hadj.ne
      · exact h
    have hc1' : e'.1 = c₁ ∨ e'.2 = c₁ := by
      rcases Sym2.eq_iff.mp hs with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl (h1.symm.trans he1)
      · exact Or.inr (h1.symm.trans he1)
    obtain ⟨he1', hsj⟩ := edges_head (hT j).2.1 (hh j) he' hc1'
    have he2' : e'.2 = c₂ := by
      rcases Sym2.eq_iff.mp hs with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact h2.symm.trans he2
      · exact absurd (he1'.symm.trans (h2.symm.trans he2)) (by rw [← he1, ← he2]; exact hadj.ne)
    exact hsec i j hij (by rw [hsi, hsj, he2, he2'])
  refine ⟨fun i => ⟨trackPath_ip hR (hT i) (h2 i), hlen i⟩, ?_, ?_⟩
  · intro i j hij x hx hx'
    obtain ⟨e, he, hxe⟩ := mem_trackPath.mp hx
    obtain ⟨e', he', hxe'⟩ := mem_trackPath.mp hx'
    exact app_disj hR (edges_adj (hT i).2.2 he) (edges_adj (hT j).2.2 he')
      (hedge i j hij e he e' he') hxe hxe'
  · intro i j hij x hx y hy
    obtain ⟨si, ti, hTi⟩ := track_cons2 (h2 i) (hh i)
    obtain ⟨sj, tj, hTj⟩ := track_cons2 (h2 j) (hh j)
    obtain ⟨pi, hpi, hlei⟩ := exists_last_edge (h2 i) (hl i)
    obtain ⟨pj, hpj, hlej⟩ := exists_last_edge (h2 j) (hl j)
    have hfi : (c₁, si) ∈ edges (T i) := by rw [hTi, edges_cons2]; exact List.mem_cons_self
    have hfj : (c₁, sj) ∈ edges (T j) := by rw [hTj, edges_cons2]; exact List.mem_cons_self
    have hadi := edges_adj (hT i).2.2 hfi
    have hadj' := edges_adj (hT j).2.2 hfj
    have hapi := edges_adj (hT i).2.2 hlei
    have hapj := edges_adj (hT j).2.2 hlej
    have hheadi : (trackPath R (T i)).head? = (R c₁ si).head? := by
      rw [hTi]; exact trackPath_head hR hadi ti
    have hheadj : (trackPath R (T j)).head? = (R c₁ sj).head? := by
      rw [hTj]; exact trackPath_head hR hadj' tj
    have hlasti : (trackPath R (T i)).getLast? = (R pi c₂).getLast? :=
      trackPath_last hR (hT i).2.2 (h2 i) (hl i) hpi
    have hlastj : (trackPath R (T j)).getLast? = (R pj c₂).getLast? :=
      trackPath_last hR (hT j).2.2 (h2 j) (hl j) hpj
    have hsij : si ≠ sj := by
      intro h; apply hsec i j hij; rw [hTi, hTj, h]; rfl
    have hpij : pi ≠ pj := by
      intro h
      have hpm : pi ∈ T i := (edges_mem hlei).1
      have hpm' : pi ∈ T j := h ▸ (edges_mem hlej).1
      rcases hdisj i j hij pi hpm hpm' with h1 | h1
      · have := (edges_head (hT i).2.1 (hh i) hlei (Or.inl h1)).2
        have h' := (edges_head (hT j).2.1 (hh j) hlej (Or.inl (h ▸ h1))).2
        exact hsec i j hij (this.trans h'.symm)
      · exact hapi.ne h1
    obtain ⟨e, he, hxe⟩ := mem_trackPath.mp hx
    obtain ⟨e', he', hye⟩ := mem_trackPath.mp hy
    have hne := hedge i j hij e he e' he'
    have hae := edges_adj (hT i).2.2 he
    have hae' := edges_adj (hT j).2.2 he'
    simp only
    rw [hheadi, hheadj, hlasti, hlastj]
    constructor
    · intro hxy
      have hshare : e.1 = e'.1 ∨ e.1 = e'.2 ∨ e.2 = e'.1 ∨ e.2 = e'.2 := by
        by_contra hc
        push Not at hc
        exact app_far hR hae hae' hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hxe hye hxy
      have hw : ∃ w, (w = e.1 ∨ w = e.2) ∧ (w = e'.1 ∨ w = e'.2) := by
        rcases hshare with h | h | h | h
        · exact ⟨_, Or.inl rfl, Or.inl h⟩
        · exact ⟨_, Or.inl rfl, Or.inr h⟩
        · exact ⟨_, Or.inr rfl, Or.inl h⟩
        · exact ⟨_, Or.inr rfl, Or.inr h⟩
      obtain ⟨w, hw1, hw2⟩ := hw
      have hwi : w ∈ T i := by rcases hw1 with rfl | rfl; exacts [(edges_mem he).1, (edges_mem he).2]
      have hwj : w ∈ T j := by rcases hw2 with rfl | rfl; exacts [(edges_mem he').1, (edges_mem he').2]
      rcases hdisj i j hij w hwi hwj with rfl | rfl
      · left
        obtain ⟨h1, h1s⟩ := edges_head (hT i).2.1 (hh i) he (by rcases hw1 with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm])
        obtain ⟨h1', h1s'⟩ := edges_head (hT j).2.1 (hh j) he' (by rcases hw2 with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm])
        have hes : e.2 = si := by rw [hTi] at h1s; simpa using h1s.symm
        have hes' : e'.2 = sj := by rw [hTj] at h1s'; simpa using h1s'.symm
        have hx' : x ∈ R w si := by rw [← h1, ← hes]; exact hxe
        have hy' : y ∈ R w sj := by rw [← h1', ← hes']; exact hye
        exact (app_near hR hadi hadj' hsij hx' hy').mp hxy
      · right
        obtain ⟨h1, h1p⟩ := edges_last (hT i).2.1 (hl i) he (by rcases hw1 with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm])
        obtain ⟨h1', h1p'⟩ := edges_last (hT j).2.1 (hl j) he' (by rcases hw2 with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm])
        have hep : e.1 = pi := by rw [hpi] at h1p; simpa using h1p.symm
        have hep' : e'.1 = pj := by rw [hpj] at h1p'; simpa using h1p'.symm
        have hx' : x ∈ R w pi := (app_mem_rev hR hapi).mpr (by rw [← h1, ← hep]; exact hxe)
        have hy' : y ∈ R w pj := (app_mem_rev hR hapj).mpr (by rw [← h1', ← hep']; exact hye)
        have := (app_near hR hapi.symm hapj.symm hpij hx' hy').mp hxy
        rw [app_head_rev hR hapi, app_head_rev hR hapj] at this
        exact this
    · rintro (⟨hx1, hy1⟩ | ⟨hx1, hy1⟩)
      · exact (app_near hR hadi hadj' hsij (List.mem_of_head? hx1) (List.mem_of_head? hy1)).mpr
          ⟨hx1, hy1⟩
      · have hx' : x ∈ R c₂ pi := (app_mem_rev hR hapi).mpr (List.mem_of_getLast? hx1)
        have hy' : y ∈ R c₂ pj := (app_mem_rev hR hapj).mpr (List.mem_of_getLast? hy1)
        rw [app_near hR hapi.symm hapj.symm hpij hx' hy', app_head_rev hR hapi,
          app_head_rev hR hapj]
        exact ⟨hx1, hy1⟩
end Prism
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {W V : Type*}
theorem three_nbrs {J : SimpleGraph W} [Fintype W] [DecidableEq W] (hJ : IsThreeConn J) (c a b : W)
    (ha : a ≠ c) (hb : b ≠ c) : ∃ x, J.Adj c x ∧ x ≠ a ∧ x ≠ b := by
  classical
  let S : Finset W := {a, b}
  have hS : S.card ≤ 2 := Finset.card_le_two
  have hconn := hJ.2 S hS
  have : ∃ w, w ≠ a ∧ w ≠ b ∧ w ≠ c := by
    by_contra hno
    push Not at hno
    have hsub : (Finset.univ : Finset W) ⊆ {a, b, c} := by
      intro w _
      by_cases h1 : w = a
      · simp [h1]
      · by_cases h2 : w = b
        · simp [h2]
        · simp [hno w h1 h2]
    have := Finset.card_le_card hsub
    have h3 : ({a, b, c} : Finset W).card ≤ 3 := Finset.card_le_three
    have h4 := hJ.1
    rw [Finset.card_univ] at this
    omega
  obtain ⟨w, hwa, hwb, hwc⟩ := this
  have hcS : c ∈ ((↑S : Set W)ᶜ) := by simp [S, ha.symm, hb.symm]
  have hwS : w ∈ ((↑S : Set W)ᶜ) := by simp [S, hwa, hwb]
  obtain ⟨p⟩ := hconn.preconnected ⟨c, hcS⟩ ⟨w, hwS⟩
  cases p with
  | nil => exact (hwc rfl).elim
  | cons h q =>
    rename_i x
    have hx := x.2
    simp only [S, Set.mem_compl_iff, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hx
    exact ⟨x.1, h, hx.1, hx.2⟩
theorem two_of_three [Finite V] {s : Set V} (hs : s.ncard ≤ 1) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : (x ∉ s ∧ y ∉ s) ∨ (x ∉ s ∧ z ∉ s) ∨ (y ∉ s ∧ z ∉ s) := by
  rw [Set.ncard_le_one_iff (Set.toFinite s)] at hs
  by_cases hx : x ∈ s
  · right; right
    exact ⟨fun hy => hxy (hs hx hy), fun hz => hxz (hs hx hz)⟩
  · by_cases hy : y ∈ s
    · right; left; exact ⟨hx, fun hz => hyz (hs hy hz)⟩
    · left; exact ⟨hx, hy⟩
theorem head_ne_last {l : List V} (hnd : l.Nodup) (h2 : 2 ≤ l.length) {x : V}
    (h1 : l.head? = some x) (h2' : l.getLast? = some x) : False := by
  rcases l with _ | ⟨a, t⟩
  · simp at h2
  · simp at h1; subst h1
    rcases t with _ | ⟨b, t⟩
    · simp at h2
    · rw [List.getLast?_cons_cons] at h2'
      have := List.mem_of_getLast? h2'
      exact (List.nodup_cons.mp hnd).1 this
theorem major_not_mem {G : SimpleGraph V} {P : Fin 3 → List V} (hP : IsPrism G P)
    (h3 : ∀ i, 3 ≤ (P i).length) {a b : Fin 3 → V} (ha : ∀ i, (P i).head? = some (a i))
    (hb : ∀ i, (P i).getLast? = some (b i)) {y : V} (hy : SPGT.S10.IsMajor G a b y) (i : Fin 3) :
    y ∉ P i := by
  intro hyi
  obtain ⟨⟨j, j', hjj, hj, hj'⟩, ⟨l, l', hll, hl, hl'⟩⟩ := hy
  have hnd : ∀ k, (P k).Nodup := fun k => (hP.1 k).1.2.1
  have key : ∀ k, k ≠ i → ∀ x, x ∈ P k → G.Adj y x → ((P i).head? = some y ∧ (P k).head? = some x) ∨
      ((P i).getLast? = some y ∧ (P k).getLast? = some x) := by
    intro k hk x hx hadj
    exact (hP.2.2 i k (Ne.symm hk) y hyi x hx).mp hadj
  have hA : (P i).head? = some y := by
    have : ∃ k, k ≠ i ∧ G.Adj y (a k) := by
      by_cases h : j = i
      · exact ⟨j', fun h' => hjj (h.trans h'.symm), hj'⟩
      · exact ⟨j, h, hj⟩
    obtain ⟨k, hk, hadj⟩ := this
    rcases key k hk (a k) (List.mem_of_head? (ha k)) hadj with h | h
    · exact h.1
    · exfalso; exact head_ne_last (hnd k) (by have := h3 k; omega) (ha k) h.2
  have hB : (P i).getLast? = some y := by
    have : ∃ k, k ≠ i ∧ G.Adj y (b k) := by
      by_cases h : l = i
      · exact ⟨l', fun h' => hll (h.trans h'.symm), hl'⟩
      · exact ⟨l, h, hl⟩
    obtain ⟨k, hk, hadj⟩ := this
    rcases key k hk (b k) (List.mem_of_getLast? (hb k)) hadj with h | h
    · exfalso; exact head_ne_last (hnd k) (by have := h3 k; omega) h.2 (hb k)
    · exact h.1
  exact head_ne_last (hnd i) (by have := h3 i; omega) hA hB
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {W V : Type*}
def GoodTracks {J : SimpleGraph W} (c₁ c₂ : W) (T : Fin 3 → List W) : Prop :=
  (∀ i, IsTrackIn J (T i) ∧ 2 ≤ (T i).length ∧ (T i).head? = some c₁ ∧
      (T i).getLast? = some c₂) ∧
    (∀ i j, i ≠ j → ∀ z ∈ T i, z ∈ T j → z = c₁ ∨ z = c₂) ∧
    (∀ i j, i ≠ j → (T i)[1]? ≠ (T j)[1]?) ∧ T 0 = [c₁, c₂]
theorem tracks_via [Fintype W] [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J)
    {c₁ c₂ x₁ x₂ : W} (hc : J.Adj c₁ c₂) (h1 : J.Adj c₁ x₁) (h2 : J.Adj c₁ x₂) (hx : x₁ ≠ x₂)
    (hx1 : x₁ ≠ c₂) (hx2 : x₂ ≠ c₂) :
    ∃ T : Fin 3 → List W, GoodTracks (J := J) c₁ c₂ T ∧ (T 1)[1]? = some x₁ ∧
      (T 2)[1]? = some x₂ := by
  obtain ⟨T₁, T₂, hT₁, hT₂, hh₁, hh₂, hs₁, hs₂, hl₁, hl₂, hd⟩ :=
    SPGT.S58.lemma_7_1 J hJ c₁ c₂ x₁ x₂ hc h1 h2 hx hx1 hx2
  let T : Fin 3 → List W := ![[c₁, c₂], T₁, T₂]
  have hlen : ∀ (L : List W) (x : W), L[1]? = some x → 2 ≤ L.length := by
    intro L x h
    rcases L with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp at h ⊢
  have h0 : IsTrackIn J [c₁, c₂] := ⟨by simp, by simp [hc.ne], by simp [hc]⟩
  refine ⟨T, ⟨?_, ?_, ?_, rfl⟩, hs₁, hs₂⟩
  · intro i
    fin_cases i
    · exact ⟨h0, by simp [T], by simp [T], by simp [T]⟩
    · exact ⟨hT₁, hlen _ _ hs₁, hh₁, hl₁⟩
    · exact ⟨hT₂, hlen _ _ hs₂, hh₂, hl₂⟩
  · intro i j hij z hz hz'
    fin_cases i <;> fin_cases j <;> simp [T] at hij hz hz' ⊢
    · rcases hz with rfl | rfl <;> simp
    · rcases hz with rfl | rfl <;> simp
    · rcases hz' with rfl | rfl <;> simp
    · exact hd z hz hz'
    · rcases hz' with rfl | rfl <;> simp
    · rcases (hd z hz' hz) with h | h <;> simp [h]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [T, hs₁, hs₂] at hij ⊢
    · exact Ne.symm hx1
    · exact Ne.symm hx2
    · exact hx1
    · exact hx
    · exact hx2
    · exact Ne.symm hx
section
variable {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem odd_of_zmod {n m : ℕ} (h : (n : ZMod 2) = (m : ZMod 2)) (hm : Odd m) : Odd n := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [Nat.odd_iff] at hm ⊢
  omega
theorem trackPath_two (hR : IsAppearance J G R) {T : List W} (hT : IsTrackIn J T)
    (h2 : 2 ≤ T.length) {c₁ c₂ : W} (hh : T.head? = some c₁) (hl : T.getLast? = some c₂)
    (hs : T[1]? ≠ some c₂) : 2 ≤ (trackPath R T).length := by
  obtain ⟨s, t, rfl⟩ := track_cons2 h2 hh
  rcases t with _ | ⟨d, t⟩
  · simp at hl hs; exact absurd hl hs
  · rw [trackPath_cons2, List.length_append]
    have hch := hT.2.2
    rw [List.isChain_cons_cons] at hch
    have h1 : 1 ≤ (R c₁ s).length := List.length_pos_iff.mpr (app_ne hR hch.1)
    have h2' : 1 ≤ (trackPath R (s :: d :: t)).length :=
      List.length_pos_iff.mpr (trackPath_ne hR hch.2 (by simp))
    omega
theorem prism_of_tracks (hR : IsAppearance J G R) {c₁ c₂ : W} {T : Fin 3 → List W}
    (hT : GoodTracks (J := J) c₁ c₂ T) (h3 : 3 ≤ (R c₁ c₂).length) (hodd : Odd (R c₁ c₂).length) :
    IsPrism G (fun i => trackPath R (T i)) ∧
      ∀ i, 3 ≤ (trackPath R (T i)).length ∧ Odd (trackPath R (T i)).length := by
  obtain ⟨hT1, hdisj, hsec, hT0⟩ := hT
  obtain ⟨col, hcol⟩ := hR.2.2.2.2
  have h0 : trackPath R (T 0) = R c₁ c₂ := by
    rw [hT0, trackPath_cons2, trackPath_single, List.append_nil]
  have hodd' : ∀ i, Odd (trackPath R (T i)).length := by
    intro i
    obtain ⟨hTi, h2, hh, hl⟩ := hT1 i
    apply odd_of_zmod _ hodd
    rw [trackPath_len hR col hcol hTi.2.2 h2 hh hl, hcol _ _ (by
      have := hT1 0; rw [hT0] at this; exact (List.isChain_cons_cons.mp this.1.2.2).1)]
  have hlen2 : ∀ i, 2 ≤ (trackPath R (T i)).length := by
    intro i
    by_cases hi : i = 0
    · subst hi; rw [h0]; omega
    · obtain ⟨hTi, h2, hh, hl⟩ := hT1 i
      apply trackPath_two hR hTi h2 hh hl
      have := hsec i 0 hi
      rw [hT0] at this
      simpa using this
  refine ⟨tracks_prism hR T (fun i => (hT1 i).1) (fun i => (hT1 i).2.1) (fun i => (hT1 i).2.2.1)
    (fun i => (hT1 i).2.2.2) hdisj hsec hlen2, fun i => ⟨?_, hodd' i⟩⟩
  have := hlen2 i
  have := hodd' i
  rcases this with ⟨k, hk⟩
  omega
theorem dom_two [Fintype V] {y : V} {N : Set V}
    (hd : {x | x ∈ N ∧ ¬ G.Adj y x}.ncard ≤ 1) {a : Fin 3 → V} (ha : ∀ i, a i ∈ N)
    (hinj : ∀ i j, i ≠ j → a i ≠ a j) : ∃ i j, i ≠ j ∧ G.Adj y (a i) ∧ G.Adj y (a j) := by
  rcases two_of_three hd (hinj 0 1 (by decide)) (hinj 0 2 (by decide)) (hinj 1 2 (by decide)) with
    h | h | h
  · refine ⟨0, 1, by decide, ?_, ?_⟩
    · by_contra hc; exact h.1 ⟨ha 0, hc⟩
    · by_contra hc; exact h.2 ⟨ha 1, hc⟩
  · refine ⟨0, 2, by decide, ?_, ?_⟩
    · by_contra hc; exact h.1 ⟨ha 0, hc⟩
    · by_contra hc; exact h.2 ⟨ha 2, hc⟩
  · refine ⟨1, 2, by decide, ?_, ?_⟩
    · by_contra hc; exact h.1 ⟨ha 1, hc⟩
    · by_contra hc; exact h.2 ⟨ha 2, hc⟩
theorem prism_ends (hR : IsAppearance J G R) {c₁ c₂ : W} {T : Fin 3 → List W}
    (hT : GoodTracks (J := J) c₁ c₂ T) (i : Fin 3) :
    (∃ s, J.Adj c₁ s ∧ (T i)[1]? = some s ∧
        (trackPath R (T i)).head? = (R c₁ s).head?) ∧
      (∃ p, J.Adj p c₂ ∧ (trackPath R (T i)).getLast? = (R p c₂).getLast?) := by
  obtain ⟨hTi, h2, hh, hl⟩ := hT.1 i
  constructor
  · obtain ⟨s, t, hst⟩ := track_cons2 h2 hh
    have hch := hTi.2.2
    rw [hst, List.isChain_cons_cons] at hch
    refine ⟨s, hch.1, by rw [hst]; rfl, ?_⟩
    rw [hst]; exact trackPath_head hR hch.1 t
  · obtain ⟨p, hp, hpe⟩ := exists_last_edge h2 hl
    exact ⟨p, edges_adj hTi.2.2 hpe, trackPath_last hR hTi.2.2 h2 hl hp⟩
end
section
variable [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem appN_head_mem (hR : IsAppearance J G R) {c x : W} (h : J.Adj c x) {v : V}
    (hv : (R c x).head? = some v) : v ∈ appN J R c := ⟨x, h, hv⟩
theorem prism_data (hR : IsAppearance J G R) {c₁ c₂ : W} {T : Fin 3 → List W}
    (hT : GoodTracks (J := J) c₁ c₂ T) (h3 : 3 ≤ (R c₁ c₂).length)
    (hodd : Odd (R c₁ c₂).length) :
    ∃ a b : Fin 3 → V, IsPrism G (fun i => trackPath R (T i)) ∧
      (∀ i, 3 ≤ (trackPath R (T i)).length ∧ Odd (trackPath R (T i)).length) ∧
      (∀ i, (trackPath R (T i)).head? = some (a i)) ∧
      (∀ i, (trackPath R (T i)).getLast? = some (b i)) ∧
      (∀ i, a i ∈ appN J R c₁) ∧ (∀ i, b i ∈ appN J R c₂) ∧
      (∀ i j, i ≠ j → a i ≠ a j) ∧ (∀ i j, i ≠ j → b i ≠ b j) ∧
      (∀ i s, (T i)[1]? = some s → (R c₁ s).head? = some (a i)) := by
  obtain ⟨hP, hlen⟩ := prism_of_tracks hR hT h3 hodd
  have hne : ∀ i, trackPath R (T i) ≠ [] := fun i => (hP.1 i).1.1
  refine ⟨fun i => (trackPath R (T i)).head (hne i), fun i => (trackPath R (T i)).getLast (hne i),
    hP, hlen, fun i => List.head?_eq_some_head _, fun i => List.getLast?_eq_some_getLast _, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro i
    obtain ⟨⟨s, hs, -, hh⟩, -⟩ := prism_ends hR hT i
    exact appN_head_mem hR hs (by rw [← hh]; exact List.head?_eq_some_head _)
  · intro i
    obtain ⟨-, ⟨p, hp, hl⟩⟩ := prism_ends hR hT i
    exact appN_head_mem hR hp.symm (by rw [app_head_rev hR hp, ← hl]; exact List.getLast?_eq_some_getLast _)
  · intro i j hij h
    simp only at h
    have hm : (trackPath R (T i)).head (hne i) ∈ trackPath R (T j) := by
      rw [h]; exact List.head_mem _
    exact hP.2.1 i j hij _ (List.head_mem _) hm
  · intro i j hij h
    simp only at h
    have hm : (trackPath R (T i)).getLast (hne i) ∈ trackPath R (T j) := by
      rw [h]; exact List.getLast_mem _
    exact hP.2.1 i j hij _ (List.getLast_mem _) hm
  · intro i s hs
    obtain ⟨⟨s', hs', hs'', hh⟩, -⟩ := prism_ends hR hT i
    rw [hs] at hs''
    simp only [Option.some.injEq] at hs''
    subst hs''
    rw [← hh]; exact List.head?_eq_some_head _
theorem dominant_major (hR : IsAppearance J G R) {c₁ c₂ : W} {y : V}
    (hy : IsDominant J G R c₁ c₂ y) {a b : Fin 3 → V} (ha : ∀ i, a i ∈ appN J R c₁)
    (hb : ∀ i, b i ∈ appN J R c₂) (hai : ∀ i j, i ≠ j → a i ≠ a j)
    (hbi : ∀ i j, i ≠ j → b i ≠ b j) : SPGT.S10.IsMajor G a b y := by
  obtain ⟨i, j, hij, h1, h2⟩ := dom_two hy.1 ha hai
  obtain ⟨k, l, hkl, h3, h4⟩ := dom_two hy.2 hb hbi
  exact ⟨⟨i, j, hij, h1, h2⟩, ⟨k, l, hkl, h3, h4⟩⟩
theorem fin3_meet : ∀ i j iu iw : Fin 3, i ≠ j → iu ≠ iw → i = iu ∨ i = iw ∨ j = iu ∨ j = iw := by
  decide
end
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {W V : Type*}
section
variable {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem unit_of_head_last {l : List V} (hnd : l.Nodup) {x : V} (h1 : l.head? = some x)
    (h2 : l.getLast? = some x) : l = [x] := by
  rcases l with _ | ⟨a, t⟩
  · simp at h1
  · simp at h1; subst h1
    rcases t with _ | ⟨b, t⟩
    · rfl
    · exfalso
      rw [List.getLast?_cons_cons] at h2
      exact (List.nodup_cons.mp hnd).1 (List.mem_of_getLast? h2)
theorem cross_adj (hR : IsAppearance J G R) {p q p' q' : W} (h : J.Adj p q) (h' : J.Adj p' q')
    (hne : s(p, q) ≠ s(p', q')) {x y : V} (hx : x ∈ R p q) (hy : y ∈ R p' q') (hxy : G.Adj x y) :
    ∃ w a a', J.Adj w a ∧ J.Adj w a' ∧ a ≠ a' ∧ s(w, a) = s(p, q) ∧ s(w, a') = s(p', q') ∧
      (R w a).head? = some x ∧ (R w a').head? = some y := by
  by_cases h1 : p = p'
  · subst h1
    have hqq : q ≠ q' := by rintro rfl; exact hne rfl
    obtain ⟨hx1, hy1⟩ := (app_near hR h h' hqq hx hy).mp hxy
    exact ⟨p, q, q', h, h', hqq, rfl, rfl, hx1, hy1⟩
  by_cases h2 : p = q'
  · subst h2
    have hy' : y ∈ R p p' := (app_mem_rev hR h').mpr hy
    have hqq : q ≠ p' := by rintro rfl; exact hne (Sym2.eq_swap)
    obtain ⟨hx1, hy1⟩ := (app_near hR h h'.symm hqq hx hy').mp hxy
    exact ⟨p, q, p', h, h'.symm, hqq, rfl, Sym2.eq_swap, hx1, hy1⟩
  by_cases h3 : q = p'
  · subst h3
    have hx' : x ∈ R q p := (app_mem_rev hR h).mpr hx
    have hpp : p ≠ q' := h2
    obtain ⟨hx1, hy1⟩ := (app_near hR h.symm h' hpp hx' hy).mp hxy
    exact ⟨q, p, q', h.symm, h', hpp, Sym2.eq_swap, rfl, hx1, hy1⟩
  by_cases h4 : q = q'
  · subst h4
    have hx' : x ∈ R q p := (app_mem_rev hR h).mpr hx
    have hy' : y ∈ R q p' := (app_mem_rev hR h').mpr hy
    obtain ⟨hx1, hy1⟩ := (app_near hR h.symm h'.symm h1 hx' hy').mp hxy
    exact ⟨q, p, p', h.symm, h'.symm, h1, Sym2.eq_swap, Sym2.eq_swap, hx1, hy1⟩
  exact absurd hxy (app_far hR h h' h1 h2 h3 h4 hx hy)
theorem appVerts_mem {v : V} (hv : v ∈ appVerts J R) : ∃ p q, J.Adj p q ∧ v ∈ R p q := hv
theorem common_end {w a a' c s s' : W} (h1 : s(w, a) = s(c, s)) (h2 : s(w, a') = s(c, s'))
    (hss : s ≠ s') (hcs : c ≠ s) (hcs' : c ≠ s') : w = c ∧ a = s ∧ a' = s' := by
  rw [Sym2.eq_iff] at h1 h2
  rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
  · exact ⟨h1, h1', h2'⟩
  · exact absurd (h1.symm.trans h2) hcs'
  · exact absurd (h2.symm.trans h1) hcs
  · exact absurd (h1.symm.trans h2) hss
theorem parity_triangle (hR : IsAppearance J G R) {c s s' : W} (h1 : J.Adj c s) (h2 : J.Adj c s')
    (h3 : J.Adj s s') (u1 : (R c s).length = 1) (u2 : (R c s').length = 1)
    (u3 : (R s s').length = 1) : False := by
  obtain ⟨col, hcol⟩ := hR.2.2.2.2
  have c1 := hcol _ _ h1
  have c2 := hcol _ _ h2
  have c3 := hcol _ _ h3
  rw [u1, Nat.cast_one] at c1
  rw [u2, Nat.cast_one] at c2
  rw [u3, Nat.cast_one] at c3
  have h2z : (2 : ZMod 2) = 0 := rfl
  have : (1 : ZMod 2) = 0 := by
    linear_combination c1 + c2 + c3 + (2 - (col c + col s + col s')) * h2z
  exact absurd this (by decide)
theorem len_one_of {l : List V} (hnd : l.Nodup) {x : V} (h1 : l.head? = some x)
    (h2 : l.getLast? = some x) : l.length = 1 := by
  rw [unit_of_head_last hnd h1 h2]; rfl
theorem two_nbrs_N (hR : IsAppearance J G R) {c : W} {v z z' : V} (hv : v ∈ appVerts J R)
    (hz : z ∈ appN J R c) (hz' : z' ∈ appN J R c) (hzz : z ≠ z') (h1 : G.Adj v z)
    (h2 : G.Adj v z') : v ∈ appN J R c := by
  obtain ⟨p, q, hpq, hvpq⟩ := hv
  obtain ⟨s, hs, hzs⟩ := hz
  obtain ⟨s', hs', hzs'⟩ := hz'
  have hss : s ≠ s' := by rintro rfl; rw [hzs] at hzs'; exact hzz (Option.some_inj.mp hzs')
  have hzm : z ∈ R c s := List.mem_of_head? hzs
  have hzm' : z' ∈ R c s' := List.mem_of_head? hzs'
  have hne : s(c, s) ≠ s(c, s') := by
    intro he; rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨h, -⟩
    · exact hss h
    · exact hs'.ne h
  by_cases e1 : s(p, q) = s(c, s)
  · exfalso
    have hv' : v ∈ R c s := by
      rcases Sym2.eq_iff.mp e1 with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · rw [← hp, ← hq]; exact hvpq
      · rw [← hp, ← hq]; exact (app_mem_rev hR hpq).mpr hvpq
    obtain ⟨w, a, a', -, -, -, e, e', hx1, -⟩ := cross_adj hR hs hs' hne hv' hzm' h2
    obtain ⟨hw, ha, -⟩ := common_end e e' hss hs.ne hs'.ne
    rw [hw, ha, hzs] at hx1
    have : z = v := Option.some_inj.mp hx1
    rw [this] at h1; exact G.loopless.irrefl _ h1
  by_cases e2 : s(p, q) = s(c, s')
  · exfalso
    have hv' : v ∈ R c s' := by
      rcases Sym2.eq_iff.mp e2 with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · rw [← hp, ← hq]; exact hvpq
      · rw [← hp, ← hq]; exact (app_mem_rev hR hpq).mpr hvpq
    obtain ⟨w, a, a', -, -, -, e, e', hx1, -⟩ := cross_adj hR hs' hs (Ne.symm hne) hv' hzm h1
    obtain ⟨hw, ha, -⟩ := common_end e e' (Ne.symm hss) hs'.ne hs.ne
    rw [hw, ha, hzs'] at hx1
    have : z' = v := Option.some_inj.mp hx1
    rw [this] at h2; exact G.loopless.irrefl _ h2
  obtain ⟨w, a, a', hwa, -, -, e, e', hx1, hy1⟩ := cross_adj hR hpq hs e1 hvpq hzm h1
  obtain ⟨w', b, b', hwb, -, -, f, f', hx2, hy2⟩ := cross_adj hR hpq hs' e2 hvpq hzm' h2
  rcases Sym2.eq_iff.mp e' with ⟨hw, -⟩ | ⟨hw, ha'⟩
  · rw [hw] at hwa hx1; exact ⟨a, hwa, hx1⟩
  rcases Sym2.eq_iff.mp f' with ⟨hw', -⟩ | ⟨hw', hb'⟩
  · rw [hw'] at hwb hx2; exact ⟨b, hwb, hx2⟩
  exfalso
  rw [hw, ha'] at hy1
  rw [hw', hb'] at hy2
  have u1 : (R c s).length = 1 := len_one_of (app_ip hR hs).2.1 hzs (by rw [← app_head_rev hR hs]; exact hy1)
  have u2 : (R c s').length = 1 := len_one_of (app_ip hR hs').2.1 hzs' (by rw [← app_head_rev hR hs']; exact hy2)
  have hpq1 : s(s, a) = s(s', b) := by rw [← hw, ← hw']; exact e.trans f.symm
  rcases Sym2.eq_iff.mp hpq1 with ⟨h, -⟩ | ⟨hb, ha⟩
  · exact hss h
  rw [hw, ha] at hwa hx1
  rw [hw', ← hb] at hx2
  have u3 : (R s s').length = 1 := len_one_of (app_ip hR hwa).2.1 hx1 (by rw [← app_head_rev hR hwa]; exact hx2)
  exact parity_triangle hR hs hs' hwa u1 u2 u3
end
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {W V : Type*}
section
variable {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem same_rung (hR : IsAppearance J G R) {u v p q : W} (huv : J.Adj u v) (hpq : J.Adj p q)
    {x : V} (hx : x ∈ R u v) (hx' : x ∈ R p q) : s(u, v) = s(p, q) := by
  by_contra h; exact app_disj hR huv hpq h hx hx'
theorem memN_rung (hR : IsAppearance J G R) {c u v : W} (huv : J.Adj u v) {x : V}
    (hx : x ∈ R u v) (hN : x ∈ appN J R c) :
    (c = u ∧ (R u v).head? = some x) ∨ (c = v ∧ (R u v).getLast? = some x) := by
  obtain ⟨w, hcw, hh⟩ := hN
  have hxm : x ∈ R c w := List.mem_of_head? hh
  rcases Sym2.eq_iff.mp (same_rung hR hcw huv hxm hx) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1; subst h2; exact Or.inl ⟨rfl, hh⟩
  · subst h1; subst h2; right; refine ⟨rfl, ?_⟩
    rw [← app_head_rev hR huv]; exact hh
theorem exists_head (hR : IsAppearance J G R) {c x : W} (h : J.Adj c x) :
    ∃ v, (R c x).head? = some v := by
  rcases hrc : R c x with _ | ⟨v, t⟩
  · exact absurd hrc (app_ne hR h)
  · exact ⟨v, rfl⟩
theorem heads_ne (hR : IsAppearance J G R) {c x x' : W} (h : J.Adj c x) (h' : J.Adj c x')
    (hxx : x ≠ x') {v v' : V} (hv : (R c x).head? = some v) (hv' : (R c x').head? = some v') :
    v ≠ v' := by
  rintro rfl
  have hne : s(c, x) ≠ s(c, x') := by
    intro he; rcases Sym2.eq_iff.mp he with ⟨-, h2⟩ | ⟨h1, h2⟩
    · exact hxx h2
    · exact h.ne h2.symm
  exact app_disj hR h h' hne (List.mem_of_head? hv) (List.mem_of_head? hv')
theorem three_heads [Fintype W] [DecidableEq W] (hJ : IsThreeConn J) (hR : IsAppearance J G R)
    {c d : W} (hcd : J.Adj c d) :
    ∃ x₁ x₂ x₃ : V, x₁ ∈ appN J R c ∧ x₂ ∈ appN J R c ∧ x₃ ∈ appN J R c ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
  obtain ⟨e, he, he1, -⟩ := three_nbrs hJ c d d hcd.ne.symm hcd.ne.symm
  obtain ⟨f, hf, hf1, hf2⟩ := three_nbrs hJ c d e hcd.ne.symm he.ne.symm
  obtain ⟨v₁, h₁⟩ := exists_head hR hcd
  obtain ⟨v₂, h₂⟩ := exists_head hR he
  obtain ⟨v₃, h₃⟩ := exists_head hR hf
  exact ⟨v₁, v₂, v₃, ⟨d, hcd, h₁⟩, ⟨e, he, h₂⟩, ⟨f, hf, h₃⟩,
    heads_ne hR hcd he (Ne.symm he1) h₁ h₂, heads_ne hR hcd hf (Ne.symm hf1) h₁ h₃,
    heads_ne hR he hf (Ne.symm hf2) h₂ h₃⟩
theorem two_adj_N [Fintype W] [DecidableEq W] [Finite V] (hJ : IsThreeConn J)
    (hR : IsAppearance J G R) {c d : W} (hcd : J.Adj c d) {y : V}
    (hy : {x | x ∈ appN J R c ∧ ¬ G.Adj y x}.ncard ≤ 1) :
    ∃ z z', z ∈ appN J R c ∧ z' ∈ appN J R c ∧ z ≠ z' ∧ G.Adj y z ∧ G.Adj y z' := by
  obtain ⟨x₁, x₂, x₃, h1, h2, h3, h12, h13, h23⟩ := three_heads hJ hR hcd
  have key : ∀ x, x ∈ appN J R c → x ∉ {x | x ∈ appN J R c ∧ ¬ G.Adj y x} → G.Adj y x := by
    intro x hx hn; by_contra h; exact hn ⟨hx, h⟩
  rcases two_of_three hy h12 h13 h23 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨x₁, x₂, h1, h2, h12, key _ h1 a, key _ h2 b⟩
  · exact ⟨x₁, x₃, h1, h3, h13, key _ h1 a, key _ h3 b⟩
  · exact ⟨x₂, x₃, h2, h3, h23, key _ h2 a, key _ h3 b⟩
theorem dom_not_mem [Fintype W] [DecidableEq W] [Finite V] (hJ : IsThreeConn J)
    (hR : IsAppearance J G R) {c₁ c₂ : W} (hc : J.Adj c₁ c₂) (h3 : 3 ≤ (R c₁ c₂).length)
    {y : V} (hy : IsDominant J G R c₁ c₂ y) : y ∉ appVerts J R := by
  intro hyL
  obtain ⟨z, z', hz, hz', hzz, h1, h2⟩ := two_adj_N hJ hR hc hy.1
  have hy1 := two_nbrs_N hR hyL hz hz' hzz h1 h2
  obtain ⟨w, w', hw, hw', hww, h1', h2'⟩ := two_adj_N hJ hR hc.symm hy.2
  have hy2 := two_nbrs_N hR hyL hw hw' hww h1' h2'
  obtain ⟨a, ha, hha⟩ := hy1
  have hm : y ∈ R c₁ a := List.mem_of_head? hha
  rcases memN_rung hR ha hm hy2 with ⟨h, -⟩ | ⟨h, hl⟩
  · exact hc.ne h.symm
  · subst h
    exact head_ne_last (app_ip hR hc).2.1 (by omega) hha hl
theorem major_dom [Finite V] {c₁ c₂ : W} {f : V} (hR : IsAppearance J G R)
    (hm : IsMajor J G (appS R) (appN J R) f) : IsDominant J G R c₁ c₂ f := by
  have side : ∀ c, {x | x ∈ appN J R c ∧ ¬ G.Adj f x}.ncard ≤ 1 := by
    intro c
    rw [Set.ncard_le_one_iff (Set.toFinite _)]
    intro x x' hx hx'
    obtain ⟨⟨v, hv, hhv⟩, hnx⟩ := hx
    obtain ⟨v', hv', hhv'⟩ := hx'.1
    have hvv := hm.2 c v v' hv hv'
      (fun hsub => hnx (hsub ⟨⟨v, hv, hhv⟩, List.mem_of_head? hhv⟩))
      (fun hsub => hx'.2 (hsub ⟨⟨v', hv', hhv'⟩, List.mem_of_head? hhv'⟩))
    subst hvv
    rw [hhv] at hhv'; exact Option.some_inj.mp hhv'
  exact ⟨side c₁, side c₂⟩
theorem sideS_mem {c₁ c₂ : W} {Y : Set V} {v : V} :
    v ∈ sideS J G R c₁ c₂ Y ↔ v ∈ R c₁ c₂ ∧ v ∉ sepSet J G R c₁ c₂ Y := Iff.rfl
theorem not_sep_of {c₁ c₂ : W} {Y : Set V} {v : V} (hvY : v ∉ Y) (hv : ¬ IsCompleteTo G v Y) :
    v ∉ sepSet J G R c₁ c₂ Y := by
  rintro (h | ⟨h, -⟩)
  · exact hvY h
  · exact hv h
theorem sep_of_N {c₁ c₂ : W} {Y : Set V} {v : V} (hv : IsCompleteTo G v Y)
    (hN : v ∈ appN J R c₁ ∨ v ∈ appN J R c₂) : v ∈ sepSet J G R c₁ c₂ Y :=
  Or.inr ⟨hv, Or.inr hN⟩
theorem no_ST [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (hG : IsBerge G)
    (hJ : IsThreeConn J) (hR : IsAppearance J G R) {c₁ c₂ : W} (hc : J.Adj c₁ c₂)
    (hodd : Odd (R c₁ c₂).length) (h3 : 3 ≤ (R c₁ c₂).length) {Y : Set V}
    (hY : IsConnectedSet Gᶜ Y) (hdom : ∀ y ∈ Y, IsDominant J G R c₁ c₂ y) {s t : V}
    (hs : s ∈ sideS J G R c₁ c₂ Y) (ht : t ∈ sideT J G R c₁ c₂ Y) : ¬ G.Adj s t := by
  intro hst
  obtain ⟨hcl1, hcl2⟩ := crst_7_5_claim1 G hG J hJ R hR c₁ c₂ hc hodd h3 Y hY hdom
  obtain ⟨⟨p, q, hpq, htpq⟩, htR, htsep⟩ := ht
  have hne : s(c₁, c₂) ≠ s(p, q) := by
    intro he
    apply htR
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact htpq
    · rw [h1, h2]; exact (app_mem_rev hR hpq).mpr htpq
  obtain ⟨w, a, a', hwa, hwa', -, e, e', hx1, hy1⟩ := cross_adj hR hc hpq hne hs.1 htpq hst
  have hsN : s ∈ appN J R w := ⟨a, hwa, hx1⟩
  have htN : t ∈ appN J R w := ⟨a', hwa', hy1⟩
  have hsY : ¬ IsCompleteTo G s Y := fun h => hs.2 (Or.inr ⟨h, Or.inr (by
    rcases Sym2.eq_iff.mp e with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl (h1 ▸ hsN)
    · exact Or.inr (h1 ▸ hsN))⟩)
  have htY : ¬ IsCompleteTo G t Y := fun h => htsep (Or.inr ⟨h, Or.inr (by
    rcases Sym2.eq_iff.mp e with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl (h1 ▸ htN)
    · exact Or.inr (h1 ▸ htN))⟩)
  have hst' : s ≠ t := by rintro rfl; exact htR hs.1
  rcases Sym2.eq_iff.mp e with ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [Set.ncard_le_one_iff (Set.toFinite _)] at hcl1
    exact hst' (hcl1 ⟨h1 ▸ hsN, hsY⟩ ⟨h1 ▸ htN, htY⟩)
  · rw [Set.ncard_le_one_iff (Set.toFinite _)] at hcl2
    exact hst' (hcl2 ⟨h1 ▸ hsN, hsY⟩ ⟨h1 ▸ htN, htY⟩)
end
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {W V : Type*}
section
variable {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem trackN (hR : IsAppearance J G R) {d₁ d₂ : W} {T : Fin 3 → List W}
    (hT : GoodTracks (J := J) d₁ d₂ T) {a b : Fin 3 → V}
    (hsec : ∀ i s, (T i)[1]? = some s → (R d₁ s).head? = some (a i))
    (hb : ∀ i, (trackPath R (T i)).getLast? = some (b i)) (i : Fin 3) {y : V}
    (hy : y ∈ trackPath R (T i)) :
    (y ∈ appN J R d₁ → y = a i) ∧ (y ∈ appN J R d₂ → y = b i) := by
  obtain ⟨⟨-, hnd, hch⟩, h2, hh, hl⟩ := hT.1 i
  obtain ⟨e, he, hye⟩ := mem_trackPath.mp hy
  have hadj := edges_adj hch he
  constructor
  · intro hN
    rcases memN_rung hR hadj hye hN with ⟨h1, hh1⟩ | ⟨h1, -⟩
    · obtain ⟨-, hs⟩ := edges_head hnd hh he (Or.inl h1.symm)
      have := hsec i e.2 hs
      rw [← h1] at hh1
      exact Option.some_inj.mp (hh1.symm.trans this)
    · obtain ⟨h1', -⟩ := edges_head hnd hh he (Or.inr h1.symm)
      exact absurd (h1'.trans h1) hadj.ne
  · intro hN
    rcases memN_rung hR hadj hye hN with ⟨h1, -⟩ | ⟨h1, hl1⟩
    · obtain ⟨h1', -⟩ := edges_last hnd hl he (Or.inl h1.symm)
      exact absurd (h1.symm.trans h1'.symm) hadj.ne
    · obtain ⟨-, hdl⟩ := edges_last hnd hl he (Or.inr h1.symm)
      have := trackPath_last hR hch h2 hl hdl
      rw [← h1] at hl1
      have hbi := hb i
      rw [this] at hbi
      exact Option.some_inj.mp (hl1.symm.trans hbi)
theorem N12_empty (hR : IsAppearance J G R) {c₁ c₂ : W} (hc : J.Adj c₁ c₂)
    (h3 : 2 ≤ (R c₁ c₂).length) {v : V} (h1 : v ∈ appN J R c₁) (h2 : v ∈ appN J R c₂) : False := by
  obtain ⟨w, hw, hh⟩ := h1
  rcases memN_rung hR hw (List.mem_of_head? hh) h2 with ⟨he, -⟩ | ⟨he, hl⟩
  · exact hc.ne he.symm
  · subst he
    exact head_ne_last (app_ip hR hc).2.1 h3 hh hl
theorem getLast?_take_succ {l : List V} {j : ℕ} (hj : j < l.length) :
    (l.take (j + 1)).getLast? = some l[j] := by
  rw [List.getLast?_eq_getElem?]
  simp [List.length_take, Nat.min_eq_left (by omega : j + 1 ≤ l.length)]
theorem complete_idx {Q : List V} (hnd : Q.Nodup) {P : V → Prop} {u w : V}
    (hu : Q.head? = some u) (hw : Q.getLast? = some w) (hP : ∀ x ∈ Q, P x → x = u ∨ x = w)
    {i : ℕ} {x : V} (hx : Q[i]? = some x) (hpx : P x) : i = 0 ∨ i + 1 = Q.length := by
  have hi : i < Q.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hx; simp at hx
  rw [List.getElem?_eq_getElem hi] at hx
  have hxe := Option.some_inj.mp hx
  rcases hP x (hxe ▸ List.getElem_mem hi) hpx with rfl | rfl
  · left; rw [← hxe] at hu; exact (head_iff hnd hi).mp hu
  · right; rw [← hxe] at hw; exact (last_iff hnd hi).mp hw
end
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {W V : Type*}
section
variable [DecidableEq W] {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
def replR (R : W → W → List V) (b₁ b₂ : W) (Q : List V) : W → W → List V :=
  fun u v => if s(u, v) = s(b₁, b₂) then (if u = b₁ then Q else Q.reverse) else R u v
theorem replR_12 (R : W → W → List V) {b₁ b₂ : W} (Q : List V) :
    replR R b₁ b₂ Q b₁ b₂ = Q := by simp [replR]
theorem replR_21 (R : W → W → List V) {b₁ b₂ : W} (hb : b₁ ≠ b₂) (Q : List V) :
    replR R b₁ b₂ Q b₂ b₁ = Q.reverse := by
  simp [replR, Sym2.eq_swap, Ne.symm hb]
theorem replR_ne (R : W → W → List V) {b₁ b₂ : W} (Q : List V) {u v : W}
    (h : s(u, v) ≠ s(b₁, b₂)) : replR R b₁ b₂ Q u v = R u v := by simp [replR, h]
theorem edge_cases {b₁ b₂ u v : W} (h : s(u, v) = s(b₁, b₂)) :
    (u = b₁ ∧ v = b₂) ∨ (u = b₂ ∧ v = b₁) := Sym2.eq_iff.mp h
theorem replace_app (hR : IsAppearance J G R) {b₁ b₂ : W} (hb : J.Adj b₁ b₂) {Q : List V}
    (hQ : IsInducedPath G Q)
    (hdisj : ∀ u v, J.Adj u v → s(u, v) ≠ s(b₁, b₂) → ∀ y ∈ Q, y ∉ R u v)
    (hfar : ∀ u v, J.Adj u v → u ≠ b₁ → u ≠ b₂ → v ≠ b₁ → v ≠ b₂ →
      ∀ y ∈ Q, ∀ z ∈ R u v, ¬ G.Adj y z)
    (hn1 : ∀ w, J.Adj b₁ w → w ≠ b₂ → ∀ y ∈ Q, ∀ z ∈ R b₁ w,
      (G.Adj y z ↔ Q.head? = some y ∧ (R b₁ w).head? = some z))
    (hn2 : ∀ w, J.Adj b₂ w → w ≠ b₁ → ∀ y ∈ Q, ∀ z ∈ R b₂ w,
      (G.Adj y z ↔ Q.getLast? = some y ∧ (R b₂ w).head? = some z))
    (hpar : Q.length % 2 = (R b₁ b₂).length % 2) :
    IsAppearance J G (replR R b₁ b₂ Q) := by
  have hbne : b₁ ≠ b₂ := hb.ne
  obtain ⟨h1, h2, h3, h4, ⟨col, hcol⟩⟩ := hR
  have hR' : IsAppearance J G R := ⟨h1, h2, h3, h4, col, hcol⟩
  have hmemQ : ∀ u v, s(u, v) = s(b₁, b₂) → ∀ y ∈ replR R b₁ b₂ Q u v, y ∈ Q := by
    intro u v he y hy
    rcases edge_cases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rwa [replR_12] at hy
    · rw [replR_21 R hbne] at hy; exact List.mem_reverse.mp hy
  refine ⟨?_, ?_, ?_, ?_, col, ?_⟩
  · intro u v huv
    by_cases he : s(u, v) = s(b₁, b₂)
    · rcases edge_cases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [replR_12, replR_21 R hbne]; exact ⟨hQ, rfl⟩
      · rw [replR_12, replR_21 R hbne]; exact ⟨ip_reverse hQ, (List.reverse_reverse Q).symm⟩
    · have he' : s(v, u) ≠ s(b₁, b₂) := by rwa [Sym2.eq_swap]
      rw [replR_ne R Q he, replR_ne R Q he']; exact h1 u v huv
  · intro u v w x huv hwx hne y hy hy'
    by_cases he : s(u, v) = s(b₁, b₂)
    · have he' : s(w, x) ≠ s(b₁, b₂) := fun h => hne (he.trans h.symm)
      rw [replR_ne R Q he'] at hy'
      exact hdisj w x hwx he' y (hmemQ u v he y hy) hy'
    · rw [replR_ne R Q he] at hy
      by_cases he' : s(w, x) = s(b₁, b₂)
      · exact hdisj u v huv he y (hmemQ w x he' y hy') hy
      · rw [replR_ne R Q he'] at hy'
        exact h2 u v w x huv hwx hne y hy hy'
  · intro u v w x huv hwx hu1 hu2 hv1 hv2 y hy z hz
    by_cases he : s(u, v) = s(b₁, b₂)
    · have he' : s(w, x) ≠ s(b₁, b₂) := by
        intro h; rcases edge_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases edge_cases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
      rw [replR_ne R Q he'] at hz
      have hyQ := hmemQ u v he y hy
      rcases edge_cases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hfar w x hwx (Ne.symm hu1) (Ne.symm hv1) (Ne.symm hu2) (Ne.symm hv2) y hyQ z hz
      · exact hfar w x hwx (Ne.symm hv1) (Ne.symm hu1) (Ne.symm hv2) (Ne.symm hu2) y hyQ z hz
    · rw [replR_ne R Q he] at hy
      by_cases he' : s(w, x) = s(b₁, b₂)
      · have hzQ := hmemQ w x he' z hz
        intro hadj
        rcases edge_cases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hfar u v huv hu1 hu2 hv1 hv2 z hzQ y hy hadj.symm
        · exact hfar u v huv hu2 hu1 hv2 hv1 z hzQ y hy hadj.symm
      · rw [replR_ne R Q he'] at hz
        exact h3 u v w x huv hwx hu1 hu2 hv1 hv2 y hy z hz
  · intro u v w huv huw hvw y hy z hz
    by_cases he : s(u, v) = s(b₁, b₂)
    · have he' : s(u, w) ≠ s(b₁, b₂) := by
        intro h
        rcases edge_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases edge_cases he with ⟨h5, h6⟩ | ⟨h5, h6⟩
        · exact hvw (h6.trans rfl)
        · exact hbne h5
        · exact hbne h5.symm
        · exact hvw h6
      rw [replR_ne R Q he'] at hz ⊢
      rcases edge_cases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [replR_12] at hy ⊢
        exact hn1 w huw (Ne.symm hvw) y hy z hz
      · rw [replR_21 R hbne] at hy ⊢
        rw [List.head?_reverse]
        exact hn2 w huw (Ne.symm hvw) y (List.mem_reverse.mp hy) z hz
    · rw [replR_ne R Q he] at hy ⊢
      by_cases he' : s(u, w) = s(b₁, b₂)
      · rcases edge_cases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [replR_12] at hz ⊢
          rw [G.adj_comm, And.comm]
          exact hn1 v huv hvw z hz y hy
        · rw [replR_21 R hbne] at hz ⊢
          rw [List.head?_reverse, G.adj_comm, And.comm]
          exact hn2 v huv hvw z (List.mem_reverse.mp hz) y hy
      · rw [replR_ne R Q he'] at hz ⊢
        exact h4 u v w huv huw hvw y hy z hz
  · intro u v huv
    by_cases he : s(u, v) = s(b₁, b₂)
    · have hq : (Q.length : ZMod 2) = ((R b₁ b₂).length : ZMod 2) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hpar
      rcases edge_cases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [replR_12, hq]; exact hcol _ _ huv
      · rw [replR_21 R hbne, List.length_reverse, hq, hcol _ _ huv, app_rev hR' hb,
          List.length_reverse]
    · rw [replR_ne R Q he]; exact hcol u v huv
end
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {W V : Type*}
section
variable [DecidableEq W] {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem not_mem_other (hR : IsAppearance J G R) {b₁ b₂ u v : W} (hb : J.Adj b₁ b₂)
    (huv : J.Adj u v) (he : s(u, v) ≠ s(b₁, b₂)) {z : V} (hz : z ∈ R u v) : z ∉ R b₁ b₂ :=
  fun h => hR.2.1 u v b₁ b₂ huv hb he z hz h
theorem mem_app {u v : W} (huv : J.Adj u v) {z : V} (hz : z ∈ R u v) : z ∈ appVerts J R :=
  ⟨u, v, huv, hz⟩
theorem N_far (hR : IsAppearance J G R) {c u v : W} (huv : J.Adj u v) (hu : u ≠ c) (hv : v ≠ c)
    {z : V} (hz : z ∈ R u v) (hN : z ∈ appN J R c) : False := by
  rcases memN_rung hR huv hz hN with ⟨h, -⟩ | ⟨h, -⟩
  · exact hu h.symm
  · exact hv h.symm
theorem N_at (hR : IsAppearance J G R) {c w : W} (hw : J.Adj c w) {z : V} (hz : z ∈ R c w)
    (hN : z ∈ appN J R c) : (R c w).head? = some z := by
  rcases memN_rung hR hw hz hN with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h hw.ne
theorem head_mem_N {c w : W} (hw : J.Adj c w) {z : V} (hz : (R c w).head? = some z) :
    z ∈ appN J R c := ⟨w, hw, hz⟩
theorem replace_std (hR : IsAppearance J G R) {b₁ b₂ : W} (hb : J.Adj b₁ b₂) {P : List V}
    (hP : IsInducedPath G P) (hPd : ∀ z ∈ P, z ∉ appVerts J R) {p₁ p₂ : V}
    (h₁ : P.head? = some p₁) (h₂ : P.getLast? = some p₂)
    (hp₁ : ∀ x ∈ appN J R b₁, x ∉ R b₁ b₂ → G.Adj p₁ x)
    (hp₂ : ∀ x ∈ appN J R b₂, x ∉ R b₁ b₂ → G.Adj p₂ x)
    (hPe : ∀ z ∈ P, ∀ x ∈ appVerts J R, x ∉ R b₁ b₂ → G.Adj z x →
      (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ appN J R b₂))
    (hpar : P.length % 2 = (R b₁ b₂).length % 2) :
    IsAppearance J G (replR R b₁ b₂ P) := by
  apply replace_app hR hb hP
  · intro u v huv he y hy hy'
    exact hPd y hy (mem_app huv hy')
  · intro u v huv hu1 hu2 hv1 hv2 y hy z hz hadj
    have he : s(u, v) ≠ s(b₁, b₂) := by
      intro h; rcases edge_cases h with ⟨h, -⟩ | ⟨h, -⟩
      · exact hu1 h
      · exact hu2 h
    rcases hPe y hy z (mem_app huv hz) (not_mem_other hR hb huv he hz) hadj with
      ⟨-, hN⟩ | ⟨-, hN⟩
    · exact N_far hR huv (Ne.symm (Ne.symm hu1)) hv1 hz hN
    · exact N_far hR huv hu2 hv2 hz hN
  · intro w hw hw2 y hy z hz
    have he : s(b₁, w) ≠ s(b₁, b₂) := by
      intro h; rcases edge_cases h with ⟨-, h⟩ | ⟨h, -⟩
      · exact hw2 h
      · exact hb.ne h
    have hzn := not_mem_other hR hb hw he hz
    constructor
    · intro hadj
      rcases hPe y hy z (mem_app hw hz) hzn hadj with ⟨rfl, hN⟩ | ⟨-, hN⟩
      · exact ⟨h₁, N_at hR hw hz hN⟩
      · exfalso
        rcases memN_rung hR hw hz hN with ⟨h, -⟩ | ⟨h, -⟩
        · exact hb.ne h.symm
        · exact hw2 h.symm
    · rintro ⟨hy1, hz1⟩
      rw [h₁] at hy1; cases Option.some_inj.mp hy1
      exact hp₁ z (head_mem_N hw hz1) hzn
  · intro w hw hw1 y hy z hz
    have he : s(b₂, w) ≠ s(b₁, b₂) := by
      intro h; rcases edge_cases h with ⟨h, -⟩ | ⟨h, h'⟩
      · exact hb.ne h.symm
      · exact hw1 h'
    have hzn := not_mem_other hR hb hw he hz
    constructor
    · intro hadj
      rcases hPe y hy z (mem_app hw hz) hzn hadj with ⟨-, hN⟩ | ⟨rfl, hN⟩
      · exfalso
        rcases memN_rung hR hw hz hN with ⟨h, -⟩ | ⟨h, -⟩
        · exact hb.ne h
        · exact hw1 h.symm
      · exact ⟨h₂, N_at hR hw hz hN⟩
    · rintro ⟨hy1, hz1⟩
      rw [h₂] at hy1; cases Option.some_inj.mp hy1
      exact hp₂ z (head_mem_N hw hz1) hzn
  · exact hpar
end
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {W V : Type*}
theorem mem_drop_idx {L : List V} {k : ℕ} {y : V} (hy : y ∈ L.drop k) :
    ∃ j, k ≤ j ∧ ∃ h : j < L.length, L[j] = y := by
  obtain ⟨m, hm, hmy⟩ := List.getElem_of_mem hy
  rw [List.getElem_drop] at hmy
  rw [List.length_drop] at hm
  exact ⟨k + m, by omega, by omega, hmy⟩
theorem drop_head {L : List V} {k : ℕ} (hk : k < L.length) : (L.drop k).head? = some L[k] := by
  simp [List.head?_drop, List.getElem?_eq_getElem hk]
theorem drop_last {L : List V} {k : ℕ} (hk : k < L.length) : (L.drop k).getLast? = L.getLast? := by
  rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, List.getElem?_drop, List.length_drop]
  congr 1; omega
section
variable [Fintype W] [DecidableEq W] {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem trackN_last (hR : IsAppearance J G R) {d₁ d₂ : W} {T : Fin 3 → List W}
    (hT : GoodTracks (J := J) d₁ d₂ T) (i : Fin 3) {y : V}
    (hy : y ∈ trackPath R (T i)) (hN : y ∈ appN J R d₂) :
    (trackPath R (T i)).getLast? = some y := by
  obtain ⟨⟨-, hnd, hch⟩, h2, hh, hl⟩ := hT.1 i
  obtain ⟨e, he, hye⟩ := mem_trackPath.mp hy
  have hadj := edges_adj hch he
  rcases memN_rung hR hadj hye hN with ⟨h1, -⟩ | ⟨h1, hl1⟩
  · obtain ⟨h1', -⟩ := edges_last hnd hl he (Or.inl h1.symm)
    exact absurd (h1.symm.trans h1'.symm) hadj.ne
  · obtain ⟨-, hdl⟩ := edges_last hnd hl he (Or.inr h1.symm)
    have := trackPath_last hR hch h2 hl hdl
    rw [← h1] at hl1
    rw [this]; exact hl1
theorem replace_a (hG : IsBerge G) (hJ : IsThreeConn J) (hR : IsAppearance J G R)
    {b₁ b₂ : W} (hb : J.Adj b₁ b₂) {r₁ r₂ : V} (hr₁ : (R b₁ b₂).head? = some r₁)
    (hr₂ : (R b₁ b₂).getLast? = some r₂)
    {P : List V} (hP : IsInducedPath G P) (hPd : ∀ z ∈ P, z ∉ appVerts J R) {p₁ p₂ : V}
    (h₁ : P.head? = some p₁) (h₂ : P.getLast? = some p₂)
    (hp₁ : ∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x)
    (hx : ∃ x ∈ R b₁ b₂, x ≠ r₁ ∧ G.Adj p₂ x)
    (hPe : ∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
      (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ R b₁ b₂)) :
    ∃ k, 1 ≤ k ∧ k < (R b₁ b₂).length ∧
      IsAppearance J G (replR R b₁ b₂ (P ++ (R b₁ b₂).drop k)) ∧
      (P ++ (R b₁ b₂).drop k).length % 2 = (R b₁ b₂).length % 2 := by
  classical
  set L := R b₁ b₂ with hLdef
  have hLip : IsInducedPath G L := app_ip hR hb
  have hLnd : L.Nodup := hLip.2.1
  obtain ⟨x, hxL, hxr, hpx⟩ := hx
  obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hxL
  have hi0 : i ≠ 0 := by
    rintro rfl
    apply hxr
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at hr₁
    exact hix.symm.trans (Option.some_inj.mp hr₁)
  set k := Nat.findGreatest (fun j => ∃ h : j < L.length, G.Adj p₂ L[j]) L.length with hkdef
  have hik : i ≤ k := Nat.le_findGreatest hi.le ⟨hi, hix ▸ hpx⟩
  obtain ⟨hkl, hkadj⟩ : ∃ h : k < L.length, G.Adj p₂ L[k] :=
    Nat.findGreatest_spec (P := fun j => ∃ h : j < L.length, G.Adj p₂ L[j]) hi.le ⟨hi, hix ▸ hpx⟩
  have hkmax : ∀ j (hj : j < L.length), G.Adj p₂ L[j] → j ≤ k := by
    intro j hj hadj
    by_contra hc
    exact Nat.findGreatest_is_greatest (P := fun j => ∃ h : j < L.length, G.Adj p₂ L[j])
      (by omega) hj.le ⟨hj, hadj⟩
  have hk1 : 1 ≤ k := by omega
  have hLapp : ∀ y ∈ L, y ∈ appVerts J R := fun y hy => mem_app hb hy
  have hPL : ∀ z ∈ P, z ∉ L := fun z hz hzL => hPd z hz (hLapp z hzL)
  have hDL : ∀ y ∈ L.drop k, y ∈ L ∧ y ≠ r₁ := by
    intro y hy
    obtain ⟨j, hj, hjl, hjy⟩ := mem_drop_idx hy
    refine ⟨hjy ▸ List.getElem_mem hjl, ?_⟩
    rintro rfl
    rw [← hjy, head_iff hLnd hjl] at hr₁
    omega
  have hNL : ∀ y ∈ L, y ∈ appN J R b₁ → y = r₁ := by
    intro y hy hN
    rcases memN_rung hR hb hy hN with ⟨-, h⟩ | ⟨h, -⟩
    · exact Option.some_inj.mp (h.symm.trans hr₁)
    · exact absurd h hb.ne
  set Q := P ++ L.drop k with hQdef
  have hPne : P ≠ [] := hP.1
  have hQh : Q.head? = some p₁ := by rw [hQdef, List.head?_append_of_ne_nil _ hPne]; exact h₁
  have hDne : L.drop k ≠ [] := by simp; omega
  have hQl : Q.getLast? = some r₂ := by
    rw [hQdef, List.getLast?_append_of_ne_nil _ hDne, drop_last hkl]; exact hr₂
  have hQip : IsInducedPath G Q := by
    apply ip_append hP (ip_drop hLip hkl)
    · intro z hz hz'; exact hPL z hz (hDL z hz').1
    · intro z hz y hy
      obtain ⟨hyL, hyr⟩ := hDL y hy
      constructor
      · intro hadj
        rcases hPe z hz y (hLapp y hyL) hyr hadj with ⟨-, hN⟩ | ⟨rfl, -⟩
        · exact absurd (hNL y hyL hN) hyr
        · refine ⟨h₂, ?_⟩
          obtain ⟨j, hj, hjl, hjy⟩ := mem_drop_idx hy
          have := hkmax j hjl (hjy ▸ hadj)
          have hjk : j = k := by omega
          subst hjk
          rw [drop_head hkl, hjy]
      · rintro ⟨hz2, hy2⟩
        rw [h₂] at hz2; cases Option.some_inj.mp hz2
        rw [drop_head hkl] at hy2; cases Option.some_inj.mp hy2
        exact hkadj
  have hpar : Q.length % 2 = L.length % 2 := by
    obtain ⟨x₁, hx₁, hx₁b, -⟩ := three_nbrs hJ b₂ b₁ b₁ hb.ne hb.ne
    obtain ⟨x₂, hx₂, hx₂b, hx₂1⟩ := three_nbrs hJ b₂ b₁ x₁ hb.ne hx₁.ne.symm
    obtain ⟨T, hT, -, -⟩ := tracks_via hJ hb.symm hx₁ hx₂ (Ne.symm hx₂1) hx₁b hx₂b
    have hT0 : trackPath R (T 0) = L.reverse := by
      rw [hT.2.2.2, trackPath_cons2, trackPath_single, List.append_nil, hLdef, app_rev hR hb]
    have hL2 : 2 ≤ L.length := by omega
    have hlen2 : ∀ i, 2 ≤ (trackPath R (T i)).length := by
      intro i
      by_cases hi : i = 0
      · subst hi; rw [hT0, List.length_reverse]; exact hL2
      · obtain ⟨hTi, h2, hh, hl⟩ := hT.1 i
        apply trackPath_two hR hTi h2 hh hl
        have := hT.2.2.1 i 0 hi
        rw [hT.2.2.2] at this
        simpa using this
    have hPr := tracks_prism hR T (fun i => (hT.1 i).1) (fun i => (hT.1 i).2.1)
      (fun i => (hT.1 i).2.2.1) (fun i => (hT.1 i).2.2.2) hT.2.1 hT.2.2.1 hlen2
    have hpL : ∀ y ∈ trackPath R (T 1), y ∈ appVerts J R := by
      intro y hy
      obtain ⟨e, he, hye⟩ := mem_trackPath.mp hy
      exact ⟨e.1, e.2, edges_adj (hT.1 1).1.2.2 he, hye⟩
    have hL1 : ∀ y ∈ trackPath R (T 1), y ∉ L := by
      intro y hy hyL
      have h0 : y ∈ trackPath R (T 0) := by rw [hT0]; exact List.mem_reverse.mpr hyL
      exact hPr.2.1 0 1 (by decide) y h0 hy
    obtain ⟨-, ⟨p, hp, hpl⟩⟩ := prism_ends hR hT 1
    rw [app_last_rev hR hp.symm] at hpl
    obtain ⟨z₁, hz₁⟩ : ∃ z, (trackPath R (T 1)).getLast? = some z :=
      ⟨_, List.getLast?_eq_some_getLast (hPr.1 1).1.1⟩
    have hz₁N : z₁ ∈ appN J R b₁ := ⟨p, hp.symm, by rw [← hpl, hz₁]⟩
    have hz₁m : z₁ ∈ trackPath R (T 1) := List.mem_of_getLast? hz₁
    have hz₁r : z₁ ≠ r₁ := by
      rintro rfl; exact hL1 _ hz₁m (List.mem_of_head? hr₁)
    have hT0h : (trackPath R (T 0)).head? = some r₂ := by
      rw [hT0, List.head?_reverse]; exact hr₂
    have hT0l : (trackPath R (T 0)).getLast? = some r₁ := by
      rw [hT0, List.getLast?_reverse]; exact hr₁
    have hT1ip : IsInducedPath G (trackPath R (T 1)) := (hPr.1 1).1
    have hev := hole_even hG hQip hT1ip
      (by
        intro z hz hz'
        rcases List.mem_append.mp hz with h | h
        · exact hPd z h (hpL z hz')
        · exact hL1 z hz' (hDL z h).1)
      (by
        intro z hz y hy
        rcases List.mem_append.mp hz with hzP | hzD
        · constructor
          · intro hadj
            have hyr : y ≠ r₁ := by
              rintro rfl; exact hL1 _ hy (List.mem_of_head? hr₁)
            rcases hPe z hzP y (hpL y hy) hyr hadj with ⟨rfl, hN⟩ | ⟨-, hyL⟩
            · exact Or.inr ⟨hQh, trackN_last hR hT 1 hy hN⟩
            · exact absurd hyL (hL1 y hy)
          · rintro (⟨hzl, -⟩ | ⟨hzh, hyl⟩)
            · rw [hQl] at hzl; cases Option.some_inj.mp hzl
              exact absurd (List.mem_of_getLast? hr₂) (hPL _ hzP)
            · rw [hQh] at hzh; cases Option.some_inj.mp hzh
              rw [hz₁] at hyl; cases Option.some_inj.mp hyl
              exact hp₁ _ hz₁N hz₁r
        · obtain ⟨hzL, hzr⟩ := hDL z hzD
          have hz0 : z ∈ trackPath R (T 0) := by rw [hT0]; exact List.mem_reverse.mpr hzL
          rw [hPr.2.2 0 1 (by decide) z hz0 y hy, hT0h, hT0l, hQl, hQh]
          constructor
          · rintro (h | ⟨h, -⟩)
            · exact Or.inl h
            · exact absurd (Option.some_inj.mp h).symm hzr
          · rintro (h | ⟨h, -⟩)
            · exact Or.inl h
            · exact absurd ((Option.some_inj.mp h) ▸ (List.mem_of_head? h₁)) (fun h' =>
                hPd _ h' (hLapp z hzL)))
      (by have := hlen2 1; rw [hQdef, List.length_append]
          have : 1 ≤ P.length := List.length_pos_iff.mpr hP.1
          have : 1 ≤ (L.drop k).length := List.length_pos_iff.mpr hDne
          omega)
    obtain ⟨col, hcol⟩ := hR.2.2.2.2
    obtain ⟨hTi, h2, hh, hl⟩ := hT.1 1
    have htl := trackPath_len hR col hcol hTi.2.2 h2 hh hl
    rw [add_comm, hcol _ _ hb] at htl
    apply (ZMod.natCast_eq_natCast_iff' _ _ 2).mp
    have h0 : ((Q.length + (trackPath R (T 1)).length : ℕ) : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff_even).mpr hev
    push_cast at h0
    rw [htl] at h0
    have h2' : (2 : ZMod 2) = 0 := rfl
    linear_combination h0 - (L.length : ZMod 2) * h2'
  exact ⟨k, hk1, hkl, replace_app hR hb hQip
    (by
      intro u v huv he y hy hy'
      rcases List.mem_append.mp hy with h | h
      · exact hPd y h (mem_app huv hy')
      · exact not_mem_other hR hb huv he hy' (hDL y h).1)
    (by
      intro u v huv hu1 hu2 hv1 hv2 y hy z hz hadj
      have he : s(u, v) ≠ s(b₁, b₂) := by
        intro h; rcases edge_cases h with ⟨h, -⟩ | ⟨h, -⟩
        · exact hu1 h
        · exact hu2 h
      have hzL := not_mem_other hR hb huv he hz
      rcases List.mem_append.mp hy with h | h
      · have hzr : z ≠ r₁ := by rintro rfl; exact hzL (List.mem_of_head? hr₁)
        rcases hPe y h z (mem_app huv hz) hzr hadj with ⟨-, hN⟩ | ⟨-, hzL'⟩
        · exact N_far hR huv hu1 hv1 hz hN
        · exact hzL hzL'
      · exact app_far hR hb huv (Ne.symm hu1) (Ne.symm hv1) (Ne.symm hu2) (Ne.symm hv2)
          (hDL y h).1 hz hadj)
    (by
      intro w hw hw2 y hy z hz
      have he : s(b₁, w) ≠ s(b₁, b₂) := by
        intro h; rcases edge_cases h with ⟨-, h⟩ | ⟨h, -⟩
        · exact hw2 h
        · exact hb.ne h
      have hzL := not_mem_other hR hb hw he hz
      have hzr : z ≠ r₁ := by rintro rfl; exact hzL (List.mem_of_head? hr₁)
      rcases List.mem_append.mp hy with h | h
      · constructor
        · intro hadj
          rcases hPe y h z (mem_app hw hz) hzr hadj with ⟨rfl, hN⟩ | ⟨-, hzL'⟩
          · exact ⟨hQh, N_at hR hw hz hN⟩
          · exact absurd hzL' hzL
        · rintro ⟨hy1, hz1⟩
          rw [hQh] at hy1; cases Option.some_inj.mp hy1
          exact hp₁ z (head_mem_N hw hz1) hzr
      · obtain ⟨hyL, hyr⟩ := hDL y h
        rw [app_near hR hb hw (Ne.symm hw2) hyL hz, hQh]
        constructor
        · rintro ⟨h1, -⟩; exact absurd (Option.some_inj.mp (h1.symm.trans hr₁)) hyr
        · rintro ⟨h1, -⟩
          cases Option.some_inj.mp h1
          exact absurd (List.mem_of_head? h₁) (fun h' => hPd _ h' (hLapp _ hyL)))
    (by
      intro w hw hw1 y hy z hz
      have he : s(b₂, w) ≠ s(b₁, b₂) := by
        intro h; rcases edge_cases h with ⟨h, -⟩ | ⟨h, h'⟩
        · exact hb.ne h.symm
        · exact hw1 h'
      have hzL := not_mem_other hR hb hw he hz
      have hzr : z ≠ r₁ := by rintro rfl; exact hzL (List.mem_of_head? hr₁)
      rcases List.mem_append.mp hy with h | h
      · constructor
        · intro hadj
          rcases hPe y h z (mem_app hw hz) hzr hadj with ⟨-, hN⟩ | ⟨-, hzL'⟩
          · exfalso
            rcases memN_rung hR hw hz hN with ⟨h', -⟩ | ⟨h', -⟩
            · exact hb.ne h'
            · exact hw1 h'.symm
          · exact absurd hzL' hzL
        · rintro ⟨hy1, -⟩
          rw [hQl] at hy1; cases Option.some_inj.mp hy1
          exact absurd (List.mem_of_getLast? hr₂) (hPL _ h)
      · obtain ⟨hyL, -⟩ := hDL y h
        have hyL' : y ∈ R b₂ b₁ := (app_mem_rev hR hb).mpr hyL
        rw [app_near hR hb.symm hw (Ne.symm hw1) hyL' hz, hQl, app_head_rev hR hb]
        rw [← hLdef, hr₂])
    hpar, hpar⟩
end
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {W V : Type*}
theorem rr_main [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W) (hJ : IsThreeConn J)
    (R : W → W → List V) (hR : IsAppearance J G R)
    (P : List V) (hP : IsInducedPath G P) (hPd : ∀ z ∈ P, z ∉ appVerts J R) (p₁ p₂ : V)
    (h₁ : P.head? = some p₁) (h₂ : P.getLast? = some p₂)
    (b₁ b₂ : W) (r₁ r₂ : V) (hb : J.Adj b₁ b₂) (hr₁ : (R b₁ b₂).head? = some r₁)
    (hr₂ : (R b₁ b₂).getLast? = some r₂)
    (hcase : ((∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∃ x ∈ R b₁ b₂, x ≠ r₁ ∧ G.Adj p₂ x) ∧
              ∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
                (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ R b₁ b₂)) ∨
           ((∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∀ x ∈ appN J R b₂, x ≠ r₂ → G.Adj p₂ x) ∧
              (∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x →
                (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ appN J R b₂)) ∧
              P.length % 2 = (R b₁ b₂).length % 2) ∨
           (p₁ = p₂ ∧ (∀ x, x ∈ appN J R b₁ ∨ x ∈ appN J R b₂ → x ≠ r₁ → x ≠ r₂ → G.Adj p₁ x) ∧
              (∀ x ∈ appVerts J R, G.Adj p₁ x →
                x ∈ appN J R b₁ ∨ x ∈ appN J R b₂ ∨ x ∈ R b₁ b₂) ∧
              Even ((R b₁ b₂).length - 1)) ∨
           (r₁ = r₂ ∧ (∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∀ x ∈ appN J R b₂, x ≠ r₂ → G.Adj p₂ x) ∧
              (∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
                (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ appN J R b₂)) ∧
              Even (P.length - 1))) :
    ∃ R' : W → W → List V, IsAppearance J G R' ∧
      (∀ u v, J.Adj u v → s(u, v) ≠ s(b₁, b₂) → R' u v = R u v) ∧
      (R' b₁ b₂).head? = some p₁ ∧ (∀ z ∈ P, z ∈ R' b₁ b₂) ∧
      (R' b₁ b₂).length % 2 = (R b₁ b₂).length % 2 ∧
      (∀ z ∈ R' b₁ b₂, z ∈ P ∨ (z ∈ R b₁ b₂ ∧ z ≠ r₁)) ∧
      (((∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧ (∃ x ∈ R b₁ b₂, x ≠ r₁ ∧ G.Adj p₂ x) ∧
        ∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
          (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ R b₁ b₂)) →
        (R' b₁ b₂).getLast? = some r₂) ∧
      (¬ ((∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧ (∃ x ∈ R b₁ b₂, x ≠ r₁ ∧ G.Adj p₂ x) ∧
        ∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
          (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ R b₁ b₂)) →
        R' b₁ b₂ = P) := by
  have hr₁m : r₁ ∈ R b₁ b₂ := List.mem_of_head? hr₁
  have hr₂m : r₂ ∈ R b₁ b₂ := List.mem_of_getLast? hr₂
  have hPne : P ≠ [] := hP.1
  by_cases hA : (∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧ (∃ x ∈ R b₁ b₂, x ≠ r₁ ∧ G.Adj p₂ x) ∧
        ∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
          (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ R b₁ b₂)
  · obtain ⟨hp1, hx, hPe⟩ := hA
    obtain ⟨k, hk1, hkl, happ, hpar⟩ :=
      replace_a hG hJ hR hb hr₁ hr₂ hP hPd h₁ h₂ hp1 hx hPe
    have hDne : (R b₁ b₂).drop k ≠ [] := by simp; omega
    refine ⟨replR R b₁ b₂ (P ++ (R b₁ b₂).drop k), happ, fun u v _ he => replR_ne R _ he,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [replR_12, List.head?_append_of_ne_nil _ hPne]; exact h₁
    · intro z hz; rw [replR_12]; exact List.mem_append_left _ hz
    · rw [replR_12]; exact hpar
    · intro z hz
      rw [replR_12] at hz
      rcases List.mem_append.mp hz with h | h
      · exact Or.inl h
      · right
        obtain ⟨j, hj, hjl, hjy⟩ := mem_drop_idx h
        refine ⟨hjy ▸ List.getElem_mem hjl, ?_⟩
        rintro rfl
        rw [← hjy, head_iff (app_ip hR hb).2.1 hjl] at hr₁
        omega
    · intro _
      rw [replR_12, List.getLast?_append_of_ne_nil _ hDne, drop_last hkl]; exact hr₂
    · intro h; exact absurd ⟨hp1, hx, hPe⟩ h
  · 
    have hstd : IsAppearance J G (replR R b₁ b₂ P) ∧ P.length % 2 = (R b₁ b₂).length % 2 := by
      rcases hcase with ha | ⟨hp1, hp2, hPe, hpar⟩ | ⟨hpp, hp1, hPe, hev⟩ | ⟨hrr, hp1, hp2, hPe, hev⟩
      · exact absurd ha hA
      · refine ⟨replace_std hR hb hP hPd h₁ h₂ (fun x hx hxL => hp1 x hx ?_)
          (fun x hx hxL => hp2 x hx ?_) (fun z hz x hx _ hadj => hPe z hz x hx hadj) hpar, hpar⟩
        · rintro rfl; exact hxL hr₁m
        · rintro rfl; exact hxL hr₂m
      · subst hpp
        have hPu : P = [p₁] := unit_of_head_last hP.2.1 h₁ h₂
        have hL1 : 1 ≤ (R b₁ b₂).length := List.length_pos_iff.mpr (app_ne hR hb)
        have hpar : P.length % 2 = (R b₁ b₂).length % 2 := by
          rw [hPu]; obtain ⟨m, hm⟩ := hev; simp; omega
        refine ⟨replace_std hR hb hP hPd h₁ h₂ ?_ ?_ ?_ hpar, hpar⟩
        · intro x hx hxL
          exact hp1 x (Or.inl hx) (by rintro rfl; exact hxL hr₁m) (by rintro rfl; exact hxL hr₂m)
        · intro x hx hxL
          exact hp1 x (Or.inr hx) (by rintro rfl; exact hxL hr₁m) (by rintro rfl; exact hxL hr₂m)
        · intro z hz x hx hxL hadj
          rw [hPu] at hz; simp at hz; subst hz
          rcases hPe x hx hadj with h | h | h
          · exact Or.inl ⟨rfl, h⟩
          · exact Or.inr ⟨rfl, h⟩
          · exact absurd h hxL
      · subst hrr
        have hLu : R b₁ b₂ = [r₁] := unit_of_head_last (app_ip hR hb).2.1 hr₁ hr₂
        have hP1 : 1 ≤ P.length := List.length_pos_iff.mpr hPne
        have hpar : P.length % 2 = (R b₁ b₂).length % 2 := by
          rw [hLu]; obtain ⟨m, hm⟩ := hev; simp; omega
        refine ⟨replace_std hR hb hP hPd h₁ h₂ (fun x hx hxL => hp1 x hx ?_)
          (fun x hx hxL => hp2 x hx ?_) (fun z hz x hx hxL hadj => hPe z hz x hx ?_ hadj) hpar,
          hpar⟩
        · rintro rfl; exact hxL hr₁m
        · rintro rfl; exact hxL hr₁m
        · rintro rfl; exact hxL hr₁m
    refine ⟨replR R b₁ b₂ P, hstd.1, fun u v _ he => replR_ne R _ he, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [replR_12]; exact h₁
    · intro z hz; rw [replR_12]; exact hz
    · rw [replR_12]; exact hstd.2
    · intro z hz; rw [replR_12] at hz; exact Or.inl hz
    · intro h; exact absurd h hA
    · intro _; exact replR_12 R P
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58 S58F
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W) (hJ : IsThreeConn J)
    (R : W → W → List V) (hR : IsAppearance J G R)
    (P : List V) (hP : IsInducedPath G P) (hPd : ∀ z ∈ P, z ∉ appVerts J R) (p₁ p₂ : V)
    (h₁ : P.head? = some p₁) (h₂ : P.getLast? = some p₂)
    (b₁ b₂ : W) (r₁ r₂ : V) (hb : J.Adj b₁ b₂) (hr₁ : (R b₁ b₂).head? = some r₁)
    (hr₂ : (R b₁ b₂).getLast? = some r₂)
    (hcase : ((∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∃ x ∈ R b₁ b₂, x ≠ r₁ ∧ G.Adj p₂ x) ∧
              ∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
                (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ R b₁ b₂)) ∨
           ((∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∀ x ∈ appN J R b₂, x ≠ r₂ → G.Adj p₂ x) ∧
              (∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x →
                (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ appN J R b₂)) ∧
              P.length % 2 = (R b₁ b₂).length % 2) ∨
           (p₁ = p₂ ∧ (∀ x, x ∈ appN J R b₁ ∨ x ∈ appN J R b₂ → x ≠ r₁ → x ≠ r₂ → G.Adj p₁ x) ∧
              (∀ x ∈ appVerts J R, G.Adj p₁ x →
                x ∈ appN J R b₁ ∨ x ∈ appN J R b₂ ∨ x ∈ R b₁ b₂) ∧
              Even ((R b₁ b₂).length - 1)) ∨
           (r₁ = r₂ ∧ (∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∀ x ∈ appN J R b₂, x ≠ r₂ → G.Adj p₂ x) ∧
              (∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
                (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ appN J R b₂)) ∧
              Even (P.length - 1))) :
    ∃ R' : W → W → List V, IsAppearance J G R' ∧
      (∀ u v, J.Adj u v → s(u, v) ≠ s(b₁, b₂) → R' u v = R u v) ∧
      (R' b₁ b₂).head? = some p₁ ∧ (∀ z ∈ P, z ∈ R' b₁ b₂) ∧
      (R' b₁ b₂).length % 2 = (R b₁ b₂).length % 2 ∧
      (∀ z ∈ R' b₁ b₂, z ∈ P ∨ (z ∈ R b₁ b₂ ∧ z ≠ r₁)) ∧
      (((∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧ (∃ x ∈ R b₁ b₂, x ≠ r₁ ∧ G.Adj p₂ x) ∧
        ∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
          (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ R b₁ b₂)) →
        (R' b₁ b₂).getLast? = some r₂) ∧
      (¬ ((∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧ (∃ x ∈ R b₁ b₂, x ≠ r₁ ∧ G.Adj p₂ x) ∧
        ∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
          (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ R b₁ b₂)) →
        R' b₁ b₂ = P) :=
  rr_main G hG J hJ R hR P hP hPd p₁ p₂ h₁ h₂ b₁ b₂ r₁ r₂ hb hr₁ hr₂ hcase
