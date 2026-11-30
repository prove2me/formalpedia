-- Prove2me | solution 1 for SPGT.S10.lemma_10_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:05:25.544167+00:00
-- url     : https://prove2.me/submissions/f03d1363-032c-45e2-bf81-13e0d8856df1

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Theorems.hex_d6.hex_66.Thm_SPGT_Tools_prism_parity
import Theorems.hex_13.hex_97.Thm_SPGT_S10_appears_of_appearance
open StrongPerfectGraph.Main SPGT
set_option linter.unusedVariables false
namespace SPGT.S10B2
variable {V : Type*}
theorem lt_of_get {l : List V} {t : ℕ} {y : V} (h : l[t]? = some y) : t < l.length := by
  by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; exact absurd h (by simp)
theorem nd_idx {l : List V} (hnd : l.Nodup) {a b : ℕ} {y : V} (ha : l[a]? = some y)
    (hb : l[b]? = some y) : a = b :=
  (List.getElem?_inj (lt_of_get ha) hnd).1 (ha.trans hb.symm)
theorem ip_adj {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) {a b : ℕ} {y z : V}
    (ha : p[a]? = some y) (hb : p[b]? = some z) : G.Adj y z ↔ (a + 1 = b ∨ b + 1 = a) := by
  have hal := lt_of_get ha
  have hbl := lt_of_get hb
  rw [List.getElem?_eq_getElem hal] at ha
  rw [List.getElem?_eq_getElem hbl] at hb
  have := hp.2.2 ⟨a, hal⟩ ⟨b, hbl⟩
  simp only [List.get_eq_getElem] at this
  rw [← Option.some_inj.mp ha, ← Option.some_inj.mp hb]
  exact this
theorem ip_of {G : SimpleGraph V} {p : List V} (hne : p ≠ []) (hnd : p.Nodup)
    (h : ∀ a b y z, p[a]? = some y → p[b]? = some z → (G.Adj y z ↔ (a + 1 = b ∨ b + 1 = a))) :
    IsInducedPath G p := by
  refine ⟨hne, hnd, fun x y => ?_⟩
  simp only [List.get_eq_getElem]
  exact h x y _ _ (List.getElem?_eq_getElem x.2) (List.getElem?_eq_getElem y.2)
theorem ip_take {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) {n : ℕ} (hn : 1 ≤ n) :
    IsInducedPath G (p.take n) := by
  refine ip_of ?_ (hp.2.1.sublist (List.take_sublist _ _)) ?_
  · intro h
    rw [List.take_eq_nil_iff] at h
    rcases h with h | h
    · omega
    · exact hp.1 h
  · intro a b y z ha hb
    rw [List.getElem?_take] at ha hb
    split_ifs at ha hb
    exact ip_adj hp ha hb
theorem ip_drop {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) {n : ℕ}
    (hn : n < p.length) : IsInducedPath G (p.drop n) := by
  refine ip_of ?_ (hp.2.1.sublist (List.drop_sublist _ _)) ?_
  · intro h
    rw [List.drop_eq_nil_iff] at h
    omega
  · intro a b y z ha hb
    rw [List.getElem?_drop] at ha hb
    rw [ip_adj hp ha hb]
    omega
theorem ip_rev {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) :
    IsInducedPath G p.reverse := by
  refine ip_of (by simpa using hp.1) (List.nodup_reverse.2 hp.2.1) ?_
  intro a b y z ha hb
  have hal := lt_of_get ha
  have hbl := lt_of_get hb
  rw [List.length_reverse] at hal hbl
  rw [List.getElem?_reverse hal] at ha
  rw [List.getElem?_reverse hbl] at hb
  rw [ip_adj hp ha hb]
  omega
theorem mem_take_idx {l : List V} {n : ℕ} {y : V} (h : y ∈ l.take n) :
    ∃ p, p < n ∧ l[p]? = some y := by
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 h
  rw [List.getElem?_take] at hp
  split_ifs at hp with h1
  exact ⟨p, h1, hp⟩
theorem mem_drop_idx {l : List V} {n : ℕ} {y : V} (h : y ∈ l.drop n) :
    ∃ p, n ≤ p ∧ l[p]? = some y := by
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 h
  rw [List.getElem?_drop] at hp
  exact ⟨n + p, by omega, hp⟩
theorem getD_of_get {l : List V} {p : ℕ} {y d : V} (h : l[p]? = some y) : l.getD p d = y := by
  simp [List.getD_eq_getElem?_getD, h]
theorem even3 {G : SimpleGraph V} (hB : SPGT.RR.NoOdd G) {p1 p2 p3 : List V}
    (h1 : IsInducedPath G p1) (h2 : IsInducedPath G p2) (h3 : IsInducedPath G p3)
    (d12 : ∀ y ∈ p1, y ∉ p2) (d13 : ∀ y ∈ p1, y ∉ p3) (d23 : ∀ y ∈ p2, y ∉ p3)
    (c12 : ∀ y ∈ p1, ∀ z ∈ p2, (G.Adj y z ↔ p1.getLast? = some y ∧ p2.head? = some z))
    (c23 : ∀ y ∈ p2, ∀ z ∈ p3, (G.Adj y z ↔ p2.getLast? = some y ∧ p3.head? = some z))
    (c13 : ∀ y ∈ p1, ∀ z ∈ p3, (G.Adj y z ↔ p1.head? = some y ∧ p3.getLast? = some z))
    (h4 : 4 ≤ p1.length + p2.length + p3.length) :
    Even (p1.length + p2.length + p3.length) := by
  obtain ⟨d, hd⟩ : ∃ d, p1.head? = some d := by
    rcases h : p1 with _ | ⟨x, l⟩
    · exact absurd h h1.1
    · exact ⟨x, rfl⟩
  have l1 : 0 < p1.length := List.length_pos_iff.mpr h1.1
  have l2 : 0 < p2.length := List.length_pos_iff.mpr h2.1
  have l3 : 0 < p3.length := List.length_pos_iff.mpr h3.1
  set k1 := p1.length - 1 with hk1
  set k2 := p2.length - 1 with hk2
  set k3 := p3.length - 1 with hk3
  have I1 := SPGT.RR.IP_of_isInducedPath h1 d
  have I2 := SPGT.RR.IP_of_isInducedPath h2 d
  have I3 := SPGT.RR.IP_of_isInducedPath h3 d
  have g1 : ∀ u, u ≤ k1 → p1[u]? = some (p1.getD u d) := fun u hu =>
    SPGT.RR.getElem?_getD_of_lt d (by omega)
  have g2 : ∀ u, u ≤ k2 → p2[u]? = some (p2.getD u d) := fun u hu =>
    SPGT.RR.getElem?_getD_of_lt d (by omega)
  have g3 : ∀ u, u ≤ k3 → p3[u]? = some (p3.getD u d) := fun u hu =>
    SPGT.RR.getElem?_getD_of_lt d (by omega)
  have m1 : ∀ u, u ≤ k1 → p1.getD u d ∈ p1 := fun u hu => List.mem_of_getElem? (g1 u hu)
  have m2 : ∀ u, u ≤ k2 → p2.getD u d ∈ p2 := fun u hu => List.mem_of_getElem? (g2 u hu)
  have m3 : ∀ u, u ≤ k3 → p3.getD u d ∈ p3 := fun u hu => List.mem_of_getElem? (g3 u hu)
  have hd1 : ∀ (l : List V) (u : ℕ) (y : V), l.Nodup → l[u]? = some y →
      (l.head? = some y ↔ u = 0) := by
    intro l u y hnd hy
    rw [List.head?_eq_getElem?]
    constructor
    · intro h; exact (nd_idx hnd hy h)
    · intro h; subst h; exact hy
  have hl1 : ∀ (l : List V) (u : ℕ) (y : V), l.Nodup → l[u]? = some y →
      (l.getLast? = some y ↔ u = l.length - 1) := by
    intro l u y hnd hy
    rw [List.getLast?_eq_getElem?]
    constructor
    · intro h; exact (nd_idx hnd hy h)
    · intro h; subst h; exact hy
  have I12 := SPGT.RR.IP.append I1 I2
    (fun a b ha hb h => d12 _ (m1 a ha) (h ▸ m2 b hb))
    (fun a b ha hb => by
      rw [c12 _ (m1 a ha) _ (m2 b hb), hl1 p1 a _ h1.2.1 (g1 a ha), hd1 p2 b _ h2.2.1 (g2 b hb)])
  have H := SPGT.RR.hole_of_append I12 I3
    (fun a b ha hb h => by
      by_cases hak : a ≤ k1
      · rw [SPGT.RR.app_le hak] at h; exact d13 _ (m1 a hak) (h ▸ m3 b hb)
      · rw [SPGT.RR.app_gt (by omega)] at h
        exact d23 _ (m2 (a - k1 - 1) (by omega)) (h ▸ m3 b hb))
    (fun a b ha hb => by
      by_cases hak : a ≤ k1
      · rw [SPGT.RR.app_le hak, c13 _ (m1 a hak) _ (m3 b hb), hd1 p1 a _ h1.2.1 (g1 a hak),
          hl1 p3 b _ h3.2.1 (g3 b hb)]
        omega
      · rw [SPGT.RR.app_gt (by omega), c23 _ (m2 (a - k1 - 1) (by omega)) _ (m3 b hb),
          hl1 p2 _ _ h2.2.1 (g2 _ (by omega)), hd1 p3 b _ h3.2.1 (g3 b hb)]
        omega)
    (by omega)
  have := H.even hB
  have e : k1 + k2 + 1 + k3 + 2 = p1.length + p2.length + p3.length := by omega
  rwa [e] at this
theorem cyc_aux (sh : Fin 4 → Fin 4 → Prop) (hs : ∀ u v, sh u v → sh v u) (h01 : ¬ sh 0 1)
    (h4 : ¬ (sh 0 2 ∧ sh 1 2 ∧ sh 0 3 ∧ sh 1 3)) (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (l1 : sh a b) (l2 : sh b c)
    (l3 : sh c d) (l4 : sh d a) : False := by
  have m1 := hs _ _ l1
  have m2 := hs _ _ l2
  have m3 := hs _ _ l3
  have m4 := hs _ _ l4
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp only [ne_eq, not_true_eq_false, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hab hac had hbc hbd hcd <;>
    first
    | exact h01 ‹_›
    | exact h4 ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
def code6 [DecidableEq V] (A B C D E F : List V) (y : V) : ℕ :=
  if y ∈ A then 12 else if y ∈ B then 3 else if y ∈ C then 5 else if y ∈ D then 6 else
    if y ∈ E then 9 else if y ∈ F then 10 else 0
theorem code6_inv [DecidableEq V] (A B C D E F : List V) (y : V) :
    (code6 A B C D E F y = 12 → y ∈ A) ∧ (code6 A B C D E F y = 3 → y ∈ B) ∧
    (code6 A B C D E F y = 5 → y ∈ C) ∧ (code6 A B C D E F y = 6 → y ∈ D) ∧
    (code6 A B C D E F y = 9 → y ∈ E) ∧ (code6 A B C D E F y = 10 → y ∈ F) := by
  unfold code6
  split_ifs <;> simp_all
def S4 (G : SimpleGraph V) (P : Fin 4 → Fin 4 → List V) (u v w : Fin 4) : Prop :=
  ∀ y ∈ P u v, ∀ z ∈ P u w, (G.Adj y z ↔ (P u v).head? = some y ∧ (P u w).head? = some z)
theorem S4_symm {G : SimpleGraph V} {P : Fin 4 → Fin 4 → List V} {u v w : Fin 4}
    (h : S4 G P u v w) : S4 G P u w v := by
  intro y hy z hz
  rw [G.adj_comm, h z hz y hy, and_comm]
theorem eqs (x y u v : V) : (x = u ∧ y = v) ↔ (some u = some x ∧ some v = some y) := by
  simp [eq_comm]
def cdM : Fin 4 → Fin 4 → ℕ := ![![0, 3, 5, 9], ![3, 0, 6, 10], ![5, 6, 0, 12], ![9, 10, 12, 0]]
theorem cd_key2 : ∀ u v w x : Fin 4, u ≠ v → w ≠ x → s(u, v) ≠ s(w, x) → cdM u v ≠ cdM w x := by
  decide
theorem cd_key3 : ∀ u v w x : Fin 4, u ≠ v → w ≠ x → u ≠ w → u ≠ x → v ≠ w → v ≠ x →
    (cdM u v = 3 ∧ cdM w x = 12) ∨ (cdM u v = 12 ∧ cdM w x = 3) ∨ (cdM u v = 5 ∧ cdM w x = 10) ∨
    (cdM u v = 10 ∧ cdM w x = 5) ∨ (cdM u v = 9 ∧ cdM w x = 6) ∨ (cdM u v = 6 ∧ cdM w x = 9) := by
  intro u v w x
  fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases x <;> simp [cdM]
def NotBoth (x y : ℕ) : Prop := ¬ (x = 2 ∧ y = 2)
def PEq (x y : ℕ) : Prop := x % 2 = y % 2
theorem par_of_prism (x y : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y) (e : Even (x - 1) ↔ Even (y - 1)) :
    PEq x y := by
  unfold PEq
  simp only [Nat.even_iff] at e
  by_cases h : (x - 1) % 2 = 0
  · have := e.1 h; omega
  · have : ¬ (y - 1) % 2 = 0 := fun h' => h (e.2 h'); omega
theorem pf_b (Li Lj Lk Lf t s : ℕ) (hik : PEq Li Lk) (hjk : PEq Lj Lk) (ht : t + 1 < Li)
    (hs : s + 1 < Lj) (hE : Even (Li - (t + 1) + (Lj - (s + 1)) + Lf)) : PEq Lf (t + s) := by
  unfold PEq at *
  rw [Nat.even_iff] at hE
  omega
theorem pf_a (Lf t s : ℕ) (hE : Even (t + 1 + Lf + (s + 1))) : PEq Lf (t + s) := by
  unfold PEq
  rw [Nat.even_iff] at hE
  omega
theorem hN_arith (Li Lj Lf t s : ℕ) (hnb : NotBoth Li Lj) (ht : t + 1 < Li) (hs : s + 1 < Lj)
    (hM : ¬ 4 ≤ Li - (t + 1) + (Lj - (s + 1)) + Lf) (lf : 1 ≤ Lf) : 4 ≤ t + 1 + Lf + (s + 1) := by
  unfold NotBoth at hnb
  omega
def colM (Lk t s : ℕ) : Fin 4 → ℕ := ![0, Lk, t + 1, s + 1]
def LM (Lk Li Lj Lf t s : ℕ) : Fin 4 → Fin 4 → ℕ :=
  ![![0, Lk, t + 1, s + 1], ![Lk, 0, Li - (t + 1), Lj - (s + 1)],
    ![t + 1, Li - (t + 1), 0, Lf], ![s + 1, Lj - (s + 1), Lf, 0]]
theorem col_arith (Lk Li Lj Lf t s : ℕ) (hik : PEq Li Lk) (hjk : PEq Lj Lk) (hf : PEq Lf (t + s))
    (ht : t + 1 < Li) (hs : s + 1 < Lj) :
    ∀ u v : Fin 4, u ≠ v → (colM Lk t s u + colM Lk t s v) % 2 = LM Lk Li Lj Lf t s u v % 2 := by
  unfold PEq at *
  intro u v h
  fin_cases u <;> fin_cases v <;> simp [colM, LM] at h ⊢ <;> omega
theorem deg_arith (Li Lj t s : ℕ) (hnb : NotBoth Li Lj) (ht : t + 1 < Li) (hs : s + 1 < Lj) :
    ¬ (t + 1 = 1 ∧ Li - (t + 1) = 1 ∧ s + 1 = 1 ∧ Lj - (s + 1) = 1) := by
  unfold NotBoth at hnb
  omega
theorem zm (x y : ℕ) (h : x % 2 = y % 2) : (x : ZMod 2) = y :=
  (ZMod.natCast_eq_natCast_iff' x y 2).2 h
set_option maxHeartbeats 1000000 in
theorem main102 [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (f : List V) (hf : IsInducedPath G f) (hfK : ∀ v ∈ f, v ∉ SPGT.S10.pverts R)
    (i j : Fin 3) (t s : ℕ) (h1 : SPGT.S10.Out1At G R i j t s f) :
    ((R i).length = 2 ∧ (R j).length = 2) ∨ AppearsK4Nondegenerate G := by
  classical
  obtain ⟨hij, ht, hs, hO⟩ := h1
  by_cases h22 : (R i).length = 2 ∧ (R j).length = 2
  · exact Or.inl h22
  right
  have hnb : NotBoth (R i).length (R j).length := h22
  clear h22
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    revert hij; fin_cases i <;> fin_cases j <;> decide
  have hB : SPGT.RR.NoOdd G := hG.1
  have irev : ∀ l : List V, IsInducedPath G l.reverse ↔ IsInducedPath G l :=
    fun l => ⟨fun h => by simpa using ip_rev h, ip_rev⟩
  have iR : ∀ m, IsInducedPath G (R m) := fun m => (hR.1 m).1
  have lR : ∀ m, 2 ≤ (R m).length := fun m => (hR.1 m).2
  have nd : ∀ m, (R m).Nodup := fun m => (iR m).2.1
  have dj : ∀ m m', m ≠ m' → ∀ x ∈ R m, x ∉ R m' := hR.2.1
  have pa : ∀ m m', m ≠ m' → ∀ x ∈ R m, ∀ y ∈ R m',
      (G.Adj x y ↔ (x = a m ∧ y = a m') ∨ (x = b m ∧ y = b m')) := by
    intro m m' h x hx y hy
    rw [hR.2.2 m m' h x hx y hy, ha m, ha m', hb m, hb m']
    simp only [Option.some.injEq]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
  have hai : ∀ m, (R m)[0]? = some (a m) := fun m => by rw [← List.head?_eq_getElem?]; exact ha m
  have hbi : ∀ m, (R m)[(R m).length - 1]? = some (b m) := fun m => by
    rw [← List.getLast?_eq_getElem?]; exact hb m
  have nb_take : ∀ m n y, n < (R m).length → y ∈ (R m).take n → y ≠ b m := by
    intro m n y hn hy hyb
    obtain ⟨p, hp, hpy⟩ := mem_take_idx hy
    have := nd_idx (nd m) hpy (hyb ▸ hbi m)
    omega
  have na_drop : ∀ m n y, 1 ≤ n → y ∈ (R m).drop n → y ≠ a m := by
    intro m n y hn hy hya
    obtain ⟨p, hp, hpy⟩ := mem_drop_idx hy
    have := nd_idx (nd m) hpy (hya ▸ hai m)
    omega
  have pv : ∀ m, ∀ y ∈ R m, y ∈ SPGT.S10.pverts R := fun m y hy => ⟨m, hy⟩
  have hfR : ∀ m, ∀ z ∈ f, z ∉ R m := fun m z hz hzm => hfK z hz (pv m z hzm)
  obtain ⟨Ti, eTi⟩ : ∃ l, l = (R i).take (t + 1) := ⟨_, rfl⟩
  obtain ⟨Di, eDi⟩ : ∃ l, l = (R i).drop (t + 1) := ⟨_, rfl⟩
  obtain ⟨Tj, eTj⟩ : ∃ l, l = (R j).take (s + 1) := ⟨_, rfl⟩
  obtain ⟨Dj, eDj⟩ : ∃ l, l = (R j).drop (s + 1) := ⟨_, rfl⟩
  have iTi : IsInducedPath G Ti := eTi ▸ ip_take (iR i) (by omega)
  have iDi : IsInducedPath G Di := eDi ▸ ip_drop (iR i) ht
  have iTj : IsInducedPath G Tj := eTj ▸ ip_take (iR j) (by omega)
  have iDj : IsInducedPath G Dj := eDj ▸ ip_drop (iR j) hs
  have lTi : Ti.length = t + 1 := by rw [eTi, List.length_take]; omega
  have lDi : Di.length = (R i).length - (t + 1) := by rw [eDi, List.length_drop]
  have lTj : Tj.length = s + 1 := by rw [eTj, List.length_take]; omega
  have lDj : Dj.length = (R j).length - (s + 1) := by rw [eDj, List.length_drop]
  have mTi : ∀ y ∈ Ti, y ∈ R i := fun y hy => List.mem_of_mem_take (eTi ▸ hy)
  have mDi : ∀ y ∈ Di, y ∈ R i := fun y hy => List.mem_of_mem_drop (eDi ▸ hy)
  have mTj : ∀ y ∈ Tj, y ∈ R j := fun y hy => List.mem_of_mem_take (eTj ▸ hy)
  have mDj : ∀ y ∈ Dj, y ∈ R j := fun y hy => List.mem_of_mem_drop (eDj ▸ hy)
  have xTi : ∀ y ∈ Ti, ∃ p, p ≤ t ∧ (R i)[p]? = some y := fun y hy => by
    obtain ⟨p, hp, h⟩ := mem_take_idx (eTi ▸ hy); exact ⟨p, by omega, h⟩
  have xDi : ∀ y ∈ Di, ∃ p, t + 1 ≤ p ∧ (R i)[p]? = some y := fun y hy => mem_drop_idx (eDi ▸ hy)
  have xTj : ∀ y ∈ Tj, ∃ p, p ≤ s ∧ (R j)[p]? = some y := fun y hy => by
    obtain ⟨p, hp, h⟩ := mem_take_idx (eTj ▸ hy); exact ⟨p, by omega, h⟩
  have xDj : ∀ y ∈ Dj, ∃ p, s + 1 ≤ p ∧ (R j)[p]? = some y := fun y hy => mem_drop_idx (eDj ▸ hy)
  have nbTi : ∀ y ∈ Ti, y ≠ b i := fun y hy => nb_take i (t + 1) y ht (eTi ▸ hy)
  have nbTj : ∀ y ∈ Tj, y ≠ b j := fun y hy => nb_take j (s + 1) y hs (eTj ▸ hy)
  have naDi : ∀ y ∈ Di, y ≠ a i := fun y hy => na_drop i (t + 1) y (by omega) (eDi ▸ hy)
  have naDj : ∀ y ∈ Dj, y ≠ a j := fun y hy => na_drop j (s + 1) y (by omega) (eDj ▸ hy)
  have hTi_h : Ti.head? = some (a i) := by rw [eTi, List.head?_take, if_neg (by omega)]; exact ha i
  have hTj_h : Tj.head? = some (a j) := by rw [eTj, List.head?_take, if_neg (by omega)]; exact ha j
  have hTi_l : Ti.getLast? = (R i)[t]? := by
    rw [List.getLast?_eq_getElem?, lTi, eTi, List.getElem?_take, if_pos (by omega)]; rfl
  have hTj_l : Tj.getLast? = (R j)[s]? := by
    rw [List.getLast?_eq_getElem?, lTj, eTj, List.getElem?_take, if_pos (by omega)]; rfl
  have hDi_h : Di.head? = (R i)[t + 1]? := by
    rw [List.head?_eq_getElem?, eDi, List.getElem?_drop]
  have hDj_h : Dj.head? = (R j)[s + 1]? := by
    rw [List.head?_eq_getElem?, eDj, List.getElem?_drop]
  have hDi_l : Di.getLast? = some (b i) := by
    rw [eDi, List.getLast?_drop, if_neg (by omega)]; exact hb i
  have hDj_l : Dj.getLast? = some (b j) := by
    rw [eDj, List.getLast?_drop, if_neg (by omega)]; exact hb j
  have dij : ∀ y ∈ R i, y ∉ R j := dj i j hij
  have dji : ∀ y ∈ R j, y ∉ R i := dj j i (Ne.symm hij)
  have X_Rk_f : ∀ y ∈ R k, ∀ z ∈ f, ¬ G.Adj y z := by
    intro y hy z hz hadj
    rw [G.adj_comm, hO z hz y (pv k y hy)] at hadj
    rcases hadj with ⟨-, h | h⟩ | ⟨-, h | h⟩
    · exact dj k i hki y hy (List.mem_of_getElem? h)
    · exact dj k i hki y hy (List.mem_of_getElem? h)
    · exact dj k j hkj y hy (List.mem_of_getElem? h)
    · exact dj k j hkj y hy (List.mem_of_getElem? h)
  have X_Ti_f : ∀ y ∈ Ti, ∀ z ∈ f, (G.Adj y z ↔ (R i)[t]? = some y ∧ f.head? = some z) := by
    intro y hy z hz
    obtain ⟨p, hp, hpy⟩ := xTi y hy
    rw [G.adj_comm, hO z hz y (pv i y (mTi y hy))]
    constructor
    · rintro (⟨h1, h | h⟩ | ⟨-, h | h⟩)
      · exact ⟨h, h1⟩
      · have := nd_idx (nd i) hpy h; omega
      · exact absurd (List.mem_of_getElem? h) (fun hh => dij y (mTi y hy) hh)
      · exact absurd (List.mem_of_getElem? h) (fun hh => dij y (mTi y hy) hh)
    · rintro ⟨h, h1⟩
      exact Or.inl ⟨h1, Or.inl h⟩
  have X_Di_f : ∀ y ∈ Di, ∀ z ∈ f, (G.Adj y z ↔ (R i)[t + 1]? = some y ∧ f.head? = some z) := by
    intro y hy z hz
    obtain ⟨p, hp, hpy⟩ := xDi y hy
    rw [G.adj_comm, hO z hz y (pv i y (mDi y hy))]
    constructor
    · rintro (⟨h1, h | h⟩ | ⟨-, h | h⟩)
      · have := nd_idx (nd i) hpy h; omega
      · exact ⟨h, h1⟩
      · exact absurd (List.mem_of_getElem? h) (fun hh => dij y (mDi y hy) hh)
      · exact absurd (List.mem_of_getElem? h) (fun hh => dij y (mDi y hy) hh)
    · rintro ⟨h, h1⟩
      exact Or.inl ⟨h1, Or.inr h⟩
  have X_Tj_f : ∀ y ∈ Tj, ∀ z ∈ f, (G.Adj y z ↔ (R j)[s]? = some y ∧ f.getLast? = some z) := by
    intro y hy z hz
    obtain ⟨p, hp, hpy⟩ := xTj y hy
    rw [G.adj_comm, hO z hz y (pv j y (mTj y hy))]
    constructor
    · rintro (⟨-, h | h⟩ | ⟨h1, h | h⟩)
      · exact absurd (List.mem_of_getElem? h) (fun hh => dji y (mTj y hy) hh)
      · exact absurd (List.mem_of_getElem? h) (fun hh => dji y (mTj y hy) hh)
      · exact ⟨h, h1⟩
      · have := nd_idx (nd j) hpy h; omega
    · rintro ⟨h, h1⟩
      exact Or.inr ⟨h1, Or.inl h⟩
  have X_Dj_f : ∀ y ∈ Dj, ∀ z ∈ f, (G.Adj y z ↔ (R j)[s + 1]? = some y ∧ f.getLast? = some z) := by
    intro y hy z hz
    obtain ⟨p, hp, hpy⟩ := xDj y hy
    rw [G.adj_comm, hO z hz y (pv j y (mDj y hy))]
    constructor
    · rintro (⟨-, h | h⟩ | ⟨h1, h | h⟩)
      · exact absurd (List.mem_of_getElem? h) (fun hh => dji y (mDj y hy) hh)
      · exact absurd (List.mem_of_getElem? h) (fun hh => dji y (mDj y hy) hh)
      · have := nd_idx (nd j) hpy h; omega
      · exact ⟨h, h1⟩
    · rintro ⟨h, h1⟩
      exact Or.inr ⟨h1, Or.inr h⟩
  have X_split_i : ∀ y ∈ Ti, ∀ z ∈ Di, (G.Adj y z ↔ (R i)[t]? = some y ∧ (R i)[t + 1]? = some z) := by
    intro y hy z hz
    obtain ⟨p, hp, hpy⟩ := xTi y hy
    obtain ⟨q, hq, hqz⟩ := xDi z hz
    rw [ip_adj (iR i) hpy hqz]
    constructor
    · intro h
      have e1 : p = t := by omega
      have e2 : q = t + 1 := by omega
      subst e1 e2; exact ⟨hpy, hqz⟩
    · rintro ⟨h1, h2⟩
      have := nd_idx (nd i) hpy h1
      have := nd_idx (nd i) hqz h2
      omega
  have X_split_j : ∀ y ∈ Tj, ∀ z ∈ Dj, (G.Adj y z ↔ (R j)[s]? = some y ∧ (R j)[s + 1]? = some z) := by
    intro y hy z hz
    obtain ⟨p, hp, hpy⟩ := xTj y hy
    obtain ⟨q, hq, hqz⟩ := xDj z hz
    rw [ip_adj (iR j) hpy hqz]
    constructor
    · intro h
      have e1 : p = s := by omega
      have e2 : q = s + 1 := by omega
      subst e1 e2; exact ⟨hpy, hqz⟩
    · rintro ⟨h1, h2⟩
      have := nd_idx (nd j) hpy h1
      have := nd_idx (nd j) hqz h2
      omega
  have pre : ∀ m m', m ≠ m' → ∀ y ∈ R m, ∀ z ∈ R m', (y ≠ b m ∨ z ≠ b m') →
      (G.Adj y z ↔ y = a m ∧ z = a m') := by
    intro m m' h y hy z hz hn
    rw [pa m m' h y hy z hz]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact h
      · rcases hn with hn | hn <;> contradiction
    · exact Or.inl
  have suf : ∀ m m', m ≠ m' → ∀ y ∈ R m, ∀ z ∈ R m', (y ≠ a m ∨ z ≠ a m') →
      (G.Adj y z ↔ y = b m ∧ z = b m') := by
    intro m m' h y hy z hz hn
    rw [pa m m' h y hy z hz]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · rcases hn with hn | hn <;> contradiction
      · exact h
    · exact Or.inr
  have nopq : ∀ m m', m ≠ m' → ∀ y ∈ R m, ∀ z ∈ R m', (y ≠ a m ∨ z ≠ a m') →
      (y ≠ b m ∨ z ≠ b m') → ¬ G.Adj y z := by
    intro m m' h y hy z hz h1 h2 hadj
    rw [suf m m' h y hy z hz h1] at hadj
    rcases h2 with h2 | h2
    · exact h2 hadj.1
    · exact h2 hadj.2
  obtain ⟨P, eP⟩ : ∃ P : Fin 4 → Fin 4 → List V, P = ![![[], R k, Ti, Tj],
      ![(R k).reverse, [], Di.reverse, Dj.reverse], ![Ti.reverse, Di, [], f],
      ![Tj.reverse, Dj, f.reverse, []]] := ⟨_, rfl⟩
  have P01 : P 0 1 = R k := by rw [eP]; rfl
  have P02 : P 0 2 = Ti := by rw [eP]; rfl
  have P03 : P 0 3 = Tj := by rw [eP]; rfl
  have P10 : P 1 0 = (R k).reverse := by rw [eP]; rfl
  have P12 : P 1 2 = Di.reverse := by rw [eP]; rfl
  have P13 : P 1 3 = Dj.reverse := by rw [eP]; rfl
  have P20 : P 2 0 = Ti.reverse := by rw [eP]; rfl
  have P21 : P 2 1 = Di := by rw [eP]; rfl
  have P23 : P 2 3 = f := by rw [eP]; rfl
  have P30 : P 3 0 = Tj.reverse := by rw [eP]; rfl
  have P31 : P 3 1 = Dj := by rw [eP]; rfl
  have P32 : P 3 2 = f.reverse := by rw [eP]; rfl
  have A1 : ∀ u v, (⊤ : SimpleGraph (Fin 4)).Adj u v →
      IsInducedPath G (P u v) ∧ P v u = (P u v).reverse := by
    intro u v h
    rw [SimpleGraph.top_adj] at h
    subst eP
    fin_cases u <;> fin_cases v <;> simp [irev, iR k, iTi, iDi, iTj, iDj, hf] at h ⊢
  let code : V → ℕ := code6 f (R k) Ti Di Tj Dj
  have nTiDi : ∀ y ∈ Ti, y ∉ Di := by
    intro y hy hy'
    obtain ⟨p, hp, h1⟩ := xTi y hy
    obtain ⟨q, hq, h2⟩ := xDi y hy'
    have := nd_idx (nd i) h1 h2; omega
  have nTjDj : ∀ y ∈ Tj, y ∉ Dj := by
    intro y hy hy'
    obtain ⟨p, hp, h1⟩ := xTj y hy
    obtain ⟨q, hq, h2⟩ := xDj y hy'
    have := nd_idx (nd j) h1 h2; omega
  have cf : ∀ y ∈ f, code y = 12 := by intro y hy; simp [code, code6, hy]
  have cRk : ∀ y ∈ R k, code y = 3 := by
    intro y hy
    have : y ∉ f := fun h => hfR k y h hy
    simp [code, code6, hy, this]
  have cTi : ∀ y ∈ Ti, code y = 5 := by
    intro y hy
    have h1 : y ∉ f := fun h => hfR i y h (mTi y hy)
    have h2 : y ∉ R k := fun h => dj k i hki y h (mTi y hy)
    simp [code, code6, hy, h1, h2]
  have cDi : ∀ y ∈ Di, code y = 6 := by
    intro y hy
    have h1 : y ∉ f := fun h => hfR i y h (mDi y hy)
    have h2 : y ∉ R k := fun h => dj k i hki y h (mDi y hy)
    have h3 : y ∉ Ti := fun h => nTiDi y h hy
    simp [code, code6, hy, h1, h2, h3]
  have cTj : ∀ y ∈ Tj, code y = 9 := by
    intro y hy
    have h1 : y ∉ f := fun h => hfR j y h (mTj y hy)
    have h2 : y ∉ R k := fun h => dj k j hkj y h (mTj y hy)
    have h3 : y ∉ Ti := fun h => dij y (mTi y h) (mTj y hy)
    have h4 : y ∉ Di := fun h => dij y (mDi y h) (mTj y hy)
    simp [code, code6, hy, h1, h2, h3, h4]
  have cDj : ∀ y ∈ Dj, code y = 10 := by
    intro y hy
    have h1 : y ∉ f := fun h => hfR j y h (mDj y hy)
    have h2 : y ∉ R k := fun h => dj k j hkj y h (mDj y hy)
    have h3 : y ∉ Ti := fun h => dij y (mTi y h) (mDj y hy)
    have h4 : y ∉ Di := fun h => dij y (mDi y h) (mDj y hy)
    have h5 : y ∉ Tj := fun h => nTjDj y h hy
    simp [code, code6, hy, h1, h2, h3, h4, h5]
  have hc : ∀ u v, u ≠ v → ∀ y ∈ P u v, code y = cdM u v := by
    intro u v h y hy
    subst eP
    fin_cases u <;> fin_cases v <;> simp [cdM] at h hy ⊢
    · exact cRk y hy
    · exact cTi y hy
    · exact cTj y hy
    · exact cRk y hy
    · exact cDi y hy
    · exact cDj y hy
    · exact cTi y hy
    · exact cDi y hy
    · exact cf y hy
    · exact cTj y hy
    · exact cDj y hy
    · exact cf y hy
  have A2 : ∀ u v w x, (⊤ : SimpleGraph (Fin 4)).Adj u v → (⊤ : SimpleGraph (Fin 4)).Adj w x →
      s(u, v) ≠ s(w, x) → ∀ y ∈ P u v, y ∉ P w x := by
    intro u v w x h1 h2 hne y hy hy'
    rw [SimpleGraph.top_adj] at h1 h2
    have e1 := hc u v h1 y hy
    have e2 := hc w x h2 y hy'
    exact cd_key2 u v w x h1 h2 hne (e1.symm.trans e2)
  have ci := fun y => code6_inv f (R k) Ti Di Tj Dj y
  have A3 : ∀ u v w x, (⊤ : SimpleGraph (Fin 4)).Adj u v → (⊤ : SimpleGraph (Fin 4)).Adj w x →
      u ≠ w → u ≠ x → v ≠ w → v ≠ x → ∀ y ∈ P u v, ∀ z ∈ P w x, ¬ G.Adj y z := by
    intro u v w x h1 h2 h3 h4 h5 h6 y hy z hz hadj
    rw [SimpleGraph.top_adj] at h1 h2
    have e1 := hc u v h1 y hy
    have e2 := hc w x h2 z hz
    rcases cd_key3 u v w x h1 h2 h3 h4 h5 h6 with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ |
        ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact X_Rk_f y ((ci y).2.1 (e1.trans k1)) z ((ci z).1 (e2.trans k2)) hadj
    · exact X_Rk_f z ((ci z).2.1 (e2.trans k2)) y ((ci y).1 (e1.trans k1)) hadj.symm
    · have hy' := (ci y).2.2.1 (e1.trans k1)
      have hz' := (ci z).2.2.2.2.2 (e2.trans k2)
      exact nopq i j hij y (mTi y hy') z (mDj z hz') (Or.inr (naDj z hz')) (Or.inl (nbTi y hy'))
        hadj
    · have hy' := (ci y).2.2.2.2.2 (e1.trans k1)
      have hz' := (ci z).2.2.1 (e2.trans k2)
      exact nopq i j hij z (mTi z hz') y (mDj y hy') (Or.inr (naDj y hy')) (Or.inl (nbTi z hz'))
        hadj.symm
    · have hy' := (ci y).2.2.2.2.1 (e1.trans k1)
      have hz' := (ci z).2.2.2.1 (e2.trans k2)
      exact nopq j i (Ne.symm hij) y (mTj y hy') z (mDi z hz') (Or.inr (naDi z hz'))
        (Or.inl (nbTj y hy')) hadj
    · have hy' := (ci y).2.2.2.1 (e1.trans k1)
      have hz' := (ci z).2.2.2.2.1 (e2.trans k2)
      exact nopq j i (Ne.symm hij) z (mTj z hz') y (mDi y hy') (Or.inr (naDi y hy'))
        (Or.inl (nbTj z hz')) hadj.symm
  have s012 : S4 G P 0 1 2 := by
    intro y hy z hz
    rw [P01] at hy ⊢; rw [P02] at hz ⊢
    rw [ha k, hTi_h, pre k i hki y hy z (mTi z hz) (Or.inr (nbTi z hz))]
    exact eqs _ _ _ _
  have s013 : S4 G P 0 1 3 := by
    intro y hy z hz
    rw [P01] at hy ⊢; rw [P03] at hz ⊢
    rw [ha k, hTj_h, pre k j hkj y hy z (mTj z hz) (Or.inr (nbTj z hz))]
    exact eqs _ _ _ _
  have s023 : S4 G P 0 2 3 := by
    intro y hy z hz
    rw [P02] at hy ⊢; rw [P03] at hz ⊢
    rw [hTi_h, hTj_h, pre i j hij y (mTi y hy) z (mTj z hz) (Or.inl (nbTi y hy))]
    exact eqs _ _ _ _
  have s102 : S4 G P 1 0 2 := by
    intro y hy z hz
    rw [P10] at hy ⊢; rw [P12] at hz ⊢
    rw [List.mem_reverse] at hy hz
    rw [List.head?_reverse, List.head?_reverse, hb k, hDi_l,
      suf k i hki y hy z (mDi z hz) (Or.inr (naDi z hz))]
    exact eqs _ _ _ _
  have s103 : S4 G P 1 0 3 := by
    intro y hy z hz
    rw [P10] at hy ⊢; rw [P13] at hz ⊢
    rw [List.mem_reverse] at hy hz
    rw [List.head?_reverse, List.head?_reverse, hb k, hDj_l,
      suf k j hkj y hy z (mDj z hz) (Or.inr (naDj z hz))]
    exact eqs _ _ _ _
  have s123 : S4 G P 1 2 3 := by
    intro y hy z hz
    rw [P12] at hy ⊢; rw [P13] at hz ⊢
    rw [List.mem_reverse] at hy hz
    rw [List.head?_reverse, List.head?_reverse, hDi_l, hDj_l,
      suf i j hij y (mDi y hy) z (mDj z hz) (Or.inl (naDi y hy))]
    exact eqs _ _ _ _
  have s201 : S4 G P 2 0 1 := by
    intro y hy z hz
    rw [P20] at hy ⊢; rw [P21] at hz ⊢
    rw [List.mem_reverse] at hy
    rw [List.head?_reverse, hTi_l, hDi_h]
    exact X_split_i y hy z hz
  have s203 : S4 G P 2 0 3 := by
    intro y hy z hz
    rw [P20] at hy ⊢; rw [P23] at hz ⊢
    rw [List.mem_reverse] at hy
    rw [List.head?_reverse, hTi_l]
    exact X_Ti_f y hy z hz
  have s213 : S4 G P 2 1 3 := by
    intro y hy z hz
    rw [P21] at hy ⊢; rw [P23] at hz ⊢
    rw [hDi_h]
    exact X_Di_f y hy z hz
  have s301 : S4 G P 3 0 1 := by
    intro y hy z hz
    rw [P30] at hy ⊢; rw [P31] at hz ⊢
    rw [List.mem_reverse] at hy
    rw [List.head?_reverse, hTj_l, hDj_h]
    exact X_split_j y hy z hz
  have s302 : S4 G P 3 0 2 := by
    intro y hy z hz
    rw [P30] at hy ⊢; rw [P32] at hz ⊢
    rw [List.mem_reverse] at hy hz
    rw [List.head?_reverse, List.head?_reverse, hTj_l]
    exact X_Tj_f y hy z hz
  have s312 : S4 G P 3 1 2 := by
    intro y hy z hz
    rw [P31] at hy ⊢; rw [P32] at hz ⊢
    rw [List.mem_reverse] at hz
    rw [List.head?_reverse, hDj_h]
    exact X_Dj_f y hy z hz
  have A4key : ∀ u v w : Fin 4, u ≠ v → u ≠ w → v < w → S4 G P u v w := by
    intro u v w
    fin_cases u <;> fin_cases v <;> fin_cases w <;> intro h1 h2 h3 <;>
      first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd h3 (by decide)
      | assumption
  have A4 : ∀ u v w, (⊤ : SimpleGraph (Fin 4)).Adj u v → (⊤ : SimpleGraph (Fin 4)).Adj u w →
      v ≠ w → S4 G P u v w := by
    intro u v w h1 h2 h3
    rw [SimpleGraph.top_adj] at h1 h2
    rcases lt_or_gt_of_ne h3 with h | h
    · exact A4key u v w h1 h2 h
    · exact S4_symm (A4key u w v h2 h1 h)
  have pki : PEq (R i).length (R k).length :=
    par_of_prism _ _ (lR i) (lR k) (SPGT.Tools.prism_parity G hG R hR i k)
  have pkj : PEq (R j).length (R k).length :=
    par_of_prism _ _ (lR j) (lR k) (SPGT.Tools.prism_parity G hG R hR j k)
  have lf : 1 ≤ f.length := List.length_pos_iff.mpr hf.1
  have pf : PEq f.length (t + s) := by
    by_cases hM : 4 ≤ Di.length + Dj.reverse.length + f.reverse.length
    · have := even3 hB iDi ((irev _).2 iDj) ((irev _).2 hf)
        (fun y hy h => dij y (mDi y hy) (mDj y (List.mem_reverse.1 h)))
        (fun y hy h => hfR i y (List.mem_reverse.1 h) (mDi y hy))
        (fun y hy h => hfR j y (List.mem_reverse.1 h) (mDj y (List.mem_reverse.1 hy)))
        (by
          intro y hy z hz
          rw [List.mem_reverse] at hz
          rw [List.head?_reverse, hDi_l, hDj_l,
            suf i j hij y (mDi y hy) z (mDj z hz) (Or.inl (naDi y hy))]
          exact eqs _ _ _ _)
        (by
          intro y hy z hz
          rw [List.mem_reverse] at hy hz
          rw [List.getLast?_reverse, List.head?_reverse, hDj_h]
          exact X_Dj_f y hy z hz)
        (by
          intro y hy z hz
          rw [List.mem_reverse] at hz
          rw [List.getLast?_reverse, hDi_h]
          exact X_Di_f y hy z hz)
        hM
      simp only [List.length_reverse, lDi, lDj] at this
      exact pf_b _ _ _ _ _ _ pki pkj ht hs this
    · have hN : 4 ≤ Ti.length + f.length + Tj.reverse.length := by
        simp only [List.length_reverse, lDi, lDj, lTi, lTj] at hM ⊢
        exact hN_arith _ _ _ _ _ hnb ht hs hM lf
      have := even3 hB iTi hf ((irev _).2 iTj)
        (fun y hy h => hfR i y h (mTi y hy))
        (fun y hy h => dij y (mTi y hy) (mTj y (List.mem_reverse.1 h)))
        (fun y hy h => hfR j y hy (mTj y (List.mem_reverse.1 h)))
        (by
          intro y hy z hz
          rw [hTi_l]
          exact X_Ti_f y hy z hz)
        (by
          intro y hy z hz
          rw [List.mem_reverse] at hz
          rw [List.head?_reverse, hTj_l, G.adj_comm, X_Tj_f z hz y hy, and_comm])
        (by
          intro y hy z hz
          rw [List.mem_reverse] at hz
          rw [List.getLast?_reverse, hTi_h, hTj_h,
            pre i j hij y (mTi y hy) z (mTj z hz) (Or.inl (nbTi y hy))]
          exact eqs _ _ _ _)
        hN
      simp only [List.length_reverse, lTi, lTj] at this
      exact pf_a _ _ _ this
  let colN : Fin 4 → ℕ := colM (R k).length t s
  have hlenP : ∀ u v, u ≠ v →
      (P u v).length = LM (R k).length (R i).length (R j).length f.length t s u v := by
    intro u v h
    subst eP
    fin_cases u <;> fin_cases v <;> simp [LM, lTi, lDi, lTj, lDj] at h ⊢
  have hcol : ∀ u v, u ≠ v → (colN u + colN v) % 2 = (P u v).length % 2 := by
    intro u v h
    rw [hlenP u v h]
    exact col_arith _ _ _ _ _ _ pki pkj pf ht hs u v h
  have A5 : ∃ col : Fin 4 → ZMod 2, ∀ u v, (⊤ : SimpleGraph (Fin 4)).Adj u v →
      col u + col v = ((P u v).length : ZMod 2) := by
    refine ⟨fun u => (colN u : ZMod 2), fun u v h => ?_⟩
    rw [← Nat.cast_add]
    exact zm _ _ (hcol u v ((SimpleGraph.top_adj u v).1 h))
  have hApp : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P := ⟨A1, A2, A3, A4, A5⟩
  have hnd : ¬ IsDegenerateApp (⊤ : SimpleGraph (Fin 4)) P := by
    rintro (⟨-, a', b', c', d', e1, e2, e3, e4, e5, e6, l1, l2, l3, l4⟩ | ⟨hK, -⟩)
    · refine cyc_aux (fun u v => (P u v).length = 1) ?_ ?_ ?_ a' b' c' d' e1 e2 e3 e4 e5 e6
        l1 l2 l3 l4
      · intro u v h
        by_cases huv : u = v
        · subst huv; exact h
        · rw [(A1 u v ((SimpleGraph.top_adj u v).2 huv)).2, List.length_reverse]; exact h
      · show ¬ (P 0 1).length = 1
        rw [P01]; have := lR k; omega
      · show ¬ ((P 0 2).length = 1 ∧ (P 1 2).length = 1 ∧ (P 0 3).length = 1 ∧ (P 1 3).length = 1)
        rw [P02, P12, P03, P13, List.length_reverse, List.length_reverse, lTi, lDi, lTj, lDj]
        exact deg_arith _ _ _ _ hnb ht hs
    · exact hK ⟨SimpleGraph.Iso.refl⟩
  exact (SPGT.S10.appears_of_appearance G P hApp).2 hnd
end SPGT.S10B2
open SPGT StrongPerfectGraph.Main
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (f : List V) (hf : IsInducedPath G f) (hfK : ∀ v ∈ f, v ∉ SPGT.S10.pverts R)
    (hmaj : ∀ v ∈ f, ¬ SPGT.S10.IsMajor G a b v) (i j : Fin 3) (t s : ℕ)
    (h1 : SPGT.S10.Out1At G R i j t s f) :
    ((R i).length = 2 ∧ (R j).length = 2) ∨ AppearsK4Nondegenerate G :=
  SPGT.S10B2.main102 G hG R a b hR ha hb f hf hfK i j t s h1
