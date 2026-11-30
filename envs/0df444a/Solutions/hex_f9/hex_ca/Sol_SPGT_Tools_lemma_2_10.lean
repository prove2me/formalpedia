-- Prove2me | solution 1 for SPGT.Tools.lemma_2_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:28:29.842929+00:00
-- url     : https://prove2.me/submissions/81a0b421-c0e8-4e57-ab4f-301e4f64eea7

import Mathlib
import Definitions.hex_93.hex_0e.Def_SPGT_ToolsDefs
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
open StrongPerfectGraph.Main SPGT SPGT.RR
namespace TOOLSAux
section L
variable {V : Type*}
structure RimHole (G : SimpleGraph V) (c : ℕ → V) (n : ℕ) : Prop where
  four : 4 ≤ n
  per : ∀ t, c (t + n) = c t
  inj : ∀ a b, c a = c b → a % n = b % n
  adj : ∀ a b, G.Adj (c a) (c b) ↔ ((a + 1) % n = b % n ∨ (b + 1) % n = a % n)
theorem RimHole.mod {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) (t : ℕ) :
    c (t % n) = c t := by
  conv_rhs => rw [← Nat.mod_add_div t n]
  induction t / n with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, h.per, ih]
theorem RimHole.shift {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) (s : ℕ) :
    RimHole G (fun t => c (s + t)) n := by
  refine ⟨h.four, fun t => by simp only [← Nat.add_assoc, h.per], fun a b hab => ?_, fun a b => ?_⟩
  · have := h.inj _ _ hab
    exact Nat.ModEq.add_left_cancel' s this
  · rw [h.adj]
    have e1 : ((s + a + 1) % n = (s + b) % n) ↔ ((a + 1) % n = b % n) := by
      rw [Nat.add_assoc]
      exact ⟨fun h => Nat.ModEq.add_left_cancel' s h, fun h => Nat.ModEq.add_left s h⟩
    have e2 : ((s + b + 1) % n = (s + a) % n) ↔ ((b + 1) % n = a % n) := by
      rw [Nat.add_assoc]
      exact ⟨fun h => Nat.ModEq.add_left_cancel' s h, fun h => Nat.ModEq.add_left s h⟩
    rw [e1, e2]
theorem mod_succ_eq_iff {n x y : ℕ} (hx : x < n) (hy : y < n) :
    (x + 1) % n = y % n ↔ (x + 1 = y ∨ (x + 1 = n ∧ y = 0)) := by
  rw [Nat.mod_eq_of_lt hy]
  by_cases h : x + 1 = n
  · rw [h, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
theorem RimHole.adj_lt {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) {x y : ℕ}
    (hx : x < n) (hy : y < n) :
    G.Adj (c x) (c y) ↔ (x + 1 = y ∨ y + 1 = x ∨ (x + 1 = n ∧ y = 0) ∨ (y + 1 = n ∧ x = 0)) := by
  rw [h.adj, mod_succ_eq_iff hx hy, mod_succ_eq_iff hy hx]; omega
theorem RimHole.inj_lt {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) {x y : ℕ}
    (hx : x < n) (hy : y < n) (he : c x = c y) : x = y := by
  have := h.inj _ _ he
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
theorem RimHole.ihole {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) :
    IHole G c n := by
  refine ⟨h.four, fun i j hi hj he => h.inj_lt hi hj he, fun i j hi hj => ?_⟩
  rw [h.adj_lt hi hj]; omega
theorem RimHole.ip {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) {k : ℕ}
    (hk : k + 2 ≤ n) : IP G c k := by
  refine ⟨fun i j hi hj he => h.inj_lt (by omega) (by omega) he, fun i j hi hj => ?_⟩
  rw [h.adj_lt (by omega) (by omega)]; omega
theorem RimHole.adj_win {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) (s : ℕ)
    {x y : ℕ} (hx : x < n) (hy : y < n) :
    G.Adj (c (s + x)) (c (s + y)) ↔
      (x + 1 = y ∨ y + 1 = x ∨ (x + 1 = n ∧ y = 0) ∨ (y + 1 = n ∧ x = 0)) :=
  (h.shift s).adj_lt hx hy
theorem RimHole.inj_win {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) (s : ℕ)
    {x y : ℕ} (hx : x < n) (hy : y < n) (he : c (s + x) = c (s + y)) : x = y :=
  (h.shift s).inj_lt hx hy he
theorem modeq_iff_zmod {n a b : ℕ} : a % n = b % n ↔ ((a : ZMod n) = (b : ZMod n)) :=
  (ZMod.natCast_eq_natCast_iff' a b n).symm
theorem refl_cast {n : ℕ} (hn : 0 < n) (s a : ℕ) :
    (((s + (n - a % n) : ℕ)) : ZMod n) = (s : ZMod n) - (a : ZMod n) := by
  have hle : a % n ≤ n := (Nat.mod_lt a hn).le
  push_cast [Nat.cast_add, Nat.cast_sub hle]
  rw [ZMod.natCast_self, ZMod.natCast_mod]; ring
theorem RimHole.refl {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) (s : ℕ) :
    RimHole G (fun t => c (s + (n - t % n))) n := by
  have hn : 0 < n := by have := h.four; omega
  refine ⟨h.four, fun t => by simp, fun a b hab => ?_, fun a b => ?_⟩
  · have := h.inj _ _ hab
    rw [modeq_iff_zmod, refl_cast hn, refl_cast hn] at this
    rw [modeq_iff_zmod]
    exact (sub_right_inj.mp this)
  · rw [h.adj]
    rw [modeq_iff_zmod, modeq_iff_zmod, modeq_iff_zmod, modeq_iff_zmod, Nat.cast_succ,
      Nat.cast_succ, Nat.cast_succ, Nat.cast_succ, refl_cast hn, refl_cast hn]
    constructor <;> rintro (h1 | h1)
    · right; linear_combination h1
    · left; linear_combination h1
    · right; linear_combination h1
    · left; linear_combination h1
def rim (cl : List V) (d : V) (t : ℕ) : V := cl.getD (t % cl.length) d
theorem cyc_eq_rim {cl : List V} (hne : cl ≠ []) (d : V) (i t : ℕ) :
    cyc cl i t = some (rim cl d (i + t)) := by
  have hpos : 0 < cl.length := List.length_pos_iff.mpr hne
  unfold cyc rim
  rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos), List.getElem?_eq_getElem (Nat.mod_lt _ hpos)]
theorem rim_lt {cl : List V} (d : V) {t : ℕ} (ht : t < cl.length) :
    rim cl d t = cl[t]'ht := by
  unfold rim; rw [Nat.mod_eq_of_lt ht, List.getD_eq_getElem]
theorem rimHole_of_isHole {G : SimpleGraph V} {cl : List V} (h : IsHole G cl) (d : V) :
    RimHole G (rim cl d) cl.length := by
  obtain ⟨h4, hnd, hadj⟩ := h
  have hpos : 0 < cl.length := by omega
  refine ⟨h4, fun t => by simp [rim], fun a b hab => ?_, fun a b => ?_⟩
  · unfold rim at hab
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos), List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]
      at hab
    exact (List.Nodup.getElem_inj_iff hnd).mp hab
  · have := hadj ⟨a % cl.length, Nat.mod_lt _ hpos⟩ ⟨b % cl.length, Nat.mod_lt _ hpos⟩
    simp only [List.get_eq_getElem] at this
    unfold rim
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos), List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos),
      this, Nat.mod_add_mod, Nat.mod_add_mod]
theorem mem_iff_rim {cl : List V} (d : V) {v : V} :
    v ∈ cl ↔ ∃ t, t < cl.length ∧ rim cl d t = v := by
  constructor
  · intro hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact ⟨i, hi, rim_lt d hi⟩
  · rintro ⟨t, ht, rfl⟩
    rw [rim_lt d ht]; exact List.getElem_mem ht
theorem rim_mem {cl : List V} (hne : cl ≠ []) (d : V) (t : ℕ) : rim cl d t ∈ cl := by
  have hpos : 0 < cl.length := List.length_pos_iff.mpr hne
  unfold rim; rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]; exact List.getElem_mem _
theorem idxOf_rim [DecidableEq V] {cl : List V} (hnd : cl.Nodup) (d : V) {t : ℕ} (ht : t < cl.length) :
    cl.idxOf (rim cl d t) = t := by
  rw [rim_lt d ht]; exact List.Nodup.idxOf_getElem hnd t ht
theorem cyc_range_map (c : ℕ → V) (m i t : ℕ) (hm : 0 < m) :
    cyc ((List.range m).map c) i t = some (c ((i + t) % m)) := by
  unfold cyc
  simp only [List.length_map, List.length_range]
  rw [List.getElem?_map, List.getElem?_range (Nat.mod_lt _ hm)]
  rfl
theorem isHole_of_IHole {H : SimpleGraph V} {c : ℕ → V} {m : ℕ} (h : IHole H c m) :
    IsHole H ((List.range m).map c) := by
  unfold StrongPerfectGraph.Main.IsHole
  refine ⟨by simpa using h.four, ?_, ?_⟩
  · refine List.Nodup.map_on ?_ (List.nodup_range)
    intro x hx y hy hxy
    exact h.inj x y (List.mem_range.mp hx) (List.mem_range.mp hy) hxy
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range]
    rw [h.adj i j hi hj, succ_mod_eq' hi, succ_mod_eq' hj]
    split_ifs <;> omega
noncomputable def yf [Fintype V] (Y : Set V) : Finset V := by classical exact Y.toFinset
@[simp] theorem mem_yf [Fintype V] {Y : Set V} {v : V} : v ∈ yf Y ↔ v ∈ Y := by
  classical
  unfold yf; simp
theorem ac_of_conn {G : SimpleGraph V} [Fintype V] {Y : Set V}
    (hne : Y.Nonempty) (hY : IsConnectedSet Gᶜ Y) : AC G (yf Y) := by
  refine ⟨by obtain ⟨y, hy⟩ := hne; exact ⟨y, by simpa using hy⟩, fun a ha b hb => ?_⟩
  rw [mem_yf] at ha hb
  have hr := hY a ha b hb
  let f : Gᶜ.induce Y →g Hgraph Gᶜ (yf Y) :=
    { toFun := fun x => x.1
      map_rel' := by
        intro x y hxy
        exact ⟨hxy, by simpa using x.2, by simpa using y.2⟩ }
  exact hr.map f
theorem xc_iff {G : SimpleGraph V} [Fintype V] {Y : Set V} {v : V} :
    XC G (yf Y) v ↔ v ∉ Y ∧ IsCompleteTo G v Y := by
  unfold XC IsCompleteTo; simp
theorem xc_of {G : SimpleGraph V} [Fintype V] {Y : Set V} {v : V}
    (h1 : v ∉ Y) (h2 : IsCompleteTo G v Y) : XC G (yf Y) v := xc_iff.mpr ⟨h1, h2⟩
theorem ecnt_shift (G : SimpleGraph V) (X : Finset V) (c : ℕ → V) (s a b : ℕ) :
    ecnt G X (fun t => c (s + t)) a b = ecnt G X c (s + a) (s + b) := by
  unfold ecnt
  rw [show s + a = a + s by ring, show s + b = b + s by ring, ← Finset.sum_Ico_add']
  apply Finset.sum_congr rfl
  intro t _
  rw [Nat.add_comm t s, Nat.add_assoc]
theorem ecnt_per {G : SimpleGraph V} {X : Finset V} {c : ℕ → V} {n : ℕ}
    (hper : ∀ t, c (t + n) = c t) (a b : ℕ) : ecnt G X c (a + n) (b + n) = ecnt G X c a b := by
  unfold ecnt
  rw [← Finset.sum_Ico_add']
  apply Finset.sum_congr rfl
  intro t _
  rw [Nat.add_right_comm, hper, hper]
theorem ecnt_full {G : SimpleGraph V} {X : Finset V} {c : ℕ → V} {n : ℕ}
    (hper : ∀ t, c (t + n) = c t) (s : ℕ) : ecnt G X c s (s + n) = ecnt G X c 0 n := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : ecnt G X c s (s + n + 1) = ecnt G X c s (s + 1) + ecnt G X c (s + 1) (s + n + 1) :=
      ecnt_split G X c (by omega) (by omega)
    have h2 : ecnt G X c s (s + n + 1) = ecnt G X c s (s + n) + ecnt G X c (s + n) (s + n + 1) :=
      ecnt_split G X c (by omega) (by omega)
    have h3 : ecnt G X c (s + n) (s + n + 1) = ecnt G X c s (s + 1) := by
      have := ecnt_per (G := G) (X := X) hper s (s + 1)
      rw [show s + 1 + n = s + n + 1 by omega] at this; exact this
    rw [show s + 1 + n = s + n + 1 by omega]
    omega
theorem ecnt_le_len (G : SimpleGraph V) (X : Finset V) (c : ℕ → V) (a b : ℕ) :
    ecnt G X c a b ≤ b - a := by
  unfold ecnt
  calc _ ≤ ∑ t ∈ Finset.Ico a b, 1 := Finset.sum_le_sum (fun t _ => by split_ifs <;> omega)
    _ = b - a := by simp
section parity
variable {G : SimpleGraph V} {X : Finset V} {c : ℕ → V} {n : ℕ}
theorem h23 (hG : IsBerge G) (hX : AC G X) (hc : RimHole G c n) (hcX : ∀ t, c t ∉ X) :
    ∀ d a, d + 2 ≤ n → XC G X (c a) → XC G X (c (a + d)) →
      (∃ e, d < e ∧ e < n ∧ XC G X (c (a + e))) → ecnt G X c a (a + d) % 2 = d % 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a hd ha hb ⟨e, he1, he2, he3⟩
    by_cases hm : ∃ m, 0 < m ∧ m < d ∧ XC G X (c (a + m))
    · obtain ⟨m, hm0, hmd, hmX⟩ := hm
      have e1 := ih m hmd a (by omega) ha hmX ⟨e, by omega, he2, he3⟩
      have e2 := ih (d - m) (by omega) (a + m) (by omega) hmX
        (by rw [show a + m + (d - m) = a + d by omega]; exact hb)
        ⟨e - m, by omega, by omega, by rw [show a + m + (e - m) = a + e by omega]; exact he3⟩
      rw [ecnt_split G X c (show a ≤ a + m by omega) (show a + m ≤ a + d by omega)]
      rw [show a + m + (d - m) = a + d by omega] at e2
      omega
    · push Not at hm
      rcases Nat.lt_or_ge d 2 with hd2 | hd2
      · interval_cases d
        · simp [ecnt]
        · rw [ecnt_one G X c ⟨ha, hb⟩]
      · have hz : ecnt G X c a (a + d) = 0 := by
          apply ecnt_zero
          intro t ht1 ht2 hh
          by_cases hta : t = a
          · subst hta; exact hm 1 (by omega) (by omega) hh.2
          · exact hm (t - a) (by omega) (by omega) (by rw [show a + (t - a) = t by omega]; exact hh.1)
        rw [hz]
        by_contra hodd
        have hodd' : Odd d := by rw [Nat.odd_iff]; omega
        have hp : IP G (fun t => c (a + t)) d := (hc.shift a).ip hd
        have hout := wonderful hG hX d (fun t => c (a + t)) hp hodd' (fun t _ => hcX _) ha hb
        have hno : ¬ ∃ i, i < d ∧ XC G X (c (a + i)) ∧ XC G X (c (a + (i + 1))) := by
          rintro ⟨i, hi, h1, h2⟩
          by_cases hi0 : i = 0
          · subst hi0; exact hm 1 (by omega) (by omega) h2
          · exact hm i (by omega) hi h1
        obtain ⟨u, hu1, hu2, hu3⟩ := cor21 hG hp hodd' (fun t _ => hcX _) hno hout he3
        rw [hc.adj_win a he2 (by omega)] at hu3
        omega
theorem total_even (hG : IsBerge G) (hX : AC G X) (hc : RimHole G c n) (hcX : ∀ t, c t ∉ X)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) (hij1 : (i + 1) % n ≠ j)
    (hji1 : i ≠ (j + 1) % n) (hci : XC G X (c i)) (hci1 : XC G X (c (i + 1)))
    (hcj : XC G X (c j)) (hcj1 : XC G X (c (j + 1))) (s : ℕ) :
    ecnt G X c s (s + n) % 2 = 0 := by
  rw [ecnt_full hc.per s, ← ecnt_full (X := X) (G := G) hc.per i]
  have hn4 := hc.four
  set j' := (j + n - i) % n with hj'
  have hj'n : j' < n := Nat.mod_lt _ (by omega)
  have hmod : (i + j') % n = j % n := by
    rw [hj', Nat.add_mod_mod, show i + (j + n - i) = j + n by omega, Nat.add_mod_right]
  have hcj' : c (i + j') = c j := by rw [← hc.mod (i + j'), hmod, hc.mod]
  have hcj1' : c (i + (j' + 1)) = c (j + 1) := by
    rw [← hc.mod (i + (j' + 1)), ← Nat.add_assoc, Nat.add_mod, hmod, ← Nat.add_mod, hc.mod]
  have h2 : 2 ≤ j' := by
    by_contra hlt
    interval_cases j'
    · apply hij
      have := hmod
      rw [Nat.add_zero, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this; exact this
    · apply hij1
      have := hmod
      rw [Nat.mod_eq_of_lt hj] at this; exact this
  have h3 : j' + 2 ≤ n := by
    by_contra hlt
    have hj'e : j' = n - 1 := by omega
    apply hji1
    have := hc.inj _ _ hcj1'
    rw [hj'e, show i + (n - 1 + 1) = i + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi] at this
    exact this
  have hXj : XC G X (c (i + j')) := hcj' ▸ hcj
  have hXj1 : XC G X (c (i + (j' + 1))) := hcj1' ▸ hcj1
  have e1 := h23 hG hX hc hcX j' i h3 hci hXj ⟨j' + 1, by omega, by omega, hXj1⟩
  have e2 := h23 hG hX hc hcX (n - j') (i + j') (by omega) hXj
    (by rw [show i + j' + (n - j') = i + n by omega, hc.per]; exact hci)
    ⟨n - j' + 1, by omega, by omega,
      by rw [show i + j' + (n - j' + 1) = (i + 1) + n by omega, hc.per]; exact hci1⟩
  rw [ecnt_split G X c (show i ≤ i + j' by omega) (show i + j' ≤ i + n by omega)]
  rw [show i + j' + (n - j') = i + n by omega] at e2
  have hev : Even n := hc.ihole.even hG.1
  rw [Nat.even_iff] at hev
  omega
end parity
theorem link_triangle {G : SimpleGraph V} (hB : IsBerge G) (v : V) (p : Fin 3 → ℕ → V)
    (k : Fin 3 → ℕ) (hp : ∀ i, IP G (p i) (k i)) (hv : ∀ i t, t ≤ k i → v ≠ p i t)
    (hdisj : ∀ i j, i ≠ j → ∀ s t, s ≤ k i → t ≤ k j → p i s ≠ p j t)
    (hedge : ∀ i j, i ≠ j → ∀ s t, s ≤ k i → t ≤ k j →
      (G.Adj (p i s) (p j t) ↔ (s = 0 ∧ t = 0)))
    (hnb : ∀ i, ∃ t, t ≤ k i ∧ G.Adj v (p i t)) :
    ∃ i j, i ≠ j ∧ G.Adj v (p i 0) ∧ G.Adj v (p j 0) := by
  classical
  have hmin : ∀ i, ∃ t, t ≤ k i ∧ G.Adj v (p i t) ∧ ∀ s, s < t → ¬ G.Adj v (p i s) := by
    intro i
    obtain ⟨w, -, hw1, hw2, hw3⟩ := exists_min (P := fun t => t ≤ k i ∧ G.Adj v (p i t))
      (i := 0) (j := k i) (by obtain ⟨t, ht, ha⟩ := hnb i; exact ⟨t, by omega, ht, ⟨ht, ha⟩⟩)
    exact ⟨w, hw2.1, hw2.2, fun s hs ha => hw3 s (by omega) hs ⟨by omega, ha⟩⟩
  choose t ht hta htm using hmin
  have key : ∀ i j, i ≠ j → t i % 2 = t j % 2 → G.Adj v (p i 0) ∧ G.Adj v (p j 0) := by
    intro i j hij hpar
    by_cases h00 : t i = 0 ∧ t j = 0
    · exact ⟨by simpa [h00.1] using hta i, by simpa [h00.2] using hta j⟩
    exfalso
    have hti := ht i
    have htj := ht j
    have hrev := (hp i).sub 0 (t i) (Nat.zero_le _) (ht i) |>.rev
    have hpj := (hp j).sub 0 (t j) (Nat.zero_le _) (ht j)
    simp only [Nat.zero_add, Nat.sub_zero] at hrev hpj
    have happ := IP.append hrev hpj
      (fun s u hs hu => hdisj i j hij _ _ (by omega) (by omega))
      (fun s u hs hu => by
        rw [hedge i j hij _ _ (by omega) (by omega)]
        omega)
    have := apex_even hB.1 happ (by omega) v
      (fun s hs => by
        by_cases h1 : s ≤ t i
        · rw [app_le h1]; exact hv i _ (by omega)
        · rw [app_gt (by omega)]; exact hv j _ (by omega))
      (by rw [app_le (Nat.zero_le _)]; simpa using hta i)
      (by
        rw [app_gt (by omega)]
        have : t i + t j + 1 - t i - 1 = t j := by omega
        rw [this]; exact hta j)
      (fun s h1 h2 => by
        by_cases h3 : s ≤ t i
        · rw [app_le h3]; exact htm i _ (by omega)
        · rw [app_gt (by omega)]; exact htm j _ (by omega))
    rw [Nat.even_iff] at this
    omega
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  by_cases e1 : t 0 % 2 = t 1 % 2
  · exact ⟨0, 1, h01, key 0 1 h01 e1⟩
  by_cases e2 : t 0 % 2 = t 2 % 2
  · exact ⟨0, 2, h02, key 0 2 h02 e2⟩
  exact ⟨1, 2, h12, key 1 2 h12 (by omega)⟩
end L
section G2
variable {V : Type*}
theorem getD_head {P : List V} {u d : V} (h : P.head? = some u) : P.getD 0 d = u := by
  rw [List.head?_eq_getElem?] at h; exact getD_of_getElem? h
theorem getD_last {P : List V} {w d : V} (h : P.getLast? = some w) :
    P.getD (P.length - 1) d = w := by
  rw [List.getLast?_eq_getElem?] at h; exact getD_of_getElem? h
theorem getD_mem {P : List V} {s : ℕ} (d : V) (hs : s < P.length) : P.getD s d ∈ P := by
  rw [getD_eq_getElem' d hs]; exact List.getElem_mem hs
theorem head_iff {P : List V} (hnd : P.Nodup) {s : ℕ} (d : V) (hs : s < P.length) :
    P.head? = some (P.getD s d) ↔ s = 0 := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), getD_eq_getElem' d hs,
    Option.some_inj, hnd.getElem_inj_iff]; omega
theorem last_iff {P : List V} (hnd : P.Nodup) {s : ℕ} (d : V) (hs : s < P.length) :
    P.getLast? = some (P.getD s d) ↔ s + 1 = P.length := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), getD_eq_getElem' d hs,
    Option.some_inj, hnd.getElem_inj_iff]; omega
theorem prism_parity {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (P : Fin 3 → List V) (hP : IsPrism G P) (i j : Fin 3) :
    Even ((P i).length - 1) ↔ Even ((P j).length - 1) := by
  by_cases hij : i = j
  · subst hij; rfl
  obtain ⟨hpath, hdisj, hadj⟩ := hP
  obtain ⟨hPi, hli⟩ := hpath i
  obtain ⟨hPj, hlj⟩ := hpath j
  have d : V := (P i).head hPi.1
  have h1 := IP_of_isInducedPath hPi d
  have h2 := (IP_of_isInducedPath hPj d).rev
  have hd : ∀ s t, s ≤ (P i).length - 1 → t ≤ (P j).length - 1 →
      (P i).getD s d ≠ (P j).getD ((P j).length - 1 - t) d := by
    intro s t hs ht he
    exact hdisj i j hij _ (getD_mem (s := s) d (by omega))
      (he ▸ getD_mem (s := (P j).length - 1 - t) d (by omega))
  have hc : ∀ s t, s ≤ (P i).length - 1 → t ≤ (P j).length - 1 →
      (G.Adj ((P i).getD s d) ((P j).getD ((P j).length - 1 - t) d) ↔
        ((s = (P i).length - 1 ∧ t = 0) ∨ (s = 0 ∧ t = (P j).length - 1))) := by
    intro s t hs ht
    rw [hadj i j hij _ (getD_mem (s := s) d (by omega)) _
      (getD_mem (s := (P j).length - 1 - t) d (by omega)),
      head_iff hPi.2.1 d (by omega), head_iff hPj.2.1 d (by omega),
      last_iff hPi.2.1 d (by omega), last_iff hPj.2.1 d (by omega)]
    omega
  have hh := hole_of_append h1 h2 hd hc (by omega)
  have := hh.even hG.1
  rw [Nat.even_iff] at this
  rw [Nat.even_iff, Nat.even_iff]
  omega
theorem apex_path {V : Type*} {H : SimpleGraph V} (hB : NoOdd H) (p : List V) (u w z : V)
    (hp : IsInducedPath H p) (hodd : Odd (p.length - 1)) (hu : p.head? = some u)
    (hw : p.getLast? = some w) (hnuw : ¬ H.Adj u w) (hzu : H.Adj z u) (hzw : H.Adj z w)
    (hzp : z ∉ p) (hint : ∀ x ∈ p, x ≠ u → x ≠ w → ¬ H.Adj z x) : False := by
  have hne := hp.1
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  have d := u
  have hq := IP_of_isInducedPath hp d
  have e0 := getD_head (d := d) hu
  have el := getD_last (d := d) hw
  have hℓ : 2 ≤ p.length - 1 := by
    obtain ⟨r, hr⟩ := hodd
    by_contra hlt
    have : p.length - 1 = 1 := by omega
    apply hnuw
    rw [← e0, ← el, hq.adj 0 _ (by omega) (by omega)]; omega
  have := apex_even hB hq hℓ z (fun t ht he => hzp (he ▸ getD_mem d (by omega)))
    (by rw [e0]; exact hzu) (by rw [el]; exact hzw) (fun t h1 h2 => by
      apply hint _ (getD_mem d (by omega))
      · rw [← e0]; intro he; have := hq.inj _ _ (by omega) (by omega) he; omega
      · rw [← el]; intro he; have := hq.inj _ _ (by omega) (by omega) he; omega)
  rw [Nat.even_iff] at this; rw [Nat.odd_iff] at hodd; omega
theorem lemma_2_6 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (A B : Set V) (hAB : Disjoint A B) (v : V)
    (hvA : v ∉ A) (hvB : v ∉ B) (hcB : IsCompleteTo G v B) (haA : IsAnticompleteTo G v A) :
    IsBalanced G A B := by
  refine ⟨fun p a b hp hodd ha hb haB hbB hab hint => ?_,
    fun p a b hp hodd ha hb haA' hbA hab hint => ?_⟩
  · refine apex_path hG.1 p a b v hp hodd ha hb hab (hcB a haB) (hcB b hbB) ?_ ?_
    · intro hv
      by_cases h1 : v = a
      · exact hvB (h1 ▸ haB)
      by_cases h2 : v = b
      · exact hvB (h2 ▸ hbB)
      exact hvA (hint v hv h1 h2)
    · intro x hx h1 h2; exact haA x (hint x hx h1 h2)
  · have hBc : NoOdd Gᶜ := hG.2
    refine apex_path hBc p a b v hp hodd ha hb ?_ ?_ ?_ ?_ ?_
    · rw [SimpleGraph.compl_adj]; tauto
    · rw [SimpleGraph.compl_adj]; exact ⟨fun e => hvA (e ▸ haA'), haA a haA'⟩
    · rw [SimpleGraph.compl_adj]; exact ⟨fun e => hvA (e ▸ hbA), haA b hbA⟩
    · intro hv
      by_cases h1 : v = a
      · exact hvA (h1 ▸ haA')
      by_cases h2 : v = b
      · exact hvA (h2 ▸ hbA)
      exact hvB (hint v hv h1 h2)
    · intro x hx h1 h2 hh
      rw [SimpleGraph.compl_adj] at hh; exact hh.2 (hcB x (hint x hx h1 h2))
end G2
section G3
variable {V : Type*}
theorem conn_yf [Fintype V] {G : SimpleGraph V} {X : Set V} (hX : IsConnectedSet Gᶜ X)
    (hne : X.Nonempty) : (Gᶜ.induce ((yf X : Finset V) : Set V)).Connected := by
  have e : ((yf X : Finset V) : Set V) = X := by ext; simp
  rw [e]
  haveI : Nonempty X := hne.to_subtype
  exact ⟨fun a b => hX a.1 a.2 b.1 b.2⟩
theorem lemma_2_1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (X : Set V) (hX : IsConnectedSet Gᶜ X) (P : List V) (hP : IsInducedPath G P)
    (hPX : ∀ v ∈ P, v ∉ X) (hodd : Odd (P.length - 1)) (u w : V) (hu : P.head? = some u)
    (hw : P.getLast? = some w) (huX : IsCompleteTo G u X) (hwX : IsCompleteTo G w X) :
    HasCompleteEdge G X P ∨
      (6 ≤ P.length ∧ ∃ a ∈ X, ∃ b ∈ X, IsLeap G P a b) ∨
      (P.length = 4 ∧ ∃ Q x y, P[1]? = some x ∧ P[2]? = some y ∧ IsPathVia Gᶜ Q x y X ∧
        Odd (Q.length - 1)) := by
  have hne := hP.1
  have hpos : 0 < P.length := List.length_pos_iff.mpr hne
  have hlen2 : 2 ≤ P.length := by obtain ⟨r, hr⟩ := hodd; omega
  rcases X.eq_empty_or_nonempty with hXe | hXne
  · left
    refine ⟨0, P[0], P[1], List.getElem?_eq_getElem _, List.getElem?_eq_getElem _, ?_, ?_⟩ <;>
      intro x hx <;> simp [hXe] at hx
  have hev : Even P.length := by
    rw [Nat.even_iff]; rw [Nat.odd_iff] at hodd; omega
  rcases wonderful_lists hG (conn_yf hX hXne) hP hev (fun v hv => by rw [mem_yf]; exact hPX v hv)
      hu hw (fun x hx => huX x (by simpa using hx)) (fun x hx => hwX x (by simpa using hx)) with
    ⟨i, a, b, h1, h2, h3, h4⟩ | ⟨h6, a, ha, b, hb, hab, hnab, ha', hb'⟩ |
      ⟨hl4, Q, hQ, hQe, ⟨v1, v2, h1, h2, h3, h4⟩, hQX⟩
  · exact Or.inl ⟨i, a, b, h1, h2, fun x hx => h3 x (by simpa using hx),
      fun x hx => h4 x (by simpa using hx)⟩
  · exact Or.inr (Or.inl ⟨h6, a, by simpa using ha, b, by simpa using hb, hnab, ha', hb'⟩)
  · refine Or.inr (Or.inr ⟨hl4, Q, v1, v2, h1, h2, ⟨hQ, h3, h4, ?_⟩, ?_⟩)
    · rintro y ⟨i, hi0, hi1, hy⟩
      exact mem_yf.mp (hQX i y hy hi0 hi1)
    · have := List.length_pos_iff.mpr hQ.1
      rw [Nat.odd_iff]; rw [Nat.even_iff] at hQe; omega
theorem lemma_2_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (X : Set V) (hX : IsConnectedSet Gᶜ X) (P : List V) (hP : IsInducedPath G P)
    (hPX : ∀ v ∈ P, v ∉ X) (hodd : Odd (P.length - 1)) (u w : V) (hu : P.head? = some u)
    (hw : P.getLast? = some w) (huX : IsCompleteTo G u X) (hwX : IsCompleteTo G w X)
    (hno : ¬ HasCompleteEdge G X P) (v : V) (hv : IsCompleteTo G v X) :
    ∃ p ∈ Interior P, G.Adj v p := by
  have hne := hP.1
  have hpos : 0 < P.length := List.length_pos_iff.mpr hne
  have hlen2 : 2 ≤ P.length := by obtain ⟨r, hr⟩ := hodd; omega
  rcases X.eq_empty_or_nonempty with hXe | hXne
  · exfalso; apply hno
    refine ⟨0, P[0], P[1], List.getElem?_eq_getElem _, List.getElem?_eq_getElem _, ?_, ?_⟩ <;>
      intro x hx <;> simp [hXe] at hx
  have hAC := ac_of_conn hXne hX
  have hp := IP_of_isInducedPath hP u
  have hpX : ∀ i, i ≤ P.length - 1 → P.getD i u ∉ yf X := fun i hi => by
    rw [mem_yf]; exact hPX _ (getD_mem u (by omega))
  have h0 : XC G (yf X) (P.getD 0 u) := by
    rw [getD_head hu]; exact xc_of (hPX u (List.mem_of_mem_head? hu)) huX
  have hkX : XC G (yf X) (P.getD (P.length - 1) u) := by
    rw [getD_last hw]; exact xc_of (hPX w (List.mem_of_mem_getLast? hw)) hwX
  have hnoI : ¬ ∃ i, i < P.length - 1 ∧ XC G (yf X) (P.getD i u) ∧
      XC G (yf X) (P.getD (i + 1) u) := by
    rintro ⟨i, hi, h1, h2⟩
    exact hno ⟨i, _, _, getElem?_getD_of_lt u (by omega), getElem?_getD_of_lt u (by omega),
      (xc_iff.mp h1).2, (xc_iff.mp h2).2⟩
  have hvX : v ∉ X := fun h => G.irrefl (hv v h)
  obtain ⟨t, ht0, htk, hadj⟩ := corollary_2_1 hG hAC hp hodd hpX h0 hkX hnoI (xc_of hvX hv)
  exact ⟨P.getD t u, ⟨t, ht0, by omega, getElem?_getD_of_lt u (by omega)⟩, hadj⟩
theorem no_interior_complete {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : IsBerge G)
    (X : Set V) (hX : IsConnectedSet Gᶜ X) (P : List V) (hP : IsInducedPath G P)
    (hPX : ∀ v ∈ P, v ∉ X) (hodd : Odd (P.length - 1)) (u w : V) (hu : P.head? = some u)
    (hw : P.getLast? = some w) (huX : IsCompleteTo G u X) (hwX : IsCompleteTo G w X)
    (hno : ¬ HasCompleteEdge G X P) (t : ℕ) (ht0 : 0 < t) (htl : t + 1 < P.length) (x : V)
    (hx : P[t]? = some x) : ¬ IsCompleteTo G x X := by
  intro hxX
  have hne := hP.1
  have hpos : 0 < P.length := List.length_pos_iff.mpr hne
  rcases X.eq_empty_or_nonempty with hXe | hXne
  · apply hno
    refine ⟨0, P[0], P[1], List.getElem?_eq_getElem _, List.getElem?_eq_getElem _, ?_, ?_⟩ <;>
      intro x hx <;> simp [hXe] at hx
  have hAC := ac_of_conn hXne hX
  have hp := IP_of_isInducedPath hP u
  have hpX : ∀ i, i ≤ P.length - 1 → P.getD i u ∉ yf X := fun i hi => by
    rw [mem_yf]; exact hPX _ (getD_mem u (by omega))
  have h0 : XC G (yf X) (P.getD 0 u) := by
    rw [getD_head hu]; exact xc_of (hPX u (List.mem_of_mem_head? hu)) huX
  have hkX : XC G (yf X) (P.getD (P.length - 1) u) := by
    rw [getD_last hw]; exact xc_of (hPX w (List.mem_of_mem_getLast? hw)) hwX
  have hm : XC G (yf X) (P.getD t u) := by
    rw [getD_of_getElem? hx]; exact xc_of (hPX x (List.mem_of_getElem? hx)) hxX
  have := corollary_2_3 hG hAC hp hodd hpX h0 hkX t ht0 (by omega) hm
  obtain ⟨s, -, hs, h1, h2⟩ := ecnt_pos G _ _ (by rw [this])
  exact hno ⟨s, _, _, getElem?_getD_of_lt u (by omega), getElem?_getD_of_lt u (by omega),
    (xc_iff.mp h1).2, (xc_iff.mp h2).2⟩
end G3
section G8
variable {V : Type*}
def cutG (G : SimpleGraph V) (S : Set V) (u v : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ S ∧ y ∈ S ∧ ¬ (x = u ∧ y = v) ∧ ¬ (x = v ∧ y = u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, fun h' => h.2.2.2.2 ⟨h'.2, h'.1⟩,
    fun h' => h.2.2.2.1 ⟨h'.2, h'.1⟩⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩
theorem hole_transfer {H H' : SimpleGraph V} {D : List V} (h : IsHole H D)
    (hadj : ∀ a ∈ D, ∀ b ∈ D, (H'.Adj a b ↔ H.Adj a b)) : IsHole H' D := by
  refine ⟨h.1, h.2.1, fun i j => ?_⟩
  rw [hadj _ (List.get_mem D i) _ (List.get_mem D j)]
  exact h.2.2 i j
theorem rim_three {H : SimpleGraph V} {d : ℕ → V} {L : ℕ} (hd : RimHole H d L) {a b c e : ℕ}
    (ha : a < L) (hb : b < L) (hc : c < L) (he : e < L) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : H.Adj (d e) (d a)) (h2 : H.Adj (d e) (d b)) (h3 : H.Adj (d e) (d c)) : False := by
  rw [hd.adj_lt he ha] at h1
  rw [hd.adj_lt he hb] at h2
  rw [hd.adj_lt he hc] at h3
  have := hd.four
  omega
theorem rim_no_c4 {H : SimpleGraph V} {d : ℕ → V} {L : ℕ} (hd : RimHole H d L) (h5 : 5 ≤ L)
    {p q x y : ℕ} (hp : p < L) (hq : q < L) (hx : x < L) (hy : y < L) (hpq : p ≠ q) (hxy : x ≠ y)
    (h1 : H.Adj (d p) (d x)) (h2 : H.Adj (d p) (d y)) (h3 : H.Adj (d q) (d x))
    (h4 : H.Adj (d q) (d y)) : False := by
  rw [hd.adj_lt hp hx] at h1
  rw [hd.adj_lt hp hy] at h2
  rw [hd.adj_lt hq hx] at h3
  rw [hd.adj_lt hq hy] at h4
  omega
theorem divt (f : ℕ → ℕ) (a : ℕ) :
    ∀ m, (∀ j, a ≤ j → j < a + m → (f (j + 1) + 1 = f j ∨ f j + 1 = f (j + 1))) →
      ∀ i, (f a ≤ i ∧ i ≤ f (a + m)) ∨ (f (a + m) ≤ i ∧ i ≤ f a) →
      ∃ j, a ≤ j ∧ j ≤ a + m ∧ f j = i := by
  intro m
  induction m with
  | zero => intro _ i hi; simp only [Nat.add_zero] at hi; exact ⟨a, le_rfl, by omega, by omega⟩
  | succ m ih =>
    intro hs i hi
    have hs' : ∀ j, a ≤ j → j < a + m → (f (j + 1) + 1 = f j ∨ f j + 1 = f (j + 1)) :=
      fun j h1 h2 => hs j h1 (by omega)
    have hlast := hs (a + m) (by omega) (by omega)
    by_cases hfi : f (a + (m + 1)) = i
    · exact ⟨a + (m + 1), by omega, le_rfl, hfi⟩
    · obtain ⟨j, h1, h2, h3⟩ := ih hs' i (by rw [show a + (m + 1) = a + m + 1 by omega] at hi hfi; omega)
      exact ⟨j, h1, by omega, h3⟩
theorem hat_case {G2 : SimpleGraph V} {c : ℕ → V} {n : ℕ} {X : Set V} (hn6 : 6 ≤ n)
    (hcinj : ∀ i j, i < n → j < n → c i = c j → i = j)
    (hG2C : ∀ i j, i < n → j < n → (G2.Adj (c i) (c j) ↔ (i + 1 = j ∨ j + 1 = i)))
    (hcX : ∀ i, i < n → c i ∉ X)
    (hS : ∀ x y, G2.Adj x y → (∃ i, i < n ∧ c i = x) ∨ x ∈ X)
    (hXu : ∀ x ∈ X, G2.Adj x (c 0)) (hXv : ∀ x ∈ X, G2.Adj x (c (n - 1)))
    {d : ℕ → V} {L : ℕ} (hd : RimHole G2 d L) (hL5 : 5 ≤ L) {pu pv : ℕ} (hpu : pu < L)
    (hpv : pv < L) (hdu : d pu = c 0) (hdv : d pv = c (n - 1)) :
    ∃ x ∈ X, (∃ t, t < L ∧ d t = x) ∧ ∀ i, 0 < i → i < n - 1 → ¬ G2.Adj x (c i) := by
  classical
  have hmemS : ∀ t, (∃ i, i < n ∧ c i = d t) ∨ d t ∈ X := by
    intro t
    have : G2.Adj (d t) (d (t + 1)) := by rw [hd.adj]; left; rfl
    exact hS _ _ this
  have hex : ∃ t, t < L ∧ d t ∈ X := by
    by_contra hno
    push Not at hno
    have hC : ∀ t, ∃ i, i < n ∧ c i = d t := by
      intro t
      rcases hmemS t with h | h
      · exact h
      · exfalso; rw [← hd.mod t] at h; exact hno _ (Nat.mod_lt _ (by omega)) h
    choose pos hpos hcpos using hC
    obtain ⟨t0, ht0, hmax⟩ := Finset.exists_max_image (Finset.range L) pos ⟨0, by simp; omega⟩
    rw [Finset.mem_range] at ht0
    have hstep : ∀ s t, s < L → t < L → G2.Adj (d s) (d t) → (pos s + 1 = pos t ∨ pos t + 1 = pos s) := by
      intro s t _ _ h
      rw [← hcpos s, ← hcpos t, hG2C _ _ (hpos s) (hpos t)] at h; exact h
    set t1 := (t0 + 1) % L
    set t2 := (t0 + L - 1) % L
    have ht1 : t1 < L := Nat.mod_lt _ (by omega)
    have ht2 : t2 < L := Nat.mod_lt _ (by omega)
    have a1 : G2.Adj (d t0) (d t1) := by
      rw [hd.adj_lt ht0 ht1]; simp only [t1]
      rcases Nat.lt_or_ge (t0 + 1) L with h | h
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [show t0 + 1 = L by omega, Nat.mod_self]; omega
    have a2 : G2.Adj (d t0) (d t2) := by
      rw [hd.adj_lt ht0 ht2]; simp only [t2]
      rcases Nat.eq_zero_or_pos t0 with h | h
      · subst h; rw [show 0 + L - 1 = L - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show t0 + L - 1 = (t0 - 1) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
    have m1 := hmax t1 (Finset.mem_range.mpr ht1)
    have m2 := hmax t2 (Finset.mem_range.mpr ht2)
    have s1 := hstep _ _ ht0 ht1 a1
    have s2 := hstep _ _ ht0 ht2 a2
    have heq : pos t1 = pos t2 := by omega
    have hdd : d t1 = d t2 := by rw [← hcpos t1, ← hcpos t2, heq]
    have := hd.inj_lt ht1 ht2 hdd
    have e1 : t1 = (if t0 + 1 = L then 0 else t0 + 1) := by
      simp only [t1]; split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have e2 : t2 = (if t0 = 0 then L - 1 else t0 - 1) := by
      simp only [t2]; split_ifs with h
      · subst h; rw [show 0 + L - 1 = L - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      · rw [show t0 + L - 1 = (t0 - 1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e1, e2] at this
    split_ifs at this <;> omega
  obtain ⟨tx, htx, hxX⟩ := hex
  refine ⟨d tx, hxX, ⟨tx, htx, rfl⟩, ?_⟩
  have hu_ne : ∀ t, t < L → d t ∈ X → t = tx := by
    intro t ht hX'
    by_contra hne
    have hpuv : pu ≠ pv := by
      intro h; rw [h, hdv] at hdu; have := hcinj _ _ (by omega) (by omega) hdu; omega
    exact rim_no_c4 hd hL5 hpu hpv ht htx hpuv hne (hdu ▸ (hXu _ hX').symm)
      (hdu ▸ (hXu _ hxX).symm) (hdv ▸ (hXv _ hX').symm) (hdv ▸ (hXv _ hxX).symm)
  have hpuv : pu ≠ pv := by
    intro h; rw [h, hdv] at hdu; have := hcinj _ _ (by omega) (by omega) hdu; omega
  have hxu : tx ≠ pu := fun h => hcX 0 (by omega) (hdu ▸ h ▸ hxX)
  have hxv : tx ≠ pv := fun h => hcX (n - 1) (by omega) (hdv ▸ h ▸ hxX)
  intro i hi0 hin hadj
  by_cases hinD : ∃ t, t < L ∧ d t = c i
  · obtain ⟨ti, hti, hdi⟩ := hinD
    have h1 : ti ≠ pu := fun h => by rw [h, hdu] at hdi; have := hcinj _ _ (by omega) (by omega) hdi; omega
    have h2 : ti ≠ pv := fun h => by rw [h, hdv] at hdi; have := hcinj _ _ (by omega) (by omega) hdi; omega
    exact rim_three hd hpu hpv hti htx hpuv (Ne.symm h1) (Ne.symm h2)
      (hdu ▸ hXu _ hxX) (hdv ▸ hXv _ hxX) (hdi ▸ hadj)
  · push Not at hinD
    have hd' := hd.shift tx
    set e : ℕ → V := fun t => d (tx + t) with hedef
    have he0 : e 0 = d tx := by simp [hedef]
    have heC : ∀ t, 0 < t → t < L → ∃ j, j < n ∧ c j = e t := by
      intro t h1 h2
      rcases hmemS (tx + t) with h | h
      · exact h
      · exfalso
        have := hu_ne ((tx + t) % L) (Nat.mod_lt _ (by omega)) (by rw [hd.mod]; exact h)
        have h3 : (tx + t) % L = tx := this
        rcases Nat.lt_or_ge (tx + t) L with h4 | h4
        · rw [Nat.mod_eq_of_lt h4] at h3; omega
        · rw [show tx + t = (tx + t - L) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at h3; omega
    have hpos_of : ∀ p, p < L → ∃ s, s < L ∧ e s = d p := by
      intro p hp
      refine ⟨(p + L - tx) % L, Nat.mod_lt _ (by omega), ?_⟩
      show d (tx + (p + L - tx) % L) = d p
      rw [← hd.mod (tx + (p + L - tx) % L), Nat.add_mod_mod, show tx + (p + L - tx) = p + L by omega,
        Nat.add_mod_right, hd.mod]
    obtain ⟨su, hsu, heu⟩ := hpos_of pu hpu
    obtain ⟨sv, hsv, hev⟩ := hpos_of pv hpv
    have hxu' : G2.Adj (e 0) (e su) := by rw [he0, heu, hdu]; exact hXu _ hxX
    have hxv' : G2.Adj (e 0) (e sv) := by rw [he0, hev, hdv]; exact hXv _ hxX
    rw [hd'.adj_lt (by omega) hsu] at hxu'
    rw [hd'.adj_lt (by omega) hsv] at hxv'
    have hsuv : su ≠ sv := by
      intro h; rw [h, hev, hdv] at heu; rw [hdu] at heu
      have := hcinj _ _ (by omega) (by omega) heu; omega
    choose! pos hpos hcpos using heC
    have hstep : ∀ t, 1 ≤ t → t < 1 + (L - 2) → (pos (t + 1) + 1 = pos t ∨ pos t + 1 = pos (t + 1)) := by
      intro t h1 h2
      have hadj' : G2.Adj (e t) (e (t + 1)) := by rw [hd'.adj_lt (by omega) (by omega)]; omega
      rw [← hcpos t (by omega) (by omega), ← hcpos (t + 1) (by omega) (by omega),
        hG2C _ _ (hpos t (by omega) (by omega)) (hpos (t + 1) (by omega) (by omega))] at hadj'
      omega
    have hp1 : pos 1 = 0 ∨ pos 1 = n - 1 := by
      have h1 := hcpos 1 (by omega) (by omega)
      rcases (show su = 1 ∨ sv = 1 by omega) with h | h
      · left; rw [show e 1 = c 0 by subst h; rw [heu, hdu]] at h1
        exact hcinj _ _ (hpos 1 (by omega) (by omega)) (by omega) h1
      · right; rw [show e 1 = c (n - 1) by subst h; rw [hev, hdv]] at h1
        exact hcinj _ _ (hpos 1 (by omega) (by omega)) (by omega) h1
    have hpL : pos (L - 1) = 0 ∨ pos (L - 1) = n - 1 := by
      have h1 := hcpos (L - 1) (by omega) (by omega)
      rcases (show su = L - 1 ∨ sv = L - 1 by omega) with h | h
      · left; rw [show e (L - 1) = c 0 by subst h; rw [heu, hdu]] at h1
        exact hcinj _ _ (hpos _ (by omega) (by omega)) (by omega) h1
      · right; rw [show e (L - 1) = c (n - 1) by subst h; rw [hev, hdv]] at h1
        exact hcinj _ _ (hpos _ (by omega) (by omega)) (by omega) h1
    have hdiff : pos 1 ≠ pos (L - 1) := by
      intro h
      have := congrArg c h
      rw [hcpos 1 (by omega) (by omega), hcpos (L - 1) (by omega) (by omega)] at this
      have := hd'.inj_lt (by omega) (by omega) this
      omega
    obtain ⟨j, hj1, hj2, hj3⟩ := divt pos 1 (L - 2) hstep i (by
      rw [show 1 + (L - 2) = L - 1 by omega]; omega)
    have := hcpos j (by omega) (by omega)
    rw [hj3] at this
    exact hinD ((tx + j) % L) (Nat.mod_lt _ (by omega)) (by rw [hd.mod]; exact this.symm)
theorem antihole_case {G2 : SimpleGraph V} {c : ℕ → V} {n : ℕ} {X : Set V} (hn6 : 6 ≤ n)
    (hcinj : ∀ i j, i < n → j < n → c i = c j → i = j)
    (hG2C : ∀ i j, i < n → j < n → (G2.Adj (c i) (c j) ↔ (i + 1 = j ∨ j + 1 = i)))
    (hS : ∀ x y, G2.Adj x y → (∃ i, i < n ∧ c i = x) ∨ x ∈ X)
    (hXu : ∀ x ∈ X, G2.Adj x (c 0)) (hXv : ∀ x ∈ X, G2.Adj x (c (n - 1)))
    {d : ℕ → V} {L : ℕ} (hd : RimHole G2ᶜ d L) (hL5 : 5 ≤ L) {pu pv : ℕ} (hpu : pu < L)
    (hpv : pv < L) (hdu : d pu = c 0) (hdv : d pv = c (n - 1)) : False := by
  have hd' := hd.shift pu
  set e : ℕ → V := fun t => d (pu + t) with hedef
  have he0 : e 0 = c 0 := by simp [hedef, hdu]
  set sv := (pv + L - pu) % L with hsvdef
  have hsv : sv < L := Nat.mod_lt _ (by omega)
  have hev : e sv = c (n - 1) := by
    show d (pu + (pv + L - pu) % L) = c (n - 1)
    rw [← hd.mod (pu + (pv + L - pu) % L), Nat.add_mod_mod, show pu + (pv + L - pu) = pv + L by omega,
      Nat.add_mod_right, hd.mod, hdv]
  have huv : G2ᶜ.Adj (e 0) (e sv) := by
    rw [he0, hev, SimpleGraph.compl_adj]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hcinj _ _ (by omega) (by omega) h; omega
    · rw [hG2C _ _ (by omega) (by omega)] at h; omega
  rw [hd'.adj_lt (by omega) hsv] at huv
  have hg : ∀ x y, x ≠ y → ¬ G2ᶜ.Adj x y → G2.Adj x y := by
    intro x y hxy h; rw [SimpleGraph.compl_adj] at h; push Not at h; exact h hxy
  obtain ⟨a, b, ha, hb, h1, h2, h3, h4, h5, n1, n2, n3⟩ : ∃ a b, a < L ∧ b < L ∧
      G2ᶜ.Adj (e 0) (e a) ∧ G2ᶜ.Adj (e sv) (e b) ∧ ¬ G2ᶜ.Adj (e 0) (e b) ∧
      ¬ G2ᶜ.Adj (e sv) (e a) ∧ ¬ G2ᶜ.Adj (e a) (e b) ∧ e 0 ≠ e b ∧ e sv ≠ e a ∧ e a ≠ e b := by
    have key : ∀ a b, a < L → b < L → a ≠ 0 → b ≠ 0 → a ≠ sv → b ≠ sv → a ≠ b →
        (0 + 1 = a ∨ a + 1 = 0 ∨ (0 + 1 = L ∧ a = 0) ∨ (a + 1 = L ∧ 0 = 0)) →
        (sv + 1 = b ∨ b + 1 = sv ∨ (sv + 1 = L ∧ b = 0) ∨ (b + 1 = L ∧ sv = 0)) →
        ¬ (0 + 1 = b ∨ b + 1 = 0 ∨ (0 + 1 = L ∧ b = 0) ∨ (b + 1 = L ∧ 0 = 0)) →
        ¬ (sv + 1 = a ∨ a + 1 = sv ∨ (sv + 1 = L ∧ a = 0) ∨ (a + 1 = L ∧ sv = 0)) →
        ¬ (a + 1 = b ∨ b + 1 = a ∨ (a + 1 = L ∧ b = 0) ∨ (b + 1 = L ∧ a = 0)) →
        ∃ a b, a < L ∧ b < L ∧
        G2ᶜ.Adj (e 0) (e a) ∧ G2ᶜ.Adj (e sv) (e b) ∧ ¬ G2ᶜ.Adj (e 0) (e b) ∧
        ¬ G2ᶜ.Adj (e sv) (e a) ∧ ¬ G2ᶜ.Adj (e a) (e b) ∧ e 0 ≠ e b ∧ e sv ≠ e a ∧ e a ≠ e b := by
      intro a b ha hb ha0 hb0 hasv hbsv hab k1 k2 k3 k4 k5
      refine ⟨a, b, ha, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hd'.adj_lt (by omega) ha]; exact k1
      · rw [hd'.adj_lt hsv hb]; exact k2
      · rw [hd'.adj_lt (by omega) hb]; exact k3
      · rw [hd'.adj_lt hsv ha]; exact k4
      · rw [hd'.adj_lt ha hb]; exact k5
      · intro h; exact hb0 (hd'.inj_lt (by omega) hb h).symm
      · intro h; exact hasv (hd'.inj_lt hsv ha h).symm
      · intro h; exact hab (hd'.inj_lt ha hb h)
    rcases (show sv = 1 ∨ sv = L - 1 by omega) with h | h
    · exact key (L - 1) 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact key 1 (L - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [he0] at h1 h3 n1
  rw [hev] at h2 h4 n2
  have gA : G2.Adj (c (n - 1)) (e a) := hg _ _ n2 h4
  have gB : G2.Adj (c 0) (e b) := hg _ _ n1 h3
  have gAB : G2.Adj (e a) (e b) := hg _ _ n3 h5
  have naX : e a ∉ X := fun hX' => by
    rw [SimpleGraph.compl_adj] at h1; exact h1.2 (hXu _ hX').symm
  have nbX : e b ∉ X := fun hX' => by
    rw [SimpleGraph.compl_adj] at h2; exact h2.2 (hXv _ hX').symm
  obtain ⟨ia, hia, hca⟩ := (hS _ _ gA.symm).resolve_right naX
  obtain ⟨ib, hib, hcb⟩ := (hS _ _ gB.symm).resolve_right nbX
  rw [← hca, hG2C _ _ (by omega) hia] at gA
  rw [← hcb, hG2C _ _ (by omega) hib] at gB
  rw [← hca, ← hcb, hG2C _ _ hia hib] at gAB
  omega
theorem hole_mem_of_adj {H : SimpleGraph V} {D : List V} (h : IsHole H D) {P : V → Prop}
    (hP : ∀ x y, H.Adj x y → P x) : ∀ w ∈ D, P w := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have hL := h.1
  have := (h.2.2 ⟨i, hi⟩ ⟨(i + 1) % D.length, Nat.mod_lt _ (by omega)⟩).mpr (Or.inl rfl)
  exact hP _ _ this
theorem lemma_2_10 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (X : Set V) (hX : IsConnectedSet Gᶜ X)
    (C : List V) (hC : IsHole G C) (h5 : 5 ≤ C.length) (hCX : ∀ v ∈ C, v ∉ X)
    (hcomp : ∀ i v, C[i]? = some v → (IsCompleteTo G v X ↔ i = 0 ∨ i + 1 = C.length)) :
    (∃ x ∈ X, ∀ i v, C[i]? = some v → (G.Adj x v ↔ i = 0 ∨ i + 1 = C.length)) ∨
      (∃ a ∈ X, ∃ b ∈ X, IsLeap G C a b) := by
  classical
  have hne : C ≠ [] := by intro h; simp [h] at h5
  obtain ⟨d0⟩ : Nonempty V := ⟨C.head hne⟩
  set n := C.length with hn
  have hev : Even n := hG.1 C hC
  have hn6 : 6 ≤ n := by rw [Nat.even_iff] at hev; omega
  set c : ℕ → V := fun i => C.getD i d0 with hcdef
  have hcget : ∀ i (hi : i < n), c i = C[i] := fun i hi => getD_eq_getElem' d0 hi
  have hcinj : ∀ i j, i < n → j < n → c i = c j → i = j := by
    intro i j hi hj h; rw [hcget i hi, hcget j hj] at h; exact hC.2.1.getElem_inj_iff.mp h
  have hcmem : ∀ i, i < n → c i ∈ C := fun i hi => getD_mem d0 hi
  have hmemc : ∀ w ∈ C, ∃ i, i < n ∧ c i = w := fun w hw => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw; exact ⟨i, hi, hcget i hi⟩
  have hcsome : ∀ i, i < n → C[i]? = some (c i) := fun i hi => getElem?_getD_of_lt d0 hi
  have hCadj : ∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ ((i + 1) % n = j ∨ (j + 1) % n = i)) := by
    intro i j hi hj; rw [hcget i hi, hcget j hj]; exact hC.2.2 ⟨i, hi⟩ ⟨j, hj⟩
  let S : Set V := {w | w ∈ C ∨ w ∈ X}
  let G2 := cutG G S (c 0) (c (n - 1))
  have hG2 : ∀ x y, G2.Adj x y ↔ (G.Adj x y ∧ x ∈ S ∧ y ∈ S ∧ ¬ (x = c 0 ∧ y = c (n - 1)) ∧
      ¬ (x = c (n - 1) ∧ y = c 0)) := fun x y => Iff.rfl
  have hle : ∀ x y, G2.Adj x y → G.Adj x y := fun x y h => h.1
  have hG2C : ∀ i j, i < n → j < n → (G2.Adj (c i) (c j) ↔ (i + 1 = j ∨ j + 1 = i)) := by
    intro i j hi hj
    rw [hG2, hCadj i j hi hj, succ_mod_eq' hi, succ_mod_eq' hj]
    have hS1 : c i ∈ S := Or.inl (hcmem i hi)
    have hS2 : c j ∈ S := Or.inl (hcmem j hj)
    have e1 : c i = c 0 ↔ i = 0 := ⟨fun h => hcinj _ _ hi (by omega) h, fun h => by rw [h]⟩
    have e2 : c j = c (n - 1) ↔ j = n - 1 := ⟨fun h => hcinj _ _ hj (by omega) h, fun h => by rw [h]⟩
    have e3 : c i = c (n - 1) ↔ i = n - 1 := ⟨fun h => hcinj _ _ hi (by omega) h, fun h => by rw [h]⟩
    have e4 : c j = c 0 ↔ j = 0 := ⟨fun h => hcinj _ _ hj (by omega) h, fun h => by rw [h]⟩
    simp only [hS1, hS2, true_and, e1, e2, e3, e4]
    split_ifs <;> omega
  have hXne : ∀ x ∈ X, ∀ i, i < n → x ≠ c i := fun x hx i hi h => hCX _ (hcmem i hi) (h ▸ hx)
  have hG2X : ∀ x ∈ X, ∀ i, i < n → (G2.Adj x (c i) ↔ G.Adj x (c i)) := by
    intro x hx i hi
    rw [hG2]
    have := hXne x hx 0 (by omega); have := hXne x hx (n - 1) (by omega)
    constructor
    · exact fun h => h.1
    · intro h; exact ⟨h, Or.inr hx, Or.inl (hcmem i hi), by tauto, by tauto⟩
  have hG2XX : ∀ x ∈ X, ∀ y ∈ X, (G2.Adj x y ↔ G.Adj x y) := by
    intro x hx y hy
    rw [hG2]
    have := hXne x hx 0 (by omega); have := hXne x hx (n - 1) (by omega)
    constructor
    · exact fun h => h.1
    · intro h; exact ⟨h, Or.inr hx, Or.inr hy, by tauto, by tauto⟩
  have hXcomp : ∀ i, i < n → (IsCompleteTo G (c i) X ↔ i = 0 ∨ i + 1 = n) :=
    fun i hi => hcomp i _ (hcsome i hi)
  have hXu : ∀ x ∈ X, G2.Adj x (c 0) := fun x hx =>
    (hG2X x hx 0 (by omega)).mpr ((hXcomp 0 (by omega)).mpr (Or.inl rfl) x hx).symm
  have hXv : ∀ x ∈ X, G2.Adj x (c (n - 1)) := fun x hx =>
    (hG2X x hx _ (by omega)).mpr ((hXcomp (n - 1) (by omega)).mpr (Or.inr (by omega)) x hx).symm
  have hS : ∀ x y, G2.Adj x y → (∃ i, i < n ∧ c i = x) ∨ x ∈ X := by
    intro x y h
    rcases h.2.1 with h' | h'
    · exact Or.inl (hmemc x h')
    · exact Or.inr h'
  by_cases hB2 : IsBerge G2
  · have hpath : IsInducedPath G2 C := by
      refine ⟨hne, hC.2.1, fun i j => ?_⟩
      simp only [List.get_eq_getElem]
      rw [← hcget i i.2, ← hcget j j.2]; exact hG2C i j i.2 j.2
    have hXc : IsConnectedSet G2ᶜ X := by
      intro a ha b hb
      let f : Gᶜ.induce X →g G2ᶜ.induce X :=
        { toFun := fun x => x
          map_rel' := by
            intro x y hxy
            show G2ᶜ.Adj x.1 y.1
            have hxy' : Gᶜ.Adj x.1 y.1 := hxy
            rw [SimpleGraph.compl_adj] at hxy' ⊢
            exact ⟨hxy'.1, fun h => hxy'.2 (hle _ _ h)⟩ }
      exact (hX a ha b hb).map f
    have hodd : Odd (n - 1) := by rw [Nat.odd_iff]; rw [Nat.even_iff] at hev; omega
    have hhead : C.head? = some (c 0) := by rw [List.head?_eq_getElem?]; exact hcsome 0 (by omega)
    have hlast : C.getLast? = some (c (n - 1)) := by
      rw [List.getLast?_eq_getElem?]; exact hcsome _ (by omega)
    rcases lemma_2_1 G2 hB2 X hXc C hpath hCX hodd (c 0) (c (n - 1)) hhead hlast
        (fun x hx => (hXu x hx).symm) (fun x hx => (hXv x hx).symm) with
      ⟨i, a, b, ha, hb, hca, hcb⟩ | ⟨-, a, ha, b, hb, hl⟩ | ⟨h4, -⟩
    · exfalso
      have hi1 : i + 1 < n := by
        by_contra h; rw [List.getElem?_eq_none (by omega)] at hb; exact absurd hb (by simp)
      rw [hcsome i (by omega), Option.some_inj] at ha
      rw [hcsome (i + 1) hi1, Option.some_inj] at hb
      subst ha hb
      have h1 := (hXcomp i (by omega)).mp (fun x hx => hle _ _ (hca x hx))
      have h2 := (hXcomp (i + 1) hi1).mp (fun x hx => hle _ _ (hcb x hx))
      omega
    · right
      obtain ⟨hnab, haC, hbC⟩ := hl
      refine ⟨a, ha, b, hb, fun h => hnab ((hG2XX a ha b hb).mpr h), fun i w hw => ?_,
        fun i w hw => ?_⟩
      · have hi : i < n := by
          by_contra h; rw [List.getElem?_eq_none (by omega)] at hw; exact absurd hw (by simp)
        rw [hcsome i hi, Option.some_inj] at hw; subst hw
        rw [← hG2X a ha i hi]; exact haC i _ (hcsome i hi)
      · have hi : i < n := by
          by_contra h; rw [List.getElem?_eq_none (by omega)] at hw; exact absurd hw (by simp)
        rw [hcsome i hi, Option.some_inj] at hw; subst hw
        rw [← hG2X b hb i hi]; exact hbC i _ (hcsome i hi)
    · omega
  · have hDS : ∀ (H : SimpleGraph V) (D : List V), IsHole H D → (∀ x y, H.Adj x y → x ∈ S) →
        (c 0 ∉ D ∨ c (n - 1) ∉ D) → ∀ a ∈ D, ∀ b ∈ D, a ∈ S ∧ b ∈ S ∧
          ¬ (a = c 0 ∧ b = c (n - 1)) ∧ ¬ (a = c (n - 1) ∧ b = c 0) := by
      intro H D hD hHS huv a ha b hb
      refine ⟨hole_mem_of_adj hD hHS a ha, hole_mem_of_adj hD hHS b hb, ?_, ?_⟩
      · rintro ⟨rfl, rfl⟩; tauto
      · rintro ⟨rfl, rfl⟩; tauto
    by_cases hh : ∀ D : List V, IsHole G2 D → Even D.length
    · 
      have : ∃ D : List V, IsHole G2ᶜ D ∧ ¬ Even D.length := by
        by_contra hno; push Not at hno; exact hB2 ⟨hh, hno⟩
      obtain ⟨D, hD, hDodd⟩ := this
      have hL5 : 5 ≤ D.length := by
        have := hD.1; rw [Nat.not_even_iff_odd, Nat.odd_iff] at hDodd; omega
      have hDne : D ≠ [] := by intro h; simp [h] at hL5
      have hr := rimHole_of_isHole hD d0
      have hDS' : ∀ w ∈ D, w ∈ S := by
        intro w hw
        by_contra hwS
        obtain ⟨pw, hpw, hpw'⟩ := (mem_iff_rim d0).mp hw
        have hr' := hr.shift pw
        have hiso : ∀ k, 0 < k → k < D.length → G2ᶜ.Adj (rim D d0 (pw + 0)) (rim D d0 (pw + k)) := by
          intro k hk1 hk2
          rw [SimpleGraph.compl_adj]
          refine ⟨fun h => ?_, fun h => hwS (by rw [← hpw']; simpa using h.2.1)⟩
          have := hr'.inj_lt (by omega) hk2 h; omega
        exact rim_three hr' (show 1 < D.length by omega) (show 2 < D.length by omega)
          (show 3 < D.length by omega) (show 0 < D.length by omega) (by omega) (by omega) (by omega)
          (hiso 1 (by omega) (by omega)) (hiso 2 (by omega) (by omega)) (hiso 3 (by omega) (by omega))
      have huvD : c 0 ∈ D ∧ c (n - 1) ∈ D := by
        by_contra hno
        rw [not_and_or] at hno
        have hGD : IsHole Gᶜ D := hole_transfer hD (fun a ha b hb => by
          rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj, hG2]
          have h1 := hDS' a ha; have h2 := hDS' b hb
          have h3 : ¬ (a = c 0 ∧ b = c (n - 1)) := by rintro ⟨rfl, rfl⟩; tauto
          have h4 : ¬ (a = c (n - 1) ∧ b = c 0) := by rintro ⟨rfl, rfl⟩; tauto
          tauto)
        exact hDodd (hG.2 D hGD)
      obtain ⟨pu, hpu, hpu'⟩ := (mem_iff_rim d0).mp huvD.1
      obtain ⟨pv, hpv, hpv'⟩ := (mem_iff_rim d0).mp huvD.2
      exact (antihole_case hn6 hcinj hG2C hS hXu hXv hr hL5 hpu hpv hpu' hpv').elim
    · push Not at hh
      obtain ⟨D, hD, hDodd⟩ := hh
      have hL5 : 5 ≤ D.length := by
        have := hD.1; rw [Nat.not_even_iff_odd, Nat.odd_iff] at hDodd; omega
      have hr := rimHole_of_isHole hD d0
      have hDS2 : ∀ x y, G2.Adj x y → x ∈ S := fun x y h => h.2.1
      have huvD : c 0 ∈ D ∧ c (n - 1) ∈ D := by
        by_contra hno
        rw [not_and_or] at hno
        have hGD : IsHole G D := hole_transfer hD (fun a ha b hb => by
          obtain ⟨h1, h2, h3, h4⟩ := hDS G2 D hD hDS2 hno a ha b hb
          rw [hG2]; tauto)
        exact hDodd (hG.1 D hGD)
      obtain ⟨pu, hpu, hpu'⟩ := (mem_iff_rim d0).mp huvD.1
      obtain ⟨pv, hpv, hpv'⟩ := (mem_iff_rim d0).mp huvD.2
      obtain ⟨x, hxX, -, hx⟩ := hat_case hn6 hcinj hG2C (fun i hi => fun h => hXne _ h i hi rfl)
        hS hXu hXv hr hL5 hpu hpv hpu' hpv'
      left
      refine ⟨x, hxX, fun i w hw => ?_⟩
      have hi : i < n := by
        by_contra h; rw [List.getElem?_eq_none (by omega)] at hw; exact absurd hw (by simp)
      rw [hcsome i hi, Option.some_inj] at hw; subst hw
      constructor
      · intro hadj
        by_contra hne'
        exact hx i (by omega) (by omega) ((hG2X x hxX i hi).mpr hadj)
      · intro h
        exact ((hXcomp i hi).mpr h x hxX).symm
end G8
end TOOLSAux
open TOOLSAux
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (X : Set V) (hX : IsConnectedSet Gᶜ X)
    (C : List V) (hC : IsHole G C) (h5 : 5 ≤ C.length) (hCX : ∀ v ∈ C, v ∉ X)
    (hcomp : ∀ i v, C[i]? = some v → (IsCompleteTo G v X ↔ i = 0 ∨ i + 1 = C.length)) :
    (∃ x ∈ X, ∀ i v, C[i]? = some v → (G.Adj x v ↔ i = 0 ∨ i + 1 = C.length)) ∨
      (∃ a ∈ X, ∃ b ∈ X, IsLeap G C a b) := by
  apply TOOLSAux.lemma_2_10 <;> assumption
