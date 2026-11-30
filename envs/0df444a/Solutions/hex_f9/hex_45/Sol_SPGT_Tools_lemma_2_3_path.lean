-- Prove2me | solution 1 for SPGT.Tools.lemma_2_3_path
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:33:53.600298+00:00
-- url     : https://prove2.me/submissions/acf36ac1-332e-4260-a5a3-fccb4d8483f4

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
section G4
variable {V : Type*}
theorem pair2_IP {H : SimpleGraph V} {x y : V} (hxy : H.Adj x y) : IP H (pair2 x y) 1 := by
  refine ⟨fun i j hi hj he => ?_, fun i j hi hj => ?_⟩
  · interval_cases i <;> interval_cases j <;> simp_all [pair2, hxy.ne, hxy.ne.symm]
  · interval_cases i <;> interval_cases j <;> simp [hxy, hxy.symm]
theorem lemma_2_5 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (X : Set V) (hX : IsConnectedSet Gᶜ X) (P : List V) (hP : IsInducedPath G P)
    (hPX : ∀ v ∈ P, v ∉ X) (hodd : Odd (P.length - 1)) (u w : V) (hu : P.head? = some u)
    (hw : P.getLast? = some w) (huX : IsCompleteTo G u X) (hwX : IsCompleteTo G w X)
    (hno : ¬ HasCompleteEdge G X P) (v : V) (hv : IsCompleteTo G v X) :
    (∃ i x, i ≤ 1 ∧ P[i]? = some x ∧ G.Adj v x) ∨
      (∀ i x, 0 < i → i + 1 < P.length → P[i]? = some x → (G.Adj v x ↔ i + 2 = P.length)) := by
  have hne := hP.1
  have hpos : 0 < P.length := List.length_pos_iff.mpr hne
  have hlen2 : 2 ≤ P.length := by obtain ⟨r, hr⟩ := hodd; omega
  have hpa := hP.2.2
  have hadjI : ∀ i j (hi : i < P.length) (hj : j < P.length),
      (G.Adj P[i] P[j] ↔ (i + 1 = j ∨ j + 1 = i)) := fun i j hi hj => hpa ⟨i, hi⟩ ⟨j, hj⟩
  have hvX : v ∉ X := fun h => G.irrefl (hv v h)
  by_cases hvP : v ∈ P
  · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hvP
    by_cases ht0 : t = 0
    · subst ht0
      exact Or.inl ⟨1, P[1], le_rfl, List.getElem?_eq_getElem _, (hadjI 0 1 ht (by omega)).mpr
        (Or.inl rfl)⟩
    by_cases htl : t + 1 = P.length
    · right
      intro i x hi0 hi1 hx
      rw [List.getElem?_eq_getElem (by omega), Option.some_inj] at hx
      subst hx
      rw [hadjI t i ht (by omega)]; omega
    · exact absurd hv (no_interior_complete G hG X hX P hP hPX hodd u w hu hw huX hwX hno t
        (by omega) (by omega) _ (List.getElem?_eq_getElem ht))
  by_contra hcon
  push Not at hcon
  obtain ⟨hc1, i', x', hi0', hi1', hx', hxne⟩ := hcon
  have hnb : ∃ t, 0 < t ∧ t + 3 ≤ P.length ∧ G.Adj v (P.getD t u) := by
    rcases hxne with ⟨hva, hne2⟩ | ⟨hva, hi2⟩
    · refine ⟨i', hi0', by omega, ?_⟩
      rw [getD_of_getElem? hx']; exact hva
    · obtain ⟨p, ⟨i, hi0, hi1, hpi⟩, hvp⟩ :=
        lemma_2_2 G hG X hX P hP hPX hodd u w hu hw huX hwX hno v hv
      refine ⟨i, hi0, ?_, ?_⟩
      · by_contra h
        have : i = i' := by omega
        subst this; rw [hx', Option.some_inj] at hpi; subst hpi; exact hva hvp
      · rw [getD_of_getElem? hpi]; exact hvp
  obtain ⟨t, ht0, ht3, hvt⟩ := hnb
  have ht1 : 2 ≤ t := by
    by_contra h
    have : t = 1 := by omega
    subst this
    exact hc1 1 _ le_rfl (getElem?_getD_of_lt u (by omega)) hvt
  have hl6 : 6 ≤ P.length := by
    rw [Nat.odd_iff] at hodd; omega
  rcases lemma_2_1 G hG X hX P hP hPX hodd u w hu hw huX hwX with hce | ⟨-, a, ha, b, hb, hl⟩ |
    ⟨hl4, -⟩
  · exact hno hce
  swap
  · omega
  obtain ⟨hnab, haP', hbP'⟩ := hl
  have haP : ∀ i (hi : i < P.length), (G.Adj a P[i] ↔ (i = 0 ∨ i = 1 ∨ i + 1 = P.length)) :=
    fun i hi => haP' i _ (List.getElem?_eq_getElem hi)
  have hbP : ∀ i (hi : i < P.length), (G.Adj b P[i] ↔ (i = 0 ∨ i + 2 = P.length ∨
      i + 1 = P.length)) := fun i hi => hbP' i _ (List.getElem?_eq_getElem hi)
  have haPm : ∀ x ∈ P, x ≠ a := fun x hx he => hPX x hx (he ▸ ha)
  have hbPm : ∀ x ∈ P, x ≠ b := fun x hx he => hPX x hx (he ▸ hb)
  have hab : a ≠ b := by
    intro he; subst he
    have h1 := (haP 1 (by omega)).mpr (Or.inr (Or.inl rfl))
    rw [hbP 1 (by omega)] at h1; omega
  have hP0b : G.Adj P[0] b := ((hbP 0 hpos).mpr (Or.inl rfl)).symm
  have hp1 := (IP_of_isInducedPath hP u).sub 1 (P.length - 3) (by omega) (by omega)
  set m := P.length - 3 - 1 with hm
  have hgd : ∀ s (hs : s ≤ m), P.getD (1 + s) u = P[1 + s]'(by omega) :=
    fun s hs => getD_eq_getElem' u (by omega)
  let p : Fin 3 → ℕ → V := fun i =>
    if i.val = 0 then pair2 P[0] b else if i.val = 1 then (fun s => P.getD (1 + s) u)
    else (fun _ => a)
  let k : Fin 3 → ℕ := fun i => if i.val = 0 then 1 else if i.val = 1 then m else 0
  have hp0 : p 0 = pair2 P[0] b := rfl
  have hp1' : p 1 = (fun s => P.getD (1 + s) u) := rfl
  have hp2 : p 2 = (fun _ => a) := rfl
  have hk0 : k 0 = 1 := rfl
  have hk1 : k 1 = m := rfl
  have hk2 : k 2 = 0 := rfl
  have hall : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have hIP : ∀ i, IP G (p i) (k i) := by
    intro i; rcases hall i with rfl | rfl | rfl
    · rw [hp0, hk0]; exact pair2_IP hP0b
    · rw [hp1', hk1]; exact hp1
    · rw [hp2, hk2]; exact IP.single G a
  have hvp : ∀ i t, t ≤ k i → v ≠ p i t := by
    intro i t ht; rcases hall i with rfl | rfl | rfl
    · rw [hk0] at ht; rw [hp0]
      interval_cases t
      · rw [pair2_zero]; intro he; exact hvP (he ▸ List.getElem_mem _)
      · rw [pair2_one]; intro he; exact hvX (he ▸ hb)
    · rw [hk1] at ht; rw [hp1']
      intro he; exact hvP (he ▸ getD_mem u (by omega))
    · rw [hp2]; intro he; exact hvX (he ▸ ha)
  have e01 : ∀ s t, s ≤ 1 → t ≤ m →
      (pair2 P[0] b s ≠ P.getD (1 + t) u) ∧
      (G.Adj (pair2 P[0] b s) (P.getD (1 + t) u) ↔ (s = 0 ∧ t = 0)) := by
    intro s t hs ht
    rw [hgd t ht]
    interval_cases s
    · rw [pair2_zero]
      refine ⟨fun he => ?_, ?_⟩
      · have := hP.2.1.getElem_inj_iff.mp he; omega
      · rw [hadjI 0 (1 + t) hpos (by omega)]; omega
    · rw [pair2_one]
      refine ⟨fun he => hbPm _ (List.getElem_mem _) he.symm, ?_⟩
      rw [hbP (1 + t) (by omega)]; omega
  have e02 : ∀ s, s ≤ 1 → (pair2 P[0] b s ≠ a) ∧ (G.Adj (pair2 P[0] b s) a ↔ s = 0) := by
    intro s hs
    interval_cases s
    · rw [pair2_zero]
      exact ⟨haPm _ (List.getElem_mem _), by
        exact iff_of_true ((haP 0 hpos).mpr (Or.inl rfl)).symm rfl⟩
    · rw [pair2_one]
      exact ⟨hab.symm, by simp only [one_ne_zero, iff_false]; exact fun h => hnab h.symm⟩
  have e12 : ∀ t, t ≤ m →
      (P.getD (1 + t) u ≠ a) ∧ (G.Adj (P.getD (1 + t) u) a ↔ t = 0) := by
    intro t ht
    rw [hgd t ht]
    refine ⟨haPm _ (List.getElem_mem _), ?_⟩
    rw [G.adj_comm, haP (1 + t) (by omega)]; omega
  have hdisj : ∀ i j, i ≠ j → ∀ s t, s ≤ k i → t ≤ k j → p i s ≠ p j t := by
    intro i j hij s t hs ht
    rcases hall i with rfl | rfl | rfl <;> rcases hall j with rfl | rfl | rfl <;>
      first | exact absurd rfl hij | skip
    · rw [hk0] at hs; rw [hk1] at ht; rw [hp0, hp1']; exact (e01 s t hs ht).1
    · rw [hk0] at hs; rw [hk2] at ht; rw [hp0, hp2]; exact (e02 s hs).1
    · rw [hk1] at hs; rw [hk0] at ht; rw [hp0, hp1']; exact fun he => (e01 t s ht hs).1 he.symm
    · rw [hk1] at hs; rw [hp1', hp2]; exact (e12 s hs).1
    · rw [hk0] at ht; rw [hp0, hp2]; exact fun he => (e02 t ht).1 he.symm
    · rw [hk1] at ht; rw [hp1', hp2]; exact fun he => (e12 t ht).1 he.symm
  have hedge : ∀ i j, i ≠ j → ∀ s t, s ≤ k i → t ≤ k j →
      (G.Adj (p i s) (p j t) ↔ (s = 0 ∧ t = 0)) := by
    intro i j hij s t hs ht
    rcases hall i with rfl | rfl | rfl <;> rcases hall j with rfl | rfl | rfl <;>
      first | exact absurd rfl hij | skip
    · rw [hk0] at hs; rw [hk1] at ht; rw [hp0, hp1']; exact (e01 s t hs ht).2
    · rw [hk0] at hs; rw [hk2] at ht; rw [hp0, hp2]; rw [(e02 s hs).2]; omega
    · rw [hk1] at hs; rw [hk0] at ht; rw [hp0, hp1']
      show G.Adj (P.getD (1 + s) u) (pair2 P[0] b t) ↔ _
      rw [G.adj_comm, (e01 t s ht hs).2]; tauto
    · rw [hk1] at hs; rw [hk2] at ht; rw [hp1', hp2]
      show G.Adj (P.getD (1 + s) u) a ↔ _
      rw [(e12 s hs).2]; omega
    · rw [hk2] at hs; rw [hk0] at ht; rw [hp0, hp2]
      show G.Adj a (pair2 P[0] b t) ↔ _
      rw [G.adj_comm, (e02 t ht).2]; omega
    · rw [hk2] at hs; rw [hk1] at ht; rw [hp1', hp2]
      show G.Adj a (P.getD (1 + t) u) ↔ _
      rw [G.adj_comm, (e12 t ht).2]; omega
  have hnbs : ∀ i, ∃ t, t ≤ k i ∧ G.Adj v (p i t) := by
    intro i; rcases hall i with rfl | rfl | rfl
    · exact ⟨1, by rw [hk0], by rw [hp0, pair2_one]; exact hv b hb⟩
    · refine ⟨t - 1, by rw [hk1]; omega, ?_⟩
      rw [hp1']; show G.Adj v (P.getD (1 + (t - 1)) u)
      rw [show 1 + (t - 1) = t by omega]; exact hvt
    · exact ⟨0, by rw [hk2], by rw [hp2]; exact hv a ha⟩
  obtain ⟨i, j, hij, hvi, hvj⟩ := link_triangle hG v p k hIP hvp hdisj hedge hnbs
  have h0 : ¬ G.Adj v (p 0 0) := by
    rw [hp0, pair2_zero]; exact hc1 0 _ (by omega) (List.getElem?_eq_getElem hpos)
  have h1 : ¬ G.Adj v (p 1 0) := by
    rw [hp1']; show ¬ G.Adj v (P.getD (1 + 0) u)
    exact hc1 1 _ le_rfl (getElem?_getD_of_lt u (by omega))
  rcases hall i with rfl | rfl | rfl
  · exact h0 hvi
  · exact h1 hvi
  · rcases hall j with rfl | rfl | rfl
    · exact h0 hvj
    · exact h1 hvj
    · exact hij rfl
end G4
section G5
variable {V : Type*}
theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | n, h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega
theorem lemma_2_4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (v : V) (a : Fin 3 → V)
    (P : Fin 3 → List V) (hP : ∀ i, IsInducedPath G (P i)) (ha : ∀ i, (P i).head? = some (a i))
    (hdisj : ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j)
    (hedge : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, (G.Adj x y ↔ x = a i ∧ y = a j))
    (hv : ∀ i, ∃ x ∈ P i, G.Adj v x) :
    ∃ i j, i ≠ j ∧ G.Adj v (a i) ∧ G.Adj v (a j) := by
  have hamem : ∀ i, a i ∈ P i := fun i => List.mem_of_mem_head? (ha i)
  have htri : ∀ i j, i ≠ j → G.Adj (a i) (a j) := fun i j hij =>
    (hedge i j hij _ (hamem i) _ (hamem j)).mpr ⟨rfl, rfl⟩
  by_cases hvin : ∃ i, v ∈ P i
  · obtain ⟨i, hi⟩ := hvin
    have key : ∀ j, j ≠ i → v = a i := by
      intro j hji
      obtain ⟨x, hx, hvx⟩ := hv j
      exact ((hedge i j (Ne.symm hji) v hi x hx).mp hvx).1
    rcases fin3_cases i with rfl | rfl | rfl
    · have := key 1 (by decide); subst this
      exact ⟨1, 2, by decide, htri 0 1 (by decide), htri 0 2 (by decide)⟩
    · have := key 0 (by decide); subst this
      exact ⟨0, 2, by decide, htri 1 0 (by decide), htri 1 2 (by decide)⟩
    · have := key 0 (by decide); subst this
      exact ⟨0, 1, by decide, htri 2 0 (by decide), htri 2 1 (by decide)⟩
  push Not at hvin
  have hpos : ∀ i, 0 < (P i).length := fun i => List.length_pos_iff.mpr (hP i).1
  let p : Fin 3 → ℕ → V := fun i t => (P i).getD t (a i)
  let k : Fin 3 → ℕ := fun i => (P i).length - 1
  have hp0 : ∀ i, p i 0 = a i := fun i => getD_head (ha i)
  have hmem : ∀ i t, t ≤ k i → p i t ∈ P i := fun i t ht => getD_mem _ (by simp only [k] at ht; have := hpos i; omega)
  have hai : ∀ i t, t ≤ k i → (p i t = a i ↔ t = 0) := by
    intro i t ht
    have h := head_iff (hP i).2.1 (a i) (s := t) (by simp only [k] at ht; have := hpos i; omega)
    rw [ha i, Option.some_inj] at h
    simp only [p]; rw [eq_comm]; exact h
  obtain ⟨i, j, hij, h1, h2⟩ := link_triangle hG v p k (fun i => IP_of_isInducedPath (hP i) (a i))
    (fun i t ht he => hvin i (he ▸ hmem i t ht))
    (fun i j hij s t hs ht he => hdisj i j hij _ (hmem i s hs) (he ▸ hmem j t ht))
    (fun i j hij s t hs ht => by
      rw [hedge i j hij _ (hmem i s hs) _ (hmem j t ht), hai i s hs, hai j t ht])
    (fun i => by
      obtain ⟨x, hx, hvx⟩ := hv i
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
      exact ⟨t, by simp only [k]; omega, by simp only [p]; rw [getD_eq_getElem' _ ht]; exact hvx⟩)
  exact ⟨i, j, hij, hp0 i ▸ h1, hp0 j ▸ h2⟩
theorem ecnt_card [DecidableEq V] (G : SimpleGraph V) (X : Finset V) (p : ℕ → V) (i j : ℕ) :
    ecnt G X p i j = {t | i ≤ t ∧ t < j ∧ XC G X (p t) ∧ XC G X (p (t + 1))}.ncard := by
  classical
  have e : {t | i ≤ t ∧ t < j ∧ XC G X (p t) ∧ XC G X (p (t + 1))} =
      ↑((Finset.Ico i j).filter (fun t => XC G X (p t) ∧ XC G X (p (t + 1)))) := by
    ext t; simp [and_assoc]
  rw [e, Set.ncard_coe_finset, Finset.card_filter]
  rfl
theorem lemma_2_3_path {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (X : Set V) (hX : IsConnectedSet Gᶜ X) (P : List V) (hP : IsInducedPath G P)
    (hPX : ∀ v ∈ P, v ∉ X)
    (i j : ℕ) (hij : i ≤ j) (hj : j < P.length)
    (hi' : ∀ v, P[i]? = some v → IsCompleteTo G v X)
    (hj' : ∀ v, P[j]? = some v → IsCompleteTo G v X) :
    ({t | i ≤ t ∧ t < j ∧ ∃ u w, P[t]? = some u ∧ P[t + 1]? = some w ∧ IsCompleteTo G u X ∧
        IsCompleteTo G w X}.ncard % 2 = (j - i) % 2) ∨
      (∀ t v, P[t]? = some v → IsCompleteTo G v X → t = i ∨ t = j) := by
  have hpos : 0 < P.length := List.length_pos_iff.mpr hP.1
  obtain ⟨d⟩ : Nonempty V := ⟨P[0]⟩
  set p := fun t => P.getD t d with hpdef
  have hPt : ∀ t, t < P.length → P[t]? = some (p t) := fun t ht => getElem?_getD_of_lt d ht
  rcases X.eq_empty_or_nonempty with hXe | hXne
  · left
    have e : {t | i ≤ t ∧ t < j ∧ ∃ u w, P[t]? = some u ∧ P[t + 1]? = some w ∧
        IsCompleteTo G u X ∧ IsCompleteTo G w X} = ↑(Finset.Ico i j) := by
      ext t
      simp only [Set.mem_ofPred_eq, Finset.coe_Ico, Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2, p t, p (t + 1), hPt t (by omega), hPt (t + 1) (by omega),
          fun x hx => by simp [hXe] at hx, fun x hx => by simp [hXe] at hx⟩
    rw [e, Set.ncard_coe_finset, Nat.card_Ico]
  have hAC := ac_of_conn hXne hX
  have hp := IP_of_isInducedPath hP d
  have hpX : ∀ t, t ≤ P.length - 1 → p t ∉ yf X := fun t ht => by
    rw [mem_yf]; exact hPX _ (getD_mem d (by omega))
  have hxc : ∀ t, t < P.length → (XC G (yf X) (p t) ↔ IsCompleteTo G (p t) X) := by
    intro t ht; rw [xc_iff]; exact ⟨fun h => h.2, fun h => ⟨hPX _ (getD_mem d ht), h⟩⟩
  have hXi : XC G (yf X) (p i) := (hxc i (by omega)).mpr (hi' _ (hPt i (by omega)))
  have hXj : XC G (yf X) (p j) := (hxc j hj).mpr (hj' _ (hPt j hj))
  have hS : {t | i ≤ t ∧ t < j ∧ ∃ u w, P[t]? = some u ∧ P[t + 1]? = some w ∧
      IsCompleteTo G u X ∧ IsCompleteTo G w X}.ncard = ecnt G (yf X) p i j := by
    rw [ecnt_card]
    congr 1; ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, u, w, hu, hw, hu', hw'⟩
      rw [hPt t (by omega), Option.some_inj] at hu
      rw [hPt (t + 1) (by omega), Option.some_inj] at hw
      subst hu hw
      exact ⟨h1, h2, (hxc t (by omega)).mpr hu', (hxc (t + 1) (by omega)).mpr hw'⟩
    · rintro ⟨h1, h2, hu, hw⟩
      exact ⟨h1, h2, _, _, hPt t (by omega), hPt (t + 1) (by omega),
        ((hxc t (by omega)).mp hu), ((hxc (t + 1) (by omega)).mp hw)⟩
  have hW := wonderful_WH hG hAC
  rcases Nat.eq_or_lt_of_le hij with hij' | hij'
  · left; subst hij'
    rw [hS]; simp [ecnt]
  by_cases hout : ∃ t, t ≤ P.length - 1 ∧ XC G (yf X) (p t) ∧ (t < i ∨ j < t)
  · left; rw [hS]
    exact cor23_gen hG hW hp hpX (j - i) i j rfl hij' (by omega) hXi hXj hout
  by_cases hmid : ∃ m, i < m ∧ m < j ∧ XC G (yf X) (p m)
  · left; rw [hS]
    obtain ⟨m, hm1, hm2, hmX⟩ := hmid
    have e1 := cor23_gen hG hW hp hpX (m - i) i m rfl hm1 (by omega) hXi hmX
      ⟨j, by omega, hXj, Or.inr hm2⟩
    have e2 := cor23_gen hG hW hp hpX (j - m) m j rfl hm2 (by omega) hmX hXj
      ⟨i, by omega, hXi, Or.inl hm1⟩
    change ecnt G (yf X) p i m % 2 = (m - i) % 2 at e1
    change ecnt G (yf X) p m j % 2 = (j - m) % 2 at e2
    rw [ecnt_split G _ p hm1.le hm2.le]
    omega
  · right
    intro t v hv hvX
    have ht : t < P.length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hv; exact absurd hv (by simp)
    rw [hPt t ht, Option.some_inj] at hv; subst hv
    have := (hxc t ht).mpr hvX
    by_contra hne
    rcases Nat.lt_or_ge t i with h1 | h1
    · exact hout ⟨t, by omega, this, Or.inl h1⟩
    rcases Nat.lt_or_ge j t with h2 | h2
    · exact hout ⟨t, by omega, this, Or.inr h2⟩
    exact hmid ⟨t, by omega, by omega, this⟩
end G5
end TOOLSAux
open TOOLSAux
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (X : Set V)
    (hX : IsConnectedSet Gᶜ X) (P : List V) (hP : IsInducedPath G P) (hPX : ∀ v ∈ P, v ∉ X)
    (i j : ℕ) (hij : i ≤ j) (hj : j < P.length)
    (hi' : ∀ v, P[i]? = some v → IsCompleteTo G v X) (hj' : ∀ v, P[j]? = some v → IsCompleteTo G v X) :
    ({t | i ≤ t ∧ t < j ∧ ∃ u w, P[t]? = some u ∧ P[t + 1]? = some w ∧ IsCompleteTo G u X ∧
        IsCompleteTo G w X}.ncard % 2 = (j - i) % 2) ∨
      (∀ t v, P[t]? = some v → IsCompleteTo G v X → t = i ∨ t = j) := by
  apply TOOLSAux.lemma_2_3_path <;> assumption
