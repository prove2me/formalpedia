-- Prove2me | solution 1 for SPGT.S16.crst_16_1_claim1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:47:03.983134+00:00
-- url     : https://prove2.me/submissions/d79a9085-0bae-408a-8629-568383d76a26

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_ed.hex_94.Def_SPGT_S16_Wheel
import Theorems.hex_22.hex_47.Thm_SPGT_S16_crst_16_1_c1_far
import Theorems.hex_04.hex_21.Thm_SPGT_S16_crst_16_1_c1_four
import Theorems.hex_b0.hex_c9.Thm_SPGT_S16_crst_16_1_c1_two
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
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
theorem rec_iff {G : SimpleGraph V} {cl : List V} (hne : cl ≠ []) (d : V) (Y : Set V) (k : ℕ) :
    RimEdgeComplete G cl Y k ↔
      IsCompleteTo G (rim cl d k) Y ∧ IsCompleteTo G (rim cl d (k + 1)) Y := by
  unfold RimEdgeComplete
  constructor
  · intro h
    exact ⟨h 0 (by omega) _ (by rw [cyc_eq_rim hne d, Nat.add_zero]), h 1 le_rfl _ (by rw [cyc_eq_rim hne d])⟩
  · rintro ⟨h0, h1⟩ t ht u hu
    rw [cyc_eq_rim hne d] at hu
    cases hu
    interval_cases t
    · simpa using h0
    · exact h1
theorem rec_iff_xc {G : SimpleGraph V} [Fintype V] {cl : List V} (hne : cl ≠ []) (d : V)
    {Y : Set V} (hY : ∀ v ∈ cl, v ∉ Y) (k : ℕ) :
    RimEdgeComplete G cl Y k ↔
      XC G (yf Y) (rim cl d k) ∧ XC G (yf Y) (rim cl d (k + 1)) := by
  rw [rec_iff hne d, xc_iff, xc_iff]
  have h1 := hY _ (rim_mem hne d k)
  have h2 := hY _ (rim_mem hne d (k + 1))
  tauto
theorem arcCount_eq {G : SimpleGraph V} [Fintype V] {cl : List V} (hne : cl ≠ []) (d : V)
    {Y : Set V} (hY : ∀ v ∈ cl, v ∉ Y) (i dd : ℕ) :
    arcCount G cl Y i dd = ecnt G (yf Y) (rim cl d) i (i + dd) := by
  classical
  unfold arcCount ecnt
  rw [Finset.card_filter, Finset.sum_Ico_eq_sum_range, show i + dd - i = dd by omega]
  apply Finset.sum_congr rfl
  intro t _
  have := rec_iff_xc (G := G) hne d hY (i + t)
  by_cases h : RimEdgeComplete G cl Y (i + t)
  · rw [if_pos h, if_pos (this.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]
section wheel
variable {G : SimpleGraph V} [Fintype V] {cl : List V} {Y : Set V}
theorem wh_ne_nil (hW : IsWheel G cl Y) : cl ≠ [] := by
  intro h; have := hW.2.1; simp [h] at this
theorem wh_rimHole (hW : IsWheel G cl Y) (d : V) : RimHole G (rim cl d) cl.length :=
  rimHole_of_isHole hW.1 d
theorem wh_ac (hW : IsWheel G cl Y) : AC G (yf Y) := ac_of_conn hW.2.2.1 hW.2.2.2.1
theorem wh_notX (hW : IsWheel G cl Y) (d : V) (t : ℕ) : rim cl d t ∉ yf Y := by
  rw [mem_yf]; exact hW.2.2.2.2.1 _ (rim_mem (wh_ne_nil hW) d t)
theorem wh_total_even (hG : IsBerge G) (hW : IsWheel G cl Y) (d : V) (s : ℕ) :
    ecnt G (yf Y) (rim cl d) s (s + cl.length) % 2 = 0 := by
  obtain ⟨h1, h6, hYn, hYc, hYd, i, j, hi, hj, hij, hij1, hji1, hri, hrj⟩ := hW
  have hne : cl ≠ [] := by intro h; simp [h] at h6
  rw [rec_iff_xc hne d hYd] at hri hrj
  exact total_even hG (ac_of_conn hYn hYc) (rimHole_of_isHole h1 d)
    (fun t => by rw [mem_yf]; exact hYd _ (rim_mem hne d t)) hi hj hij hij1 hji1
    hri.1 hri.2 hrj.1 hrj.2 s
theorem wh_swp_iff [DecidableEq V] (hG : IsBerge G) (hW : IsWheel G cl Y) (d : V) {x y : ℕ}
    (hx : x < cl.length) (hy : y < cl.length) :
    SameWheelParity G cl Y (rim cl d x) (rim cl d y) ↔
      ecnt G (yf Y) (rim cl d) 0 x % 2 = ecnt G (yf Y) (rim cl d) 0 y % 2 := by
  have hne := wh_ne_nil hW
  have hnd := hW.1.2.1
  have hYd := hW.2.2.2.2.1
  have hc := wh_rimHole hW d
  unfold SameWheelParity
  rw [idxOf_rim hnd d hx, idxOf_rim hnd d hy, arcCount_eq hne d hYd, arcCount_eq hne d hYd]
  have htot := wh_total_even hG hW d 0
  simp only [Nat.zero_add] at htot
  generalize hn : cl.length = n at *
  have key : ∀ a b, a < n → b < n → a ≤ b →
      ((Even (ecnt G (yf Y) (rim cl d) a (a + (b + n - a) % n)) ∨
        Even (ecnt G (yf Y) (rim cl d) b (b + (a + n - b) % n))) ↔
      ecnt G (yf Y) (rim cl d) 0 a % 2 = ecnt G (yf Y) (rim cl d) 0 b % 2) := by
    intro a b ha hb hab
    rcases Nat.eq_or_lt_of_le hab with h | h
    · subst h; simp [ecnt]
    · rw [show b + n - a = (b - a) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (show a + n - b < n by omega), show a + (b - a) = b by omega,
        show b + (a + n - b) = a + n by omega]
      have e1 := ecnt_split G (yf Y) (rim cl d) (Nat.zero_le a) h.le
      have e2 := ecnt_split G (yf Y) (rim cl d) h.le (show b ≤ n by omega)
      have e3 := ecnt_split G (yf Y) (rim cl d) (show b ≤ n by omega) (show n ≤ a + n by omega)
      have e4 := ecnt_split G (yf Y) (rim cl d) (Nat.zero_le b) (show b ≤ n by omega)
      have e5 := ecnt_per (G := G) (X := yf Y) hc.per 0 a
      rw [Nat.zero_add] at e5
      simp only [Nat.even_iff]
      omega
  rcases le_total x y with hxy | hxy
  · exact key x y hx hy hxy
  · rw [or_comm, eq_comm]; exact key y x hy hx hxy
end wheel
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem rim_mod (L : List V) (d : V) (t : ℕ) : rim L d (t % L.length) = rim L d t := by
  unfold rim; rw [Nat.mod_mod]
theorem rim_add_mod (L : List V) (d : V) (a t : ℕ) :
    rim L d (a % L.length + t) = rim L d (a + t) := by
  unfold rim; rw [Nat.mod_add_mod]
theorem rim_per (L : List V) (d : V) (t : ℕ) : rim L d (t + L.length) = rim L d t := by
  unfold rim; rw [Nat.add_mod_right]
theorem conn_insert {H : SimpleGraph V} {Y : Set V} (hY : IsConnectedSet H Y) {y0 v : V}
    (hy0 : y0 ∈ Y) (hadj : H.Adj v y0) : IsConnectedSet H (insert v Y) := by
  have hsub : Y ⊆ insert v Y := Set.subset_insert v Y
  let f : H.induce Y →g H.induce (insert v Y) :=
    { toFun := fun x => ⟨x.1, hsub x.2⟩
      map_rel' := fun h => h }
  have hv : ∀ a (ha : a ∈ Y), (H.induce (insert v Y)).Reachable ⟨v, Set.mem_insert v Y⟩
      ⟨a, hsub ha⟩ := by
    intro a ha
    have h1 : (H.induce (insert v Y)).Adj ⟨v, Set.mem_insert v Y⟩ ⟨y0, hsub hy0⟩ := hadj
    exact h1.reachable.trans ((hY y0 hy0 a ha).map f)
  intro a ha b hb
  rcases Set.mem_insert_iff.mp ha with rfl | ha'
  · rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · rfl
    · exact hv b hb'
  · rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · exact (hv a ha').symm
    · exact (hY a ha' b hb').map f
theorem isWheel_of_odd {G : SimpleGraph V} {cl : List V} {Y : Set V} (h : IsOddWheel G cl Y) :
    IsWheel G cl Y := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨i, j, hi, hj, a, b, c', _, e, f⟩, _⟩ := h
  exact ⟨h1, h2, h3, h4, h5, i, j, hi, hj, a, b, c', e, f⟩
theorem odd_seg_of {G : SimpleGraph V} {cl : List V} {Y : Set V} (h : IsOddWheel G cl Y) (d : V) :
    ∃ s k, s < cl.length ∧ Odd k ∧ k + 2 ≤ cl.length ∧
      (∀ t, t ≤ k → IsCompleteTo G (rim cl d (s + t)) Y) ∧
      ¬ IsCompleteTo G (rim cl d (s + cl.length - 1)) Y ∧
      ¬ IsCompleteTo G (rim cl d (s + k + 1)) Y := by
  have hne : cl ≠ [] := by intro h'; have := h.2.1; simp [h'] at this
  obtain ⟨_, _, _, _, _, _, s, k, hs, hk, hkn, hseg, hpre, hpost⟩ := h
  refine ⟨s, k, hs, hk, hkn, fun t ht => hseg t ht _ (cyc_eq_rim hne d s t), fun hc => hpre _
    (by rw [cyc_eq_rim hne d, Nat.add_sub_assoc (by omega)]) hc, fun hc => hpost _
    (by rw [cyc_eq_rim hne d, Nat.add_assoc]) hc⟩
theorem disj_mod {n i j : ℕ} (hi : i < n) (hij : i + 2 ≤ j) (hji : j + 2 ≤ i + n) :
    j % n < n ∧ i ≠ j % n ∧ (i + 1) % n ≠ j % n ∧ i ≠ (j % n + 1) % n ∧
      (i + 1) % n ≠ (j % n + 1) % n := by
  have hn : 0 < n := by omega
  rcases Nat.lt_or_ge j n with hjn | hjn
  · rw [Nat.mod_eq_of_lt hjn]
    refine ⟨hjn, by omega, ?_, ?_, ?_⟩ <;> (try rw [succ_mod_eq' hi]) <;>
      (try rw [succ_mod_eq' hjn]) <;> split_ifs <;> omega
  · have hj' : j % n = j - n := by
      rw [show j = (j - n) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hj']
    have hjl : j - n < n := by omega
    refine ⟨hjl, by omega, ?_, ?_, ?_⟩ <;> (try rw [succ_mod_eq' hi]) <;>
      (try rw [succ_mod_eq' hjl]) <;> split_ifs <;> omega
theorem isOddWheel_mk {G : SimpleGraph V} {L : List V} {Y : Set V} (hL : IsHole G L)
    (h6 : 6 ≤ L.length) (hYn : Y.Nonempty) (hYc : IsConnectedSet Gᶜ Y) (hYd : ∀ x ∈ L, x ∉ Y)
    (d : V) (i j : ℕ) (hi : i < L.length) (hij : i + 2 ≤ j) (hji : j + 2 ≤ i + L.length)
    (hci : IsCompleteTo G (rim L d i) Y) (hci1 : IsCompleteTo G (rim L d (i + 1)) Y)
    (hcj : IsCompleteTo G (rim L d j) Y) (hcj1 : IsCompleteTo G (rim L d (j + 1)) Y)
    (s k : ℕ) (hk : Odd k) (hkn : k + 2 ≤ L.length)
    (hseg : ∀ t, t ≤ k → IsCompleteTo G (rim L d (s + t)) Y)
    (hpre : ¬ IsCompleteTo G (rim L d (s + L.length - 1)) Y)
    (hpost : ¬ IsCompleteTo G (rim L d (s + k + 1)) Y) : IsOddWheel G L Y := by
  have hne : L ≠ [] := by intro h'; simp [h'] at h6
  have hpos : 0 < L.length := by omega
  obtain ⟨hjl, d1, d2, d3, d4⟩ := disj_mod hi hij hji
  refine ⟨hL, h6, hYn, hYc, hYd, ⟨i, j % L.length, hi, hjl, d1, d2, d3, d4, ?_, ?_⟩,
    ⟨s % L.length, k, Nat.mod_lt _ hpos, hk, hkn, ?_, ?_, ?_⟩⟩
  · intro t ht x hx
    rw [cyc_eq_rim hne d] at hx; cases hx
    interval_cases t
    · simpa using hci
    · exact hci1
  · intro t ht x hx
    rw [cyc_eq_rim hne d, rim_add_mod] at hx; cases hx
    interval_cases t
    · simpa using hcj
    · exact hcj1
  · intro t ht x hx
    rw [cyc_eq_rim hne d, rim_add_mod] at hx; cases hx
    exact hseg t ht
  · intro x hx hc
    rw [cyc_eq_rim hne d, rim_add_mod] at hx; cases hx
    exact hpre (by rw [Nat.add_sub_assoc (by omega)]; exact hc)
  · intro x hx hc
    rw [cyc_eq_rim hne d, rim_add_mod] at hx; cases hx
    exact hpost (by rw [Nat.add_assoc]; exact hc)
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
section comb
variable {G : SimpleGraph V} {X : Finset V} {c : ℕ → V}
theorem ecnt_run (s t : ℕ) (hst : s ≤ t) (h : ∀ r, s ≤ r → r ≤ t → XC G X (c r)) :
    ecnt G X c s t = t - s := by
  unfold ecnt
  rw [Finset.sum_congr rfl (g := fun _ => 1)]
  · simp
  · intro r hr
    rw [Finset.mem_Ico] at hr
    rw [if_pos ⟨h r hr.1 (by omega), h (r + 1) (by omega) (by omega)⟩]
theorem per_mod {n : ℕ} (hper : ∀ t, c (t + n) = c t) (t : ℕ) : c (t % n) = c t := by
  conv_rhs => rw [← Nat.mod_add_div t n]
  induction t / n with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
theorem run_parity : ∀ (m a b : ℕ), b - a = m → a ≤ b → ¬ XC G X (c a) → ¬ XC G X (c b) →
    (∀ s t, a < s → s ≤ t → t < b → (∀ r, s ≤ r → r ≤ t → XC G X (c r)) →
      ¬ XC G X (c (s - 1)) → ¬ XC G X (c (t + 1)) → Even (t - s)) →
    Even (ecnt G X c a b) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a b hm hab ha hb H
    by_cases hex : ∃ r, a < r ∧ r < b ∧ XC G X (c r)
    · obtain ⟨s, ⟨hs1, hs2, hs3⟩, hmin⟩ : ∃ s, (a < s ∧ s < b ∧ XC G X (c s)) ∧
          ∀ r, a < r → r < s → ¬ XC G X (c r) :=
        ⟨Nat.find hex, Nat.find_spec hex, fun r h1 h2 hr => Nat.find_min hex h2 ⟨h1, by
          have := Nat.find_spec hex; omega, hr⟩⟩
      have hex2 : ∃ e, s < e ∧ ¬ XC G X (c e) := ⟨b, hs2, hb⟩
      obtain ⟨e, ⟨he1, he2⟩, hemin, heb⟩ : ∃ e, (s < e ∧ ¬ XC G X (c e)) ∧
          (∀ r, s < r → r < e → XC G X (c r)) ∧ e ≤ b :=
        ⟨Nat.find hex2, Nat.find_spec hex2, fun r h1 h2 => by
          by_contra hr; exact Nat.find_min hex2 h2 ⟨h1, hr⟩, Nat.find_min' hex2 ⟨hs2, hb⟩⟩
      obtain ⟨t, rfl⟩ : ∃ t, e = t + 1 := ⟨e - 1, by omega⟩
      have hrun : ∀ r, s ≤ r → r ≤ t → XC G X (c r) := by
        intro r h1 h2
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · subst h; exact hs3
        · exact hemin r h (by omega)
      have hev := H s t hs1 (by omega) (by omega) hrun
        (by
          rcases Nat.eq_or_lt_of_le (show a ≤ s - 1 by omega) with h | h
          · rw [← h]; exact ha
          · exact hmin _ h (by omega)) he2
      have e1 := ecnt_split G X c (show a ≤ s by omega) (show s ≤ t by omega)
      have e2 := ecnt_split G X c (show a ≤ t by omega) (show t ≤ t + 1 by omega)
      have e3 := ecnt_split G X c (show a ≤ t + 1 by omega) (show t + 1 ≤ b by omega)
      have z1 : ecnt G X c a s = 0 := by
        apply ecnt_zero; intro r h1 h2 hh
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · subst h; exact ha hh.1
        · exact hmin r h h2 hh.1
      have z2 : ecnt G X c t (t + 1) = 0 := by
        apply ecnt_zero; intro r h1 h2 hh
        have : r = t := by omega
        subst this; exact he2 hh.2
      have r1 := ecnt_run (G := G) (X := X) (c := c) s t (by omega) hrun
      have ih' := ih (b - (t + 1)) (by omega) (t + 1) b rfl (by omega) he2 hb
        (fun s' t' h1 h2 h3 h4 h5 h6 => H s' t' (by omega) h2 h3 h4 h5 h6)
      rw [e3, e2, e1, z1, z2, r1]
      rcases hev with ⟨x, hx⟩
      rcases ih' with ⟨y, hy⟩
      exact ⟨x + y, by omega⟩
    · push Not at hex
      have : ecnt G X c a b = 0 := by
        apply ecnt_zero; intro r h1 h2 hh
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · subst h; exact ha hh.1
        · exact hex r h h2 hh.1
      rw [this]; exact ⟨0, rfl⟩
end comb
section scan
variable {G : SimpleGraph V} {X Yf : Finset V} {c : ℕ → V} {v : V} {n : ℕ}
theorem prev_nb (hper : ∀ t, c (t + n) = c t) (hn : 0 < n) (hNb0 : ∃ x0, G.Adj v (c x0))
    (b : ℕ) (hb : n ≤ b) :
    ∃ p, p ≤ b ∧ b < p + n ∧ G.Adj v (c p) ∧ ∀ r, p < r → r ≤ b → ¬ G.Adj v (c r) := by
  classical
  obtain ⟨x0, hx0⟩ := hNb0
  have hex : ∃ j, j < n ∧ G.Adj v (c (b - j)) := by
    refine ⟨(b + n - x0 % n) % n, Nat.mod_lt _ hn, ?_⟩
    have hx := Nat.mod_lt x0 hn
    have hjl := Nat.mod_lt (b + n - x0 % n) hn
    have : (b - (b + n - x0 % n) % n) % n = x0 % n := by
      have h1 : (b - (b + n - x0 % n) % n) + (b + n - x0 % n) % n = b := by omega
      have h2 := Nat.mod_add_div (b + n - x0 % n) n
      have key : ((b - (b + n - x0 % n) % n : ℕ) : ZMod n) = ((x0 % n : ℕ) : ZMod n) := by
        have e1 : ((b - (b + n - x0 % n) % n : ℕ) : ZMod n) =
            (b : ZMod n) - (((b + n - x0 % n) % n : ℕ) : ZMod n) := by
          rw [Nat.cast_sub (by omega)]
        rw [e1, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]
        ring
      rw [ZMod.natCast_eq_natCast_iff'] at key
      rw [key, Nat.mod_mod]
    rw [← per_mod hper, this, per_mod hper]; exact hx0
  refine ⟨b - Nat.find hex, by omega, ?_, (Nat.find_spec hex).2, ?_⟩
  · have := (Nat.find_spec hex).1; omega
  · intro r h1 h2 hr
    have := Nat.find_min hex (show b - r < Nat.find hex by omega)
    exact this ⟨by have := (Nat.find_spec hex).1; omega, by rw [show b - (b - r) = r by omega]; exact hr⟩
theorem next_nb (hnext : ∀ p, G.Adj v (c p) → ∃ r, p < r ∧ r + 2 ≤ p + n ∧ G.Adj v (c r))
    (p : ℕ) (hp : G.Adj v (c p)) :
    ∃ q, p < q ∧ q + 2 ≤ p + n ∧ G.Adj v (c q) ∧ ∀ r, p < r → r < q → ¬ G.Adj v (c r) := by
  classical
  obtain ⟨r0, h1, h2, h3⟩ := hnext p hp
  have hex : ∃ j, G.Adj v (c (p + 1 + j)) := ⟨r0 - p - 1, by rw [show p + 1 + (r0 - p - 1) = r0 by omega]; exact h3⟩
  have hle : Nat.find hex ≤ r0 - p - 1 :=
    Nat.find_min' hex (by rw [show p + 1 + (r0 - p - 1) = r0 by omega]; exact h3)
  refine ⟨p + 1 + Nat.find hex, by omega, by omega, Nat.find_spec hex, ?_⟩
  intro r hr1 hr2 hr
  exact Nat.find_min hex (show r - p - 1 < Nat.find hex by omega)
    (by rw [show p + 1 + (r - p - 1) = r by omega]; exact hr)
theorem scan (hper : ∀ t, c (t + n) = c t) (hn : 0 < n)
    (hXc : ∀ r, XC G X (c r) ↔ XC G Yf (c r) ∧ G.Adj v (c r))
    (hNb0 : ∃ x0, G.Adj v (c x0))
    (hnext : ∀ p, G.Adj v (c p) → ∃ r, p < r ∧ r + 2 ≤ p + n ∧ G.Adj v (c r))
    (hA : ∀ p q s t, p ≤ s → s ≤ t → t ≤ q → p + 2 ≤ q → q + 2 ≤ p + n → G.Adj v (c p) →
      G.Adj v (c q) → (∀ r, p < r → r < q → ¬ G.Adj v (c r)) →
      (∀ r, s ≤ r → r ≤ t → XC G Yf (c r)) → (s = p ∨ ¬ XC G Yf (c (s - 1))) →
      (t = q ∨ ¬ XC G Yf (c (t + 1))) → Even (t - s))
    (a k : ℕ) (han : n ≤ a) (hS : ∀ r, a ≤ r → r ≤ a + k → XC G Yf (c r))
    (hpre : ¬ XC G Yf (c (a - 1))) (hpost : ¬ XC G Yf (c (a + k + 1))) :
    ecnt G X c a (a + k) % 2 = k % 2 := by
  classical
  suffices H : ∀ m b, a + k - b = m → a ≤ b → b ≤ a + k → (b = a ∨ G.Adj v (c b)) →
      ecnt G X c b (a + k) % 2 = (a + k - b) % 2 by
    have := H k a (by omega) le_rfl (by omega) (Or.inl rfl)
    rwa [show a + k - a = k by omega] at this
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro b hm hab hbk hbn
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · have : b = a + k := by omega
      subst this; simp [ecnt]
    obtain ⟨p, hpb, hbp, hpN, hpmax⟩ : ∃ p, p ≤ b ∧ b < p + n ∧ G.Adj v (c p) ∧
        ∀ r, p < r → r ≤ b → ¬ G.Adj v (c r) := by
      by_cases hNb : G.Adj v (c b)
      · exact ⟨b, le_rfl, by omega, hNb, fun r h1 h2 => absurd h2 (by omega)⟩
      · exact prev_nb hper hn hNb0 b (by omega)
    obtain ⟨q, hpq, hqn, hqN, hqmin⟩ := next_nb hnext p hpN
    have hpre' : b = p ∨ ¬ XC G Yf (c (b - 1)) := by
      rcases hbn with h | h
      · subst h; exact Or.inr hpre
      · left; by_contra hne; exact hpmax b (by omega) le_rfl h
    by_cases hqk : q ≤ a + k
    · 
      have hbq : b < q := by
        by_contra hh
        exact hpmax q hpq (by omega) hqN
      by_cases hedge : q = b + 1 ∧ G.Adj v (c b)
      · obtain ⟨rfl, hNb⟩ := hedge
        have h1 : ecnt G X c b (b + 1) = 1 :=
          ecnt_one G X c ⟨(hXc b).mpr ⟨hS b hab (by omega), hNb⟩,
            (hXc (b + 1)).mpr ⟨hS (b + 1) (by omega) hqk, hqN⟩⟩
        have ih' := ih (a + k - (b + 1)) (by omega) (b + 1) rfl (by omega) hqk (Or.inr hqN)
        rw [ecnt_split G X c (show b ≤ b + 1 by omega) hqk, h1]
        omega
      · have hp2 : p + 2 ≤ q := by
          by_contra hh
          have hq1 : q = p + 1 := by omega
          have hbp' : b = p := by omega
          subst hbp'
          exact hedge ⟨hq1, hpN⟩
        have hev := hA p q b q hpb hbq.le le_rfl hp2 hqn hpN hqN hqmin
          (fun r h1 h2 => hS r (by omega) (by omega)) hpre' (Or.inl rfl)
        have z : ecnt G X c b q = 0 := by
          apply ecnt_zero; intro r h1 h2 hh
          have hN1 := ((hXc (r + 1)).mp hh.2).2
          have hN0 := ((hXc r).mp hh.1).2
          by_cases hr : r + 1 < q
          · exact hqmin (r + 1) (by omega) hr hN1
          · have : r + 1 = q := by omega
            by_cases hrb : r = b
            · subst hrb; exact hedge ⟨this.symm, hN0⟩
            · exact (hqmin r (by omega) (by omega)) hN0
        have ih' := ih (a + k - q) (by omega) q rfl (by omega) hqk (Or.inr hqN)
        rw [ecnt_split G X c hbq.le hqk, z]
        rcases hev with ⟨x, hx⟩
        omega
    · 
      have hp2 : p + 2 ≤ q := by omega
      have hev := hA p q b (a + k) hpb hbk (by omega) hp2 hqn hpN hqN hqmin
        (fun r h1 h2 => hS r (by omega) h2) hpre' (Or.inr hpost)
      have z : ecnt G X c b (a + k) = 0 := by
        apply ecnt_zero; intro r h1 h2 hh
        have hN1 := ((hXc (r + 1)).mp hh.2).2
        exact hqmin (r + 1) (by omega) (by omega) hN1
      rw [z]
      rcases hev with ⟨x, hx⟩
      omega
end scan
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem rim_range_map (h : ℕ → V) (m : ℕ) (d : V) (t : ℕ) (hm : 0 < m) :
    rim ((List.range m).map h) d t = h (t % m) := by
  unfold rim
  simp only [List.length_map, List.length_range]
  rw [List.getD_eq_getElem _ _ (by simp; exact Nat.mod_lt _ hm)]
  simp
theorem getElem?_range_map (h : ℕ → V) (m i : ℕ) (x : V)
    (hx : ((List.range m).map h)[i]? = some x) : i < m ∧ h i = x := by
  rw [List.getElem?_map] at hx
  by_cases hi : i < m
  · rw [List.getElem?_range hi] at hx
    simp at hx; exact ⟨hi, hx⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at hx; simp at hx
theorem getElem?_range_map_of_lt (h : ℕ → V) (m i : ℕ) (hi : i < m) :
    ((List.range m).map h)[i]? = some (h i) := by
  rw [List.getElem?_map, List.getElem?_range hi]; rfl
theorem sub_mod_eq {n p q : ℕ} (hpq : p ≤ q) (hq : q < p + n) :
    (q % n + n - p % n) % n = q - p := by
  have hn : 0 < n := by omega
  have h1 : (((q % n + n - p % n : ℕ)) : ZMod n) = ((q - p : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by have := Nat.mod_lt p hn; omega), Nat.cast_sub hpq, Nat.cast_add,
      ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_self]
    ring
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rw [h1, Nat.mod_eq_of_lt (by omega)]
theorem ecnt_congr {G : SimpleGraph V} {X : Finset V} {f g : ℕ → V} {a b : ℕ}
    (h : ∀ r, a ≤ r → r ≤ b → f r = g r) : ecnt G X f a b = ecnt G X g a b := by
  unfold ecnt
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_Ico] at hr
  rw [h r hr.1 (by omega), h (r + 1) (by omega) (by omega)]
theorem rot_idx {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (hc : RimHole G c n) (s t : ℕ) :
    (t + n - s % n) % n < n ∧ c (s + (t + n - s % n) % n) = c t := by
  have hn : 0 < n := by have := hc.four; omega
  refine ⟨Nat.mod_lt _ hn, ?_⟩
  rw [← hc.mod (s + _), ← hc.mod t]
  congr 1
  have : (((s + (t + n - s % n) % n : ℕ)) : ZMod n) = (t : ZMod n) := by
    rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub (by have := Nat.mod_lt s hn; omega),
      Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_self]
    ring
  rwa [ZMod.natCast_eq_natCast_iff'] at this
section wheelpot
variable {G : SimpleGraph V} [Fintype V] {cl : List V} {Y : Set V}
theorem pot_mod (hG : IsBerge G) (hW : IsWheel G cl Y) (d : V) (t : ℕ) :
    ecnt G (yf Y) (rim cl d) 0 t % 2 = ecnt G (yf Y) (rim cl d) 0 (t % cl.length) % 2 := by
  conv_lhs => rw [← Nat.mod_add_div t cl.length]
  induction t / cl.length with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    have := ecnt_split G (yf Y) (rim cl d) (Nat.zero_le (t % cl.length + cl.length * k))
      (show t % cl.length + cl.length * k ≤ t % cl.length + cl.length * k + cl.length by omega)
    have h2 := wh_total_even hG hW d (t % cl.length + cl.length * k)
    omega
theorem swp_iff' [DecidableEq V] (hG : IsBerge G) (hW : IsWheel G cl Y) (d : V) (x y : ℕ) :
    SameWheelParity G cl Y (rim cl d x) (rim cl d y) ↔
      ecnt G (yf Y) (rim cl d) 0 x % 2 = ecnt G (yf Y) (rim cl d) 0 y % 2 := by
  have hpos : 0 < cl.length := by have := hW.2.1; omega
  rw [← rim_mod cl d x, ← rim_mod cl d y, wh_swp_iff hG hW d (Nat.mod_lt _ hpos)
    (Nat.mod_lt _ hpos), ← pot_mod hG hW d, ← pot_mod hG hW d]
theorem swp_iff_arc [DecidableEq V] (hG : IsBerge G) (hW : IsWheel G cl Y) (d : V) {x y : ℕ}
    (hxy : x ≤ y) :
    SameWheelParity G cl Y (rim cl d x) (rim cl d y) ↔
      ecnt G (yf Y) (rim cl d) x y % 2 = 0 := by
  rw [swp_iff' hG hW d, ecnt_split G (yf Y) (rim cl d) (Nat.zero_le x) hxy]
  omega
end wheelpot
theorem hnext_of {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (hc : RimHole G c n) {v : V}
    {x y : ℕ} (hvx : G.Adj v (c x)) (hvy : G.Adj v (c y)) (hxy : c x ≠ c y)
    (hn : ¬ G.Adj (c x) (c y)) :
    ∀ p, G.Adj v (c p) → ∃ r, p < r ∧ r + 2 ≤ p + n ∧ G.Adj v (c r) := by
  intro p hp
  have hn4 := hc.four
  obtain ⟨hx1, hx2⟩ := rot_idx hc p x
  obtain ⟨hy1, hy2⟩ := rot_idx hc p y
  set dx := (x + n - p % n) % n
  set dy := (y + n - p % n) % n
  by_cases h1 : 1 ≤ dx ∧ dx + 2 ≤ n
  · exact ⟨p + dx, by omega, by omega, by rw [hx2]; exact hvx⟩
  by_cases h2 : 1 ≤ dy ∧ dy + 2 ≤ n
  · exact ⟨p + dy, by omega, by omega, by rw [hy2]; exact hvy⟩
  exfalso
  have hne : dx ≠ dy := fun h => hxy (by rw [← hx2, ← hy2, h])
  have hadj := (hc.adj_win p hx1 hy1)
  rw [hx2, hy2] at hadj
  exact hn (hadj.mpr (by omega))
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem k1_fin [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : F6 G)
    (c : ℕ → V) (n : ℕ) (hn : 6 ≤ n) (hper : ∀ t, c (t + n) = c t)
    (hinj : ∀ a b, c a = c b → a % n = b % n)
    (hadj : ∀ a b, G.Adj (c a) (c b) ↔ ((a + 1) % n = b % n ∨ (b + 1) % n = a % n))
    (Y : Set V) (hYne : Y.Nonempty) (hYc : IsConnectedSet Gᶜ Y) (hYC : ∀ t, c t ∉ Y)
    (v : V) (hvC : ∀ t, c t ≠ v) (hvY : v ∉ Y) (hvc : ¬ IsCompleteTo G v Y)
    (d i : ℕ) (hd2 : 2 ≤ d) (hdn : d + 2 ≤ n) (hv0 : G.Adj v (c 0)) (hvd : G.Adj v (c d))
    (hvint : ∀ t, 0 < t → t < d → ¬ G.Adj v (c t))
    (hid : i + 1 < d) (hie : Even i)
    (hYP : ∀ t, t ≤ d → (IsCompleteTo G (c t) Y ↔ t = i ∨ t = i + 1))
    (hfar : ∃ t, d + 2 ≤ t ∧ t + 2 ≤ n ∧ IsCompleteTo G (c t) Y)
    (hmin : ∀ y ∈ Y, (∀ t, t ≤ d → (G.Adj y (c t) ↔ t = i ∨ t = i + 1)) → ¬ G.Adj y v →
      Y = {y}) : False := by
  by_cases h1 : ∃ t, d + 2 ≤ t ∧ t + 2 ≤ n ∧ G.Adj v (c t)
  · exact crst_16_1_c1_far G hG c n hn hper hinj hadj Y hYne hYc hYC v hvC hvY hvc d i hd2 hdn
      hv0 hvd hvint hid hie hYP hfar hmin h1
  push Not at h1
  by_cases h2 : G.Adj v (c (d + 1))
  · exact crst_16_1_c1_four G hG c n hn hper hinj hadj Y hYne hYc hYC v hvC hvY hvc d i hd2 hdn
      hv0 hvd hvint hid hie hYP hfar hmin (fun t ht1 ht2 => h1 t ht1 ht2) h2
  · refine crst_16_1_c1_two G hG c n hn hper hinj hadj Y hYne hYc hYC v hvC hvY hvc d i hd2 hdn
      hv0 hvd hvint hid hie hYP hfar hmin (fun t ht1 ht2 => ?_)
    rcases Nat.lt_or_ge t (d + 2) with h | h
    · obtain rfl : t = d + 1 := by omega
      exact h2
    · exact h1 t h ht2
theorem k1_par [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : F6 G)
    (c : ℕ → V) (n : ℕ) (hn : 6 ≤ n) (hc : RimHole G c n)
    (Y : Set V) (hYne : Y.Nonempty) (hYc : IsConnectedSet Gᶜ Y) (hYC : ∀ t, c t ∉ Y)
    (v : V) (hvC : ∀ t, c t ≠ v) (hvY : v ∉ Y) (hvc : ¬ IsCompleteTo G v Y)
    (d i : ℕ) (hd2 : 2 ≤ d) (hdn : d + 2 ≤ n) (hv0 : G.Adj v (c 0)) (hvd : G.Adj v (c d))
    (hvint : ∀ t, 0 < t → t < d → ¬ G.Adj v (c t))
    (hid : i + 1 ≤ d) (hde : d % 2 = 0)
    (hYP : ∀ t, t ≤ d → (IsCompleteTo G (c t) Y ↔ t = i ∨ t = i + 1))
    (hfar : ∃ t, d + 2 ≤ t ∧ t + 2 ≤ n ∧ IsCompleteTo G (c t) Y)
    (hmin : ∀ y ∈ Y, (∀ t, t ≤ d → (G.Adj y (c t) ↔ t = i ∨ t = i + 1)) → ¬ G.Adj y v →
      Y = {y}) : False := by
  rcases Nat.even_or_odd i with hie | hio
  · have hi2 : i % 2 = 0 := Nat.even_iff.mp hie
    exact k1_fin G hG c n hn hc.per hc.inj hc.adj Y hYne hYc hYC v hvC hvY hvc d i hd2 hdn hv0
      hvd hvint (by omega) hie hYP hfar hmin
  · have hi2 : i % 2 = 1 := Nat.odd_iff.mp hio
    have hc' := hc.refl d
    have hr : ∀ t, t ≤ d → c (d + (n - t % n)) = c (d - t) := by
      intro t ht
      rw [Nat.mod_eq_of_lt (by omega), show d + (n - t) = (d - t) + n by omega, hc.per]
    refine k1_fin G hG (fun t => c (d + (n - t % n))) n hn hc'.per hc'.inj hc'.adj Y hYne hYc
      (fun t => hYC _) v (fun t => hvC _) hvY hvc d (d - 1 - i) hd2 hdn ?_ ?_ ?_ (by omega)
      (Nat.even_iff.mpr (by omega)) ?_ ?_ ?_
    · show G.Adj v (c (d + (n - 0 % n)))
      rw [hr 0 (by omega), Nat.sub_zero]; exact hvd
    · show G.Adj v (c (d + (n - d % n)))
      rw [hr d le_rfl, Nat.sub_self]; exact hv0
    · intro t h0 h1
      show ¬ G.Adj v (c (d + (n - t % n)))
      rw [hr t (by omega)]; exact hvint _ (by omega) (by omega)
    · intro t ht
      show IsCompleteTo G (c (d + (n - t % n))) Y ↔ _
      rw [hr t ht, hYP _ (by omega)]
      omega
    · obtain ⟨t, h1, h2, h3⟩ := hfar
      refine ⟨d + n - t, by omega, by omega, ?_⟩
      show IsCompleteTo G (c (d + (n - (d + n - t) % n))) Y
      rw [Nat.mod_eq_of_lt (by omega), show d + (n - (d + n - t)) = t by omega]
      exact h3
    · intro y hy hyP hyv
      apply hmin y hy _ hyv
      intro t ht
      have := hyP (d - t) (by omega)
      rw [hr (d - t) (by omega), show d - (d - t) = t by omega] at this
      rw [this]
      omega
theorem succ_mod_iff' {m a b : ℕ} (hm : 0 < m) :
    (a + 1) % m = b % m ↔ (a % m + 1 = b % m ∨ (a % m + 1 = m ∧ b % m = 0)) := by
  rw [← Nat.mod_add_mod a m 1]
  have ha := Nat.mod_lt a hm
  have hb := Nat.mod_lt b hm
  rw [succ_mod_eq' ha]
  split_ifs <;> omega
theorem hole_close {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (hc : RimHole G c n) {v : V}
    (hvC : ∀ t, c t ≠ v) {d : ℕ} (hd2 : 2 ≤ d) (hdn : d + 2 ≤ n)
    (hva : ∀ t, t ≤ d → (G.Adj v (c t) ↔ t = 0 ∨ t = d)) :
    RimHole G (fun t => if t % (d + 2) ≤ d then c (t % (d + 2)) else v) (d + 2) := by
  have hm : 0 < d + 2 := by omega
  have key : ∀ x y, x < d + 2 → y < d + 2 →
      (G.Adj (if x ≤ d then c x else v) (if y ≤ d then c y else v) ↔
        (x + 1 = y ∨ y + 1 = x ∨ (x + 1 = d + 2 ∧ y = 0) ∨ (y + 1 = d + 2 ∧ x = 0))) := by
    intro x y hx hy
    split_ifs with h1 h2 h2
    · rw [hc.adj_lt (by omega) (by omega)]; omega
    · rw [G.adj_comm, hva x h1]; omega
    · rw [hva y h2]; omega
    · simp only [SimpleGraph.irrefl, false_iff]; omega
  refine ⟨by omega, fun t => by simp only [Nat.add_mod_right], fun a b hab => ?_, fun a b => ?_⟩
  · have ha := Nat.mod_lt a hm
    have hb := Nat.mod_lt b hm
    split_ifs at hab with h1 h2 h2
    · exact hc.inj_lt (by omega) (by omega) hab
    · exact absurd hab (hvC _)
    · exact absurd hab.symm (hvC _)
    · omega
  · show G.Adj (if a % (d + 2) ≤ d then c (a % (d + 2)) else v)
      (if b % (d + 2) ≤ d then c (b % (d + 2)) else v) ↔ _
    have ha := Nat.mod_lt a hm
    have hb := Nat.mod_lt b hm
    rw [key _ _ ha hb, succ_mod_iff' hm, succ_mod_iff' hm]
    generalize a % (d + 2) = x at ha ⊢
    generalize b % (d + 2) = y at hb ⊢
    omega
theorem two_only {G : SimpleGraph V} (hB : IsBerge G) {X : Finset V} (hX : AC G X)
    {h : ℕ → V} {m : ℕ} (hh : RimHole G h m) (hhX : ∀ t, h t ∉ X)
    (hodd : ecnt G X h 0 m % 2 = 1) {s E : ℕ} (hs : XC G X (h s)) (hs1 : XC G X (h (s + 1)))
    (hE1 : s + 2 ≤ E) (hE2 : E + 1 ≤ s + m) (hE : XC G X (h E)) : False := by
  have hev : Even m := hh.ihole.even hB.1
  have hm4 := hh.four
  have e1 := h23 hB hX hh hhX (E - (s + 1)) (s + 1) (by omega) hs1
    (by rw [show s + 1 + (E - (s + 1)) = E by omega]; exact hE)
    ⟨m - 1, by omega, by omega, by rw [show s + 1 + (m - 1) = s + m by omega, hh.per]; exact hs⟩
  have e2 := h23 hB hX hh hhX (s + m - E) E (by omega) hE
    (by rw [show E + (s + m - E) = s + m by omega, hh.per]; exact hs)
    ⟨s + m + 1 - E, by omega, by omega,
      by rw [show E + (s + m + 1 - E) = (s + 1) + m by omega, hh.per]; exact hs1⟩
  rw [show s + 1 + (E - (s + 1)) = E by omega] at e1
  rw [show E + (s + m - E) = s + m by omega] at e2
  have e0 := ecnt_one G X h ⟨hs, hs1⟩
  have hf := ecnt_full (G := G) (X := X) hh.per s
  have sp1 := ecnt_split G X h (show s ≤ s + 1 by omega) (show s + 1 ≤ E by omega)
  have sp2 := ecnt_split G X h (show s ≤ E by omega) (show E ≤ s + m by omega)
  obtain ⟨k, hk⟩ := hev
  omega
theorem coe_yf [Fintype V] (Y : Set V) : ((yf Y : Finset V) : Set V) = Y := by
  ext x; simp
theorem yf_coe [Fintype V] (Z : Finset V) : yf (Z : Set V) = Z := by
  ext x; simp
theorem conn_single (H : SimpleGraph V) (y : V) : IsConnectedSet H (({y} : Finset V) : Set V) := by
  intro p hp q hq
  have hp' : p = y := by simpa using hp
  have hq' : q = y := by simpa using hq
  subst hp'
  subst hq'
  exact SimpleGraph.Reachable.refl _
theorem wheel_four' [Fintype V] {G : SimpleGraph V} {cl : List V} {Y : Set V} (hW : IsWheel G cl Y) (d : V) :
    ∃ i j, i < cl.length ∧ j < cl.length ∧
      IsCompleteTo G (rim cl d i) Y ∧ IsCompleteTo G (rim cl d (i + 1)) Y ∧
      IsCompleteTo G (rim cl d j) Y ∧ IsCompleteTo G (rim cl d (j + 1)) Y ∧
      rim cl d i ≠ rim cl d j ∧ rim cl d i ≠ rim cl d (j + 1) ∧ rim cl d (i + 1) ≠ rim cl d j ∧
      rim cl d (i + 1) ≠ rim cl d (j + 1) ∧ rim cl d i ≠ rim cl d (i + 1) ∧
      rim cl d j ≠ rim cl d (j + 1) ∧ ¬ G.Adj (rim cl d i) (rim cl d j) := by
  have hc := wh_rimHole hW d
  have hne := wh_ne_nil hW
  obtain ⟨_, h6, _, _, _, i, j, hi, hj, d1, d2, d3, hri, hrj⟩ := hW
  rw [rec_iff hne d] at hri hrj
  have hn := h6
  have m1 : ∀ a b, rim cl d a = rim cl d b → a % cl.length = b % cl.length := hc.inj
  refine ⟨i, j, hi, hj, hri.1, hri.2, hrj.1, hrj.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := m1 _ _ h; rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this; exact d1 this
  · intro h; have := m1 _ _ h; rw [Nat.mod_eq_of_lt hi] at this; exact d3 this
  · intro h; have := m1 _ _ h; rw [Nat.mod_eq_of_lt hj] at this; exact d2 this
  · intro h; have := m1 _ _ h
    rw [succ_mod_eq' hi, succ_mod_eq' hj] at this
    split_ifs at this <;> omega
  · intro h; have := m1 _ _ h
    rw [Nat.mod_eq_of_lt hi, succ_mod_eq' hi] at this
    split_ifs at this <;> omega
  · intro h; have := m1 _ _ h
    rw [Nat.mod_eq_of_lt hj, succ_mod_eq' hj] at this
    split_ifs at this <;> omega
  · rw [hc.adj, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]; omega
theorem claim1_core [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F6 G) (cl : List V) (Y : Set V) (hW : IsWheel G cl Y) (v : V) (hvC : v ∉ cl)
    (hvY : v ∉ Y) (hvc : ¬ IsCompleteTo G v Y) (a d : ℕ) (hd1 : 1 ≤ d) (hd : d + 2 ≤ cl.length)
    (u w : V) (hu : cyc cl a 0 = some u) (hw : cyc cl a d = some w) (hvu : G.Adj v u)
    (hvw : G.Adj v w) (hopp : ¬ SameWheelParity G cl Y u w) :
    d = 1 ∨ ∃ t, 0 < t ∧ t < d ∧ ∃ x, cyc cl a t = some x ∧ G.Adj v x := by
  classical
  have hB : IsBerge G := hG.1.1.1
  have hne := wh_ne_nil hW
  have hn6 : 6 ≤ cl.length := hW.2.1
  have hYd := hW.2.2.2.2.1
  rw [cyc_eq_rim hne u, Nat.add_zero] at hu
  rw [cyc_eq_rim hne u] at hw
  have hu' : rim cl u a = u := Option.some_inj.mp hu
  have hw' : rim cl u (a + d) = w := Option.some_inj.mp hw
  rw [← hu', ← hw'] at hopp
  have hc0 := wh_rimHole hW u
  have hc : RimHole G (fun t => rim cl u (a + t)) cl.length := hc0.shift a
  have hodd : ecnt G (yf Y) (fun t => rim cl u (a + t)) 0 d % 2 = 1 := by
    have h1 := (swp_iff_arc hB hW u (show a ≤ a + d by omega)).not.mp hopp
    have h2 := ecnt_shift G (yf Y) (rim cl u) a 0 d
    rw [Nat.add_zero] at h2
    omega
  by_contra hcon
  push Not at hcon
  obtain ⟨hd1', hint⟩ := hcon
  have hd2 : 2 ≤ d := by omega
  have hvint : ∀ t, 0 < t → t < d → ¬ G.Adj v (rim cl u (a + t)) := fun t h0 h1 =>
    hint t h0 h1 _ (cyc_eq_rim hne u a t)
  have hvC' : ∀ t, rim cl u (a + t) ≠ v := fun t e => hvC (e ▸ rim_mem hne u _)
  have hYC' : ∀ t, rim cl u (a + t) ∉ Y := fun t => hYd _ (rim_mem hne u _)
  have hv0 : G.Adj v (rim cl u (a + 0)) := by rw [Nat.add_zero, hu']; exact hvu
  have hvd : G.Adj v (rim cl u (a + d)) := by rw [hw']; exact hvw
  let Good : Finset V → Prop := fun Z => Z ⊆ yf Y ∧ ((Z : Set V)).Nonempty ∧
    IsConnectedSet Gᶜ (Z : Set V) ∧ ¬ IsCompleteTo G v (Z : Set V) ∧
    ecnt G Z (fun t => rim cl u (a + t)) 0 d % 2 = 1
  have hgY : Good (yf Y) := by
    refine ⟨subset_refl _, ?_, ?_, ?_, hodd⟩ <;> rw [coe_yf]
    · exact hW.2.2.1
    · exact hW.2.2.2.1
    · exact hvc
  have hex : ∃ k, ∃ Z, Z.card = k ∧ Good Z := ⟨_, _, rfl, hgY⟩
  obtain ⟨Z, hZk, hZY, hZne, hZc, hvZ, hZodd⟩ := Nat.find_spec hex
  have hZmin : ∀ Z', Good Z' → Nat.find hex ≤ Z'.card := fun Z' h => Nat.find_min' hex ⟨Z', rfl, h⟩
  have hAC : AC G Z := by have := ac_of_conn hZne hZc; rwa [yf_coe] at this
  have hZX : ∀ t, rim cl u (a + t) ∉ Z := fun t h => hYC' t (mem_yf.mp (hZY h))
  have hvZ' : v ∉ Z := fun h => hvY (mem_yf.mp (hZY h))
  have hxc : ∀ x, x ∉ Z → (XC G Z x ↔ IsCompleteTo G x (Z : Set V)) := by
    intro x hx; unfold XC IsCompleteTo; simp [hx]
  have hva : ∀ t, t ≤ d → (G.Adj v (rim cl u (a + t)) ↔ t = 0 ∨ t = d) := by
    intro t ht
    constructor
    · intro hadj; by_contra hh; exact hvint t (by omega) (by omega) hadj
    · rintro (rfl | rfl)
      · exact hv0
      · exact hvd
  have hHr := hole_close hc hvC' hd2 hd hva
  set hH : ℕ → V := fun t => if t % (d + 2) ≤ d then rim cl u (a + t % (d + 2)) else v with hHdef
  have hHX : ∀ t, hH t ∉ Z := by
    intro t; simp only [hHdef]; split_ifs
    · exact hZX _
    · exact hvZ'
  have hHeq : ∀ t, t ≤ d → hH t = rim cl u (a + t) := by
    intro t ht; simp only [hHdef]; rw [Nat.mod_eq_of_lt (by omega), if_pos ht]
  have hHd1 : hH (d + 1) = v := by
    simp only [hHdef]; rw [Nat.mod_eq_of_lt (by omega), if_neg (by omega)]
  have hvXC : ¬ XC G Z v := fun h => hvZ ((hxc v hvZ').mp h)
  have hHodd : ecnt G Z hH 0 (d + 2) % 2 = 1 := by
    rw [ecnt_split G Z hH (Nat.zero_le d) (show d ≤ d + 2 by omega),
      ecnt_congr (g := fun t => rim cl u (a + t)) (fun r _ hr => hHeq r hr),
      ecnt_zero G Z hH (i := d) (j := d + 2) ?_]
    · simpa using hZodd
    · intro t h1 h2 hh
      rcases (show t = d ∨ t = d + 1 by omega) with rfl | rfl
      · rw [hHd1] at hh; exact hvXC hh.2
      · rw [hHd1] at hh; exact hvXC hh.1
  obtain ⟨s, -, hsd, hs, hs1⟩ := ecnt_pos G Z _ hZodd
  have hde : d % 2 = 0 := by
    have := hHr.ihole.even hB.1
    rw [Nat.even_iff] at this; omega
  have hsH : XC G Z (hH s) := by rw [hHeq s (by omega)]; exact hs
  have hs1H : XC G Z (hH (s + 1)) := by rw [hHeq (s + 1) (by omega)]; exact hs1
  have hPs : ∀ t, t ≤ d → XC G Z (rim cl u (a + t)) → t = s ∨ t = s + 1 := by
    intro t ht hxt
    by_contra hne'
    rcases Nat.lt_or_ge t s with hlt | hge
    · exact two_only hB hAC hHr hHX hHodd hsH hs1H (E := t + (d + 2)) (by omega) (by omega)
        (by rw [hHr.per, hHeq t ht]; exact hxt)
    · exact two_only hB hAC hHr hHX hHodd hsH hs1H (E := t) (by omega) (by omega)
        (by rw [hHeq t ht]; exact hxt)
  have hYP : ∀ t, t ≤ d → (IsCompleteTo G (rim cl u (a + t)) (Z : Set V) ↔ t = s ∨ t = s + 1) := by
    intro t ht
    rw [← hxc _ (hZX t)]
    constructor
    · exact hPs t ht
    · rintro (rfl | rfl)
      · exact hs
      · exact hs1
  have hYZ : ∀ x, IsCompleteTo G x Y → IsCompleteTo G x (Z : Set V) :=
    fun x hx z hz => hx z (mem_yf.mp (hZY (Finset.mem_coe.mp hz)))
  have hnev : cl.length % 2 = 0 := by
    have := hc.ihole.even hB.1
    rw [Nat.even_iff] at this; exact this
  have hfar : ∃ t, d + 2 ≤ t ∧ t + 2 ≤ cl.length ∧
      IsCompleteTo G (rim cl u (a + t)) (Z : Set V) := by
    by_contra hnf
    push Not at hnf
    have mem : ∀ p, p < cl.length → IsCompleteTo G (rim cl u (a + p)) (Z : Set V) →
        p = s ∨ p = s + 1 ∨ p = d + 1 ∨ p = cl.length - 1 := by
      intro p hp hcp
      by_cases h1 : p ≤ d
      · have := (hYP p h1).mp hcp; omega
      · by_cases h2 : p = d + 1
        · omega
        · by_cases h3 : p = cl.length - 1
          · omega
          · exact absurd hcp (hnf p (by omega) (by omega))
    obtain ⟨i0, j0, hi0, hj0, c1, c2, c3, c4, n1, n2, n3, n4, n5, n6, -⟩ := wheel_four' hW u
    obtain ⟨p1l, p1e⟩ := rot_idx hc0 a i0
    obtain ⟨p2l, p2e⟩ := rot_idx hc0 a (i0 + 1)
    obtain ⟨p3l, p3e⟩ := rot_idx hc0 a j0
    obtain ⟨p4l, p4e⟩ := rot_idx hc0 a (j0 + 1)
    generalize (i0 + cl.length - a % cl.length) % cl.length = p1 at p1l p1e
    generalize (i0 + 1 + cl.length - a % cl.length) % cl.length = p2 at p2l p2e
    generalize (j0 + cl.length - a % cl.length) % cl.length = p3 at p3l p3e
    generalize (j0 + 1 + cl.length - a % cl.length) % cl.length = p4 at p4l p4e
    have m1 := mem p1 p1l (by rw [p1e]; exact hYZ _ c1)
    have m2 := mem p2 p2l (by rw [p2e]; exact hYZ _ c2)
    have m3 := mem p3 p3l (by rw [p3e]; exact hYZ _ c3)
    have m4 := mem p4 p4l (by rw [p4e]; exact hYZ _ c4)
    have d13 : p1 ≠ p3 := fun e => n1 (by rw [← p1e, ← p3e, e])
    have d14 : p1 ≠ p4 := fun e => n2 (by rw [← p1e, ← p4e, e])
    have d23 : p2 ≠ p3 := fun e => n3 (by rw [← p2e, ← p3e, e])
    have d24 : p2 ≠ p4 := fun e => n4 (by rw [← p2e, ← p4e, e])
    have d12 : p1 ≠ p2 := fun e => n5 (by rw [← p1e, ← p2e, e])
    have d34 : p3 ≠ p4 := fun e => n6 (by rw [← p3e, ← p4e, e])
    have a12 : G.Adj (rim cl u (a + p1)) (rim cl u (a + p2)) := by
      rw [p1e, p2e, hc0.adj]; left; rfl
    have a34 : G.Adj (rim cl u (a + p3)) (rim cl u (a + p4)) := by
      rw [p3e, p4e, hc0.adj]; left; rfl
    rw [hc.adj_lt p1l p2l] at a12
    rw [hc.adj_lt p3l p4l] at a34
    omega
  have hmin : ∀ y ∈ (Z : Set V), (∀ t, t ≤ d → (G.Adj y (rim cl u (a + t)) ↔ t = s ∨ t = s + 1)) →
      ¬ G.Adj y v → (Z : Set V) = {y} := by
    intro y hy hyP hyv
    have hy' : y ∈ Z := Finset.mem_coe.mp hy
    have hyY : y ∈ Y := mem_yf.mp (hZY hy')
    have hx1 : ∀ t, t ≤ d → (XC G {y} (rim cl u (a + t)) ↔ t = s ∨ t = s + 1) := by
      intro t ht
      rw [← hyP t ht]
      unfold XC
      simp only [Finset.mem_singleton, forall_eq]
      constructor
      · exact fun h => G.adj_symm h.2
      · intro h
        exact ⟨fun e => hYC' t (by rw [e]; exact hyY), G.adj_symm h⟩
    have gs : Good {y} := by
      refine ⟨Finset.singleton_subset_iff.mpr (hZY hy'), ⟨y, by simp⟩, conn_single _ y, ?_, ?_⟩
      · intro h; exact hyv (G.adj_symm (h y (by simp)))
      · rw [ecnt_split G {y} _ (Nat.zero_le s) (show s ≤ d by omega),
          ecnt_split G {y} _ (show s ≤ s + 1 by omega) (show s + 1 ≤ d by omega),
          ecnt_one G {y} (fun t => rim cl u (a + t)) (i := s) ⟨(hx1 s (by omega)).mpr (Or.inl rfl),
            (hx1 (s + 1) (by omega)).mpr (Or.inr rfl)⟩,
          ecnt_zero G {y} _ (i := 0) (j := s) ?_, ecnt_zero G {y} _ (i := s + 1) (j := d) ?_]
        · intro t h1 h2 hh
          have := (hx1 t (by omega)).mp hh.1
          have := (hx1 (t + 1) (by omega)).mp hh.2
          omega
        · intro t h1 h2 hh
          have := (hx1 t (by omega)).mp hh.1
          have := (hx1 (t + 1) (by omega)).mp hh.2
          omega
    have hle := hZmin {y} gs
    rw [Finset.card_singleton, ← hZk] at hle
    have hZy : Z = {y} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hy', fun x hx => Finset.card_le_one.mp hle x hx y hy'⟩
    rw [hZy, Finset.coe_singleton]
  exact k1_par G hG (fun t => rim cl u (a + t)) cl.length hn6 hc (Z : Set V) hZne hZc
    (fun t h => hZX t (Finset.mem_coe.mp h)) v hvC' (fun h => hvZ' (Finset.mem_coe.mp h)) hvZ
    d s hd2 hd hv0 hvd hvint (by omega) hde hYP hfar hmin
end SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.S16
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F6 G) (cl : List V) (Y : Set V) (hW : IsWheel G cl Y) (v : V) (hvC : v ∉ cl)
    (hvY : v ∉ Y) (hvc : ¬ IsCompleteTo G v Y) (a d : ℕ) (hd1 : 1 ≤ d) (hd : d + 2 ≤ cl.length)
    (u w : V) (hu : cyc cl a 0 = some u) (hw : cyc cl a d = some w) (hvu : G.Adj v u)
    (hvw : G.Adj v w) (hopp : ¬ SameWheelParity G cl Y u w) :
    d = 1 ∨ ∃ t, 0 < t ∧ t < d ∧ ∃ x, cyc cl a t = some x ∧ G.Adj v x :=
  SPGT.S16.L.claim1_core G hG cl Y hW v hvC hvY hvc a d hd1 hd u w hu hw hvu hvw hopp
