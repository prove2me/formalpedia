-- Prove2me | solution 1 for SPGT.S16.crst_16_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:17:01.230171+00:00
-- url     : https://prove2.me/submissions/a303d874-df4e-41c8-ab5e-4c78d543ceff

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_ed.hex_94.Def_SPGT_S16_Wheel
import Theorems.hex_a6.hex_62.Thm_SPGT_S16_crst_16_1b
import Theorems.hex_33.hex_18.Thm_SPGT_S16_crst_16_2_path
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
def intl (q : ℕ → V) (m : ℕ) : List V := (List.range m).map (fun t => q (t + 1))
theorem range_map_split (q : ℕ → V) (ℓ : ℕ) (h : 1 ≤ ℓ) :
    (List.range (ℓ + 1)).map q = q 0 :: intl q (ℓ - 1) ++ [q ℓ] := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  unfold intl
  rw [List.range_succ, List.map_append, List.range_succ_eq_map]
  simp
theorem mem_intl {q : ℕ → V} {m : ℕ} {x : V} :
    x ∈ intl q m ↔ ∃ t, 1 ≤ t ∧ t ≤ m ∧ q t = x := by
  unfold intl
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t + 1, by omega, by omega, rfl⟩
  · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t - 1, by omega, by rw [Nat.sub_add_cancel h1]⟩
theorem intl_length (q : ℕ → V) (m : ℕ) : (intl q m).length = m := by simp [intl]
theorem mem_intl_dropLast {q : ℕ → V} {m : ℕ} {x : V} :
    x ∈ (intl q m).dropLast ↔ ∃ t, 1 ≤ t ∧ t + 1 ≤ m ∧ q t = x := by
  unfold intl
  rw [List.dropLast_eq_take, List.length_map, List.length_range, ← List.map_take,
    List.take_range]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t + 1, by omega, by omega, rfl⟩
  · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t - 1, by omega, by rw [Nat.sub_add_cancel h1]⟩
theorem mem_intl_tail {q : ℕ → V} {m : ℕ} {x : V} :
    x ∈ (intl q m).tail ↔ ∃ t, 2 ≤ t ∧ t ≤ m ∧ q t = x := by
  unfold intl
  rw [← List.drop_one, ← List.map_drop]
  simp only [List.mem_map, List.mem_drop_iff_getElem, List.length_range, List.getElem_range]
  constructor
  · rintro ⟨t, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨1 + i + 1, by omega, by omega, rfl⟩
  · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t - 1, ⟨t - 2, by omega, by omega⟩, by rw [Nat.sub_add_cancel (by omega)]⟩
theorem seg_conn' {G : SimpleGraph V} {wk : ℕ → V} {i j : ℕ}
    (hadj : ∀ t, i ≤ t → t + 1 ≤ j → G.Adj (wk t) (wk (t + 1))) :
    IsConnectedSet G {z | ∃ t, i ≤ t ∧ t ≤ j ∧ wk t = z} := by
  have key : ∀ d t (ht : i ≤ t) (htd : t + d ≤ j),
      (G.induce {z | ∃ t, i ≤ t ∧ t ≤ j ∧ wk t = z}).Reachable ⟨wk t, t, ht, by omega, rfl⟩
        ⟨wk (t + d), t + d, by omega, htd, rfl⟩ := by
    intro d
    induction d with
    | zero => intro t ht htd; rfl
    | succ d ih =>
      intro t ht htd
      refine (ih t ht (by omega)).trans ?_
      refine SimpleGraph.Adj.reachable ?_
      show G.Adj (wk (t + d)) (wk (t + (d + 1)))
      exact hadj (t + d) (by omega) (by omega)
  rintro u ⟨a, ha1, ha2, rfl⟩ v ⟨b, hb1, hb2, rfl⟩
  rcases le_total a b with hab | hab
  · have := key (b - a) a ha1 (by omega)
    simp only [Nat.add_sub_cancel' hab] at this
    exact this
  · have := key (a - b) b hb1 (by omega)
    simp only [Nat.add_sub_cancel' hab] at this
    exact this.symm
theorem conn_congr {G : SimpleGraph V} {A B : Set V} (h : A = B) (hA : IsConnectedSet G A) :
    IsConnectedSet G B := h ▸ hA
theorem hreach_of_conn {G : SimpleGraph V} {F : Set V} (hF : IsConnectedSet G F) (T : Finset V)
    (hFT : ∀ x ∈ F, x ∈ T) {a b : V} (ha : a ∈ F) (hb : b ∈ F) : (Hgraph G T).Reachable a b := by
  have hr := hF a ha b hb
  let f : G.induce F →g Hgraph G T :=
    { toFun := fun x => x.1
      map_rel' := by
        intro x y hxy
        exact ⟨hxy, hFT _ x.2, hFT _ y.2⟩ }
  exact hr.map f
theorem path_through [Fintype V] [DecidableEq V] {G : SimpleGraph V} {F : Set V}
    (hF : IsConnectedSet G F) {a b fa fb : V} (hfa : fa ∈ F) (hfb : fb ∈ F)
    (ha : G.Adj fa a) (hb : G.Adj fb b) (haF : a ∉ F) (hbF : b ∉ F) (hab : a ≠ b)
    (hnab : ¬ G.Adj a b) :
    ∃ (q : ℕ → V) (ℓ : ℕ), 2 ≤ ℓ ∧ IP G q ℓ ∧ q 0 = a ∧ q ℓ = b ∧
      ∀ t, 1 ≤ t → t + 1 ≤ ℓ → q t ∈ F := by
  classical
  let T : Finset V := insert a (insert b F.toFinset)
  have hFT : ∀ x ∈ F, x ∈ T := fun x hx => by simp [T, hx]
  have haT : a ∈ T := by simp [T]
  have hbT : b ∈ T := by simp [T]
  have hr : (Hgraph G T).Reachable a b := by
    have h1 : (Hgraph G T).Adj a fa := ⟨ha.symm, haT, hFT _ hfa⟩
    have h2 : (Hgraph G T).Adj fb b := ⟨hb, hFT _ hfb, hbT⟩
    exact h1.reachable.trans ((hreach_of_conn hF T hFT hfa hfb).trans h2.reachable)
  obtain ⟨ℓ, q, hq, h0, hℓ, hT⟩ := exists_induced_path G T haT hbT hr
  have hℓ1 : ℓ ≠ 0 := by rintro rfl; exact hab (h0.symm.trans hℓ)
  have hℓ2 : ℓ ≠ 1 := by
    rintro rfl
    have := (hq.adj 0 1 (by omega) le_rfl).mpr (Or.inl rfl)
    rw [h0, hℓ] at this; exact hnab this
  refine ⟨q, ℓ, by omega, hq, h0, hℓ, fun t ht1 ht2 => ?_⟩
  have := hT t (by omega)
  simp only [T, Finset.mem_insert, Set.mem_toFinset] at this
  rcases this with h | h | h
  · exact absurd (hq.inj t 0 (by omega) (by omega) (h.trans h0.symm)) (by omega)
  · exact absurd (hq.inj t ℓ (by omega) le_rfl (h.trans hℓ.symm)) (by omega)
  · exact h
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
theorem pot_nc [Fintype V] {G : SimpleGraph V} {cl : List V} {Y : Set V} (d : V) (x : ℕ)
    (h : ¬ IsCompleteTo G (rim cl d x) Y ∨ ¬ IsCompleteTo G (rim cl d (x + 1)) Y) :
    ecnt G (yf Y) (rim cl d) 0 (x + 1) = ecnt G (yf Y) (rim cl d) 0 x := by
  rw [ecnt_split G (yf Y) (rim cl d) (Nat.zero_le x) (Nat.le_succ x),
    ecnt_zero G (yf Y) (rim cl d) (i := x) (j := x + 1) (fun t h1 h2 hh => by
      have : t = x := by omega
      subst this
      rcases h with h | h
      · exact h (xc_iff.mp hh.1).2
      · exact h (xc_iff.mp hh.2).2), Nat.add_zero]
theorem pot_c [Fintype V] {G : SimpleGraph V} {cl : List V} {Y : Set V} (d : V) (x : ℕ)
    (hY : ∀ t, rim cl d t ∉ Y)
    (h0 : IsCompleteTo G (rim cl d x) Y) (h1 : IsCompleteTo G (rim cl d (x + 1)) Y) :
    ecnt G (yf Y) (rim cl d) 0 (x + 1) = ecnt G (yf Y) (rim cl d) 0 x + 1 := by
  rw [ecnt_split G (yf Y) (rim cl d) (Nat.zero_le x) (Nat.le_succ x),
    ecnt_one G (yf Y) (rim cl d) ⟨xc_of (hY x) h0, xc_of (hY (x + 1)) h1⟩]
section wheelfacts
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {cl : List V} {Y : Set V}
theorem rel_pos (hW : IsWheel G cl Y) (d : V) (k : ℕ) {u : V} (hu : u ∈ cl) :
    ∃ s, s < cl.length ∧ rim cl d (k + s) = u := by
  obtain ⟨t, ht, rfl⟩ := (mem_iff_rim d).mp hu
  obtain ⟨h1, h2⟩ := rot_idx (wh_rimHole hW d) k t
  exact ⟨_, h1, h2⟩
theorem rel_inj (hW : IsWheel G cl Y) (d : V) (k : ℕ) {s s' : ℕ} (hs : s < cl.length)
    (hs' : s' < cl.length) (h : rim cl d (k + s) = rim cl d (k + s')) : s = s' :=
  ((wh_rimHole hW d).shift k).inj_lt hs hs' h
theorem rel_adj (hW : IsWheel G cl Y) (d : V) (k : ℕ) {s s' : ℕ} (hs : s < cl.length)
    (hs' : s' < cl.length) :
    G.Adj (rim cl d (k + s)) (rim cl d (k + s')) ↔
      (s + 1 = s' ∨ s' + 1 = s ∨ (s + 1 = cl.length ∧ s' = 0) ∨ (s' + 1 = cl.length ∧ s = 0)) :=
  ((wh_rimHole hW d).shift k).adj_lt hs hs'
theorem swp_rel (hG : IsBerge G) (hW : IsWheel G cl Y) (d : V) (x y : ℕ) :
    SameWheelParity G cl Y (rim cl d x) (rim cl d y) ↔
      ecnt G (yf Y) (rim cl d) 0 x % 2 = ecnt G (yf Y) (rim cl d) 0 y % 2 := swp_iff' hG hW d x y
theorem swp_refl' (hG : IsBerge G) (hW : IsWheel G cl Y) {u : V} (hu : u ∈ cl) :
    SameWheelParity G cl Y u u := by
  obtain ⟨t, ht, h⟩ := (mem_iff_rim u).mp hu
  have := (swp_rel hG hW u t t).mpr rfl
  rwa [h] at this
theorem edge_complete_of_opp (hW : IsWheel G cl Y) (d : V) (x : ℕ)
    (h : ecnt G (yf Y) (rim cl d) 0 (x + 1) % 2 ≠ ecnt G (yf Y) (rim cl d) 0 x % 2) :
    IsCompleteTo G (rim cl d x) Y ∧ IsCompleteTo G (rim cl d (x + 1)) Y := by
  by_contra hc
  rw [not_and_or] at hc
  exact h (by rw [pot_nc d x hc])
theorem pot_edge (hW : IsWheel G cl Y) (d : V) (x : ℕ)
    (h0 : IsCompleteTo G (rim cl d x) Y) (h1 : IsCompleteTo G (rim cl d (x + 1)) Y) :
    ecnt G (yf Y) (rim cl d) 0 (x + 1) % 2 ≠ ecnt G (yf Y) (rim cl d) 0 x % 2 := by
  have hne := wh_ne_nil hW
  rw [pot_c d x (fun t => hW.2.2.2.2.1 _ (rim_mem hne d t)) h0 h1]
  omega
end wheelfacts
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
section s162
variable [Fintype V] [DecidableEq V]
def HOpp (G : SimpleGraph V) (cl : List V) (Y F : Set V) : Prop :=
  ∃ u ∈ cl, ∃ w ∈ cl, (∃ f ∈ F, G.Adj f u) ∧ (∃ f ∈ F, G.Adj f w) ∧
    ¬ SameWheelParity G cl Y u w
def HNon (G : SimpleGraph V) (cl : List V) (F : Set V) : Prop :=
  ∃ u ∈ cl, ∃ w ∈ cl, (∃ f ∈ F, G.Adj f u) ∧ (∃ f ∈ F, G.Adj f w) ∧ u ≠ w ∧ ¬ G.Adj u w
def Out162 (G : SimpleGraph V) (cl : List V) (Y F : Set V) : Prop :=
    (∃ v ∈ F, IsWheel G cl (insert v Y)) ∨
    (∃ v ∈ F, 4 ≤ {u | u ∈ cl ∧ G.Adj v u}.ncard ∧ ∃ k, k < cl.length ∧
        RimEdgeComplete G cl (insert v Y) k ∧ RimEdgeComplete G cl (insert v Y) (k + 1) ∧
        ∀ p1, cyc cl k 0 = some p1 → ∀ u ∈ cl, G.Adj v u →
          cyc cl k 0 ≠ some u → cyc cl k 1 ≠ some u → cyc cl k 2 ≠ some u →
          SameWheelParity G cl Y u p1) ∨
    (∃ k, k < cl.length ∧ RimEdgeComplete G cl Y k ∧ RimEdgeComplete G cl Y (k + 1) ∧
      ∃ f : List V, f ≠ [] ∧ (∀ x ∈ f, x ∈ F) ∧
        ∃ p1 p3, cyc cl k 0 = some p1 ∧ cyc cl k 2 = some p3 ∧
          IsInducedPath G (p1 :: f ++ [p3]) ∧
          ∀ x ∈ f, ∀ t, 3 ≤ t → t < cl.length → ∀ u, cyc cl k t = some u → ¬ G.Adj x u)
theorem out_mono {G : SimpleGraph V} {cl : List V} {Y F F' : Set V} (h : F ⊆ F') :
    Out162 G cl Y F → Out162 G cl Y F' := by
  rintro (⟨v, hv, h1⟩ | ⟨v, hv, h1⟩ | ⟨k, hk, h1, h2, f, hf, hfF, h3⟩)
  · exact Or.inl ⟨v, h hv, h1⟩
  · exact Or.inr (Or.inl ⟨v, h hv, h1⟩)
  · exact Or.inr (Or.inr ⟨k, hk, h1, h2, f, hf, fun x hx => h (hfF x hx), h3⟩)
theorem complete_of_insert {G : SimpleGraph V} {u v : V} {Y : Set V}
    (h : IsCompleteTo G u (insert v Y)) : IsCompleteTo G u Y :=
  fun x hx => h x (Set.mem_insert_of_mem v hx)
theorem rec_mono {G : SimpleGraph V} {cl : List V} {v : V} {Y : Set V} {k : ℕ}
    (h : RimEdgeComplete G cl (insert v Y) k) : RimEdgeComplete G cl Y k :=
  fun t ht u hu => complete_of_insert (h t ht u hu)
theorem four_le_ncard {S : Set V} {a b c e : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (he : e ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e)
    (hce : c ≠ e) : 4 ≤ S.ncard := by
  have hsub : ({a, b, c, e} : Set V) ⊆ S := by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have h4 : ({a, b, c, e} : Set V).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac, hae]),
      Set.ncard_insert_of_notMem (by simp [hbc, hbe]),
      Set.ncard_pair hce]
  rw [← h4]; exact Set.ncard_le_ncard hsub (Set.toFinite S)
theorem ip3 {G : SimpleGraph V} {a v b : V} (hav : G.Adj a v) (hvb : G.Adj v b) (hab : a ≠ b)
    (hnab : ¬ G.Adj a b) : IsInducedPath G (a :: [v] ++ [b]) := by
  refine ⟨by simp, ?_, ?_⟩
  · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨fun h => h.elim (fun h => hav.ne h) (fun h => hab h), hvb.ne⟩
  · intro i j
    have hnba : ¬ G.Adj b a := fun h => hnab h.symm
    fin_cases i <;> fin_cases j <;> simp [hav, hvb, hnab, hav.symm, hvb.symm, hnba]
theorem single_case {G : SimpleGraph V} (hG : F6 G) {cl : List V} {Y : Set V}
    (hW : IsWheel G cl Y) {v : V} (hvC : v ∉ cl) (hvY : v ∉ Y) (hvc : ¬ IsCompleteTo G v Y)
    (hopp : HOpp G cl Y {v}) (hnon : HNon G cl {v}) : Out162 G cl Y {v} := by
  have hB : IsBerge G := hG.1.1.1
  have hne := wh_ne_nil hW
  have hn6 := hW.2.1
  obtain ⟨u, hu, w, hw, ⟨f1, hf1, hfu⟩, ⟨f2, hf2, hfw⟩, hns⟩ := hopp
  have e1 : f1 = v := hf1
  have e2 : f2 = v := hf2
  rw [e1] at hfu; rw [e2] at hfw
  have h161 := (SPGT.S16.crst_16_1b G hG cl Y hW v hvC hvY hvc ⟨u, hu, w, hw, hfu, hfw, hns⟩).2
  rcases h161 with ⟨k, hk, hrec, hiff⟩ | ⟨k, hk, h1, h2, hall⟩ | hwh
  · exfalso
    obtain ⟨z1, hz1, z2, hz2, ⟨g1, hg1, hz1a⟩, ⟨g2, hg2, hz2a⟩, hz12, hnz⟩ := hnon
    have e3 : g1 = v := hg1
    have e4 : g2 = v := hg2
    rw [e3] at hz1a; rw [e4] at hz2a
    rw [hiff z1 hz1, cyc_eq_rim hne v, cyc_eq_rim hne v] at hz1a
    rw [hiff z2 hz2, cyc_eq_rim hne v, cyc_eq_rim hne v] at hz2a
    have hadj := rel_adj hW v k (s := 0) (s' := 1) (by omega) (by omega)
    simp only [Option.some.injEq] at hz1a hz2a
    rcases hz1a with rfl | rfl <;> rcases hz2a with rfl | rfl
    · exact hz12 rfl
    · exact hnz (hadj.mpr (Or.inl rfl))
    · exact hnz (hadj.mpr (Or.inl rfl)).symm
    · exact hz12 rfl
  · by_cases h4 : 4 ≤ {u | u ∈ cl ∧ G.Adj v u}.ncard
    · exact Or.inr (Or.inl ⟨v, Set.mem_singleton v, h4, k, hk, h1, h2, hall⟩)
    · right; right
      have d := v
      rw [rec_iff hne v] at h1 h2
      refine ⟨k, hk, rec_mono ((rec_iff hne v _ _).mpr h1), rec_mono ((rec_iff hne v _ _).mpr h2),
        [v], by simp, by simp, rim cl v k, rim cl v (k + 2), by rw [cyc_eq_rim hne v]; rfl,
        by rw [cyc_eq_rim hne v], ?_, ?_⟩
      · have ha : G.Adj (rim cl v k) v := h1.1 v (Set.mem_insert _ _)
        have hb : G.Adj v (rim cl v (k + 2)) := (h2.2 v (Set.mem_insert _ _)).symm
        have hab : rim cl v (k + 0) ≠ rim cl v (k + 2) := fun h =>
          absurd (rel_inj hW v k (by omega) (by omega) h) (by omega)
        have hnab : ¬ G.Adj (rim cl v (k + 0)) (rim cl v (k + 2)) := by
          rw [rel_adj hW v k (by omega) (by omega)]; omega
        simp only [Nat.add_zero] at hab hnab
        exact ip3 ha hb hab hnab
      · intro x hx t ht3 htn u hu hxu
        simp only [List.mem_singleton] at hx; subst hx
        rw [cyc_eq_rim hne x, Option.some.injEq] at hu; subst hu
        apply h4
        have m0 : rim cl x (k + 0) ∈ {u | u ∈ cl ∧ G.Adj x u} :=
          ⟨rim_mem hne x _, (h1.1 x (Set.mem_insert _ _)).symm⟩
        have m1 : rim cl x (k + 1) ∈ {u | u ∈ cl ∧ G.Adj x u} :=
          ⟨rim_mem hne x _, (h1.2 x (Set.mem_insert _ _)).symm⟩
        have m2 : rim cl x (k + 2) ∈ {u | u ∈ cl ∧ G.Adj x u} :=
          ⟨rim_mem hne x _, (h2.2 x (Set.mem_insert _ _)).symm⟩
        have m3 : rim cl x (k + t) ∈ {u | u ∈ cl ∧ G.Adj x u} := ⟨rim_mem hne x _, hxu⟩
        have ne : ∀ s s', s < cl.length → s' < cl.length → s ≠ s' →
            rim cl x (k + s) ≠ rim cl x (k + s') := fun s s' hs hs' hss h =>
          hss (rel_inj hW x k hs hs' h)
        exact four_le_ncard m0 m1 m2 m3 (ne _ _ (by omega) (by omega) (by omega))
          (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega))
          (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega))
          (ne _ _ (by omega) (by omega) (by omega))
  · exact Or.inl ⟨v, Set.mem_singleton v, hwh⟩
end s162
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
section s162b
variable [Fintype V] [DecidableEq V]
theorem pot_eq_of_rim {G : SimpleGraph V} {cl : List V} {Y : Set V} (hB : IsBerge G)
    (hW : IsWheel G cl Y) (d : V) {x y : ℕ} (h : rim cl d x = rim cl d y) :
    ecnt G (yf Y) (rim cl d) 0 x % 2 = ecnt G (yf Y) (rim cl d) 0 y % 2 := by
  rw [← swp_rel hB hW d x y, h]
  exact swp_refl' hB hW (rim_mem (wh_ne_nil hW) d y)
theorem claim1_case {G : SimpleGraph V} (hG : F6 G) {cl : List V} {Y : Set V}
    (hW : IsWheel G cl Y) {F : Set V} (hFC : ∀ f ∈ F, f ∉ cl) (hFc : IsConnectedSet G F)
    (hopp : HOpp G cl Y F) (hnon : HNon G cl F)
    (hno : ∀ x1 ∈ cl, ∀ x2 ∈ cl, (∃ f ∈ F, G.Adj f x1) → (∃ f ∈ F, G.Adj f x2) →
      ¬ G.Adj x1 x2 → SameWheelParity G cl Y x1 x2) : Out162 G cl Y F := by
  have hB : IsBerge G := hG.1.1.1
  have hne := wh_ne_nil hW
  have hn6 := hW.2.1
  obtain ⟨u, hu, w, hw, hau, haw, hns⟩ := hopp
  have d : V := u
  set n := cl.length with hn
  let pot : ℕ → ℕ := fun x => ecnt G (yf Y) (rim cl d) 0 x % 2
  have pot2 : ∀ x, pot x < 2 := fun x => Nat.mod_lt _ (by norm_num)
  have swpI : ∀ x y, SameWheelParity G cl Y (rim cl d x) (rim cl d y) ↔ pot x = pot y :=
    fun x y => swp_rel hB hW d x y
  have potE : ∀ x y, rim cl d x = rim cl d y → pot x = pot y :=
    fun x y h => pot_eq_of_rim hB hW d h
  let att : V → Prop := fun x => ∃ f ∈ F, G.Adj f x
  have adjOf : ∀ x y, att (rim cl d x) → att (rim cl d y) → pot x ≠ pot y →
      G.Adj (rim cl d x) (rim cl d y) := by
    intro x y hx hy hxy
    by_contra hc
    exact hxy ((swpI x y).mp (hno _ (rim_mem hne d x) _ (rim_mem hne d y) hx hy hc))
  obtain ⟨a, ha, hau'⟩ := (mem_iff_rim d).mp hu
  obtain ⟨s, hs, hws⟩ := rel_pos hW d a hw
  have ha0 : rim cl d (a + 0) = u := by rw [Nat.add_zero]; exact hau'
  rw [← ha0] at hau hns; rw [← hws] at haw hns
  have hpns : pot (a + 0) ≠ pot (a + s) := fun h => hns ((swpI _ _).mpr h)
  have hadj0 := adjOf _ _ hau haw hpns
  rw [rel_adj hW d a (by omega) hs] at hadj0
  obtain ⟨p, hp0, hp1, hpp⟩ : ∃ p, att (rim cl d p) ∧ att (rim cl d (p + 1)) ∧
      pot (p + 1) ≠ pot p := by
    rcases hadj0 with h | h | ⟨h, -⟩ | ⟨h, -⟩
    · subst h; exact ⟨a, by simpa using hau, haw, fun h => hpns (by simpa using h.symm)⟩
    · omega
    · omega
    · refine ⟨a + s, haw, ?_, ?_⟩
      · have : rim cl d (a + s + 1) = rim cl d (a + 0) := by
          rw [show a + s + 1 = a + 0 + n by omega, rim_per]
        rw [this]; exact hau
      · have : pot (a + s + 1) = pot (a + 0) :=
          potE _ _ (by rw [show a + s + 1 = a + 0 + n by omega, rim_per])
        rw [this]; exact hpns
  obtain ⟨s0, hs0a, hs0b, hs0⟩ : ∃ s, 2 ≤ s ∧ s < n ∧ att (rim cl d (p + s)) := by
    obtain ⟨z1, hz1, z2, hz2, hz1a, hz2a, hz12, hnz⟩ := hnon
    obtain ⟨s1, hs1, rfl⟩ := rel_pos hW d p hz1
    obtain ⟨s2, hs2, rfl⟩ := rel_pos hW d p hz2
    by_cases h1 : 2 ≤ s1
    · exact ⟨s1, h1, hs1, hz1a⟩
    by_cases h2 : 2 ≤ s2
    · exact ⟨s2, h2, hs2, hz2a⟩
    exfalso
    rw [rel_adj hW d p hs1 hs2] at hnz
    have : s1 ≠ s2 := fun h => hz12 (by rw [h])
    omega
  have hp0' : att (rim cl d (p + 0)) := by simpa using hp0
  obtain ⟨k, hk0, hk1, hk2, hkp1, hkp2⟩ : ∃ k, att (rim cl d k) ∧ att (rim cl d (k + 1)) ∧
      att (rim cl d (k + 2)) ∧ pot (k + 1) ≠ pot k ∧ pot (k + 2) ≠ pot (k + 1) := by
    by_cases hc : pot (p + s0) ≠ pot (p + 1)
    · have h := adjOf _ _ hs0 hp1 hc
      rw [rel_adj hW d p hs0b (by omega)] at h
      have hs2 : s0 = 2 := by omega
      subst hs2
      exact ⟨p, hp0, hp1, hs0, hpp, hc⟩
    · push Not at hc
      have hc' : pot (p + s0) ≠ pot (p + 0) := by
        rw [hc, Nat.add_zero]; exact hpp
      have h := adjOf _ _ hs0 hp0' hc'
      rw [rel_adj hW d p hs0b (by omega)] at h
      have hsn : s0 + 1 = n := by omega
      have e1 : rim cl d (p + s0 + 1) = rim cl d p := by
        rw [Nat.add_assoc, hsn, rim_per]
      have e2 : rim cl d (p + s0 + 2) = rim cl d (p + 1) := by
        rw [show p + s0 + 2 = p + 1 + n by omega, rim_per]
      refine ⟨p + s0, hs0, by rw [e1]; exact hp0, by rw [e2]; exact hp1, ?_, ?_⟩
      · rw [potE _ _ e1]; simpa using hc'.symm
      · rw [potE _ _ e2, potE _ _ e1]; exact hpp
  have hD : ∀ t, t < n → att (rim cl d (k + t)) → t ≤ 2 := by
    intro t ht hat
    by_contra h3
    have hk0' : att (rim cl d (k + 0)) := by simpa using hk0
    have pk0 : pot (k + 0) = pot k := by simp
    by_cases hc : pot (k + t) ≠ pot (k + 1)
    · have h := adjOf _ _ hat hk1 hc
      rw [rel_adj hW d k ht (by omega)] at h; omega
    · push Not at hc
      by_cases htn : t + 1 = n
      · have h := adjOf _ _ hat hk2 (by have := pot2 (k + 2); have := pot2 (k + 1); omega)
        rw [rel_adj hW d k ht (by omega)] at h; omega
      · have h := adjOf _ _ hat hk0' (by have := pot2 k; have := pot2 (k + 1); omega)
        rw [rel_adj hW d k ht (by omega)] at h; omega
  have hcomp0 := edge_complete_of_opp hW d k hkp1
  have hcomp1 := edge_complete_of_opp hW d (k + 1) (by simpa [Nat.add_assoc] using hkp2)
  have hpos : 0 < n := by omega
  have rk : ∀ t, rim cl d (k % n + t) = rim cl d (k + t) := fun t => rim_add_mod cl d k t
  have cycE : ∀ t, cyc cl (k % n) t = some (rim cl d (k + t)) := fun t => by
    rw [cyc_eq_rim hne d, rk]
  obtain ⟨fa, hfa, hfaA⟩ := hk0
  obtain ⟨fb, hfb, hfbA⟩ := hk2
  have hab : rim cl d k ≠ rim cl d (k + 2) := fun h =>
    absurd (rel_inj hW d k (s := 0) (s' := 2) (by omega) (by omega) (by simpa using h)) (by omega)
  have hnab : ¬ G.Adj (rim cl d k) (rim cl d (k + 2)) := by
    have := rel_adj hW d k (s := 0) (s' := 2) (by omega) (by omega)
    simp only [Nat.add_zero] at this; rw [this]; omega
  obtain ⟨q, ℓ, hℓ2, hq, hq0, hqℓ, hqF⟩ := path_through hFc hfa hfb hfaA hfbA
    (fun h => hFC _ h (rim_mem hne d k)) (fun h => hFC _ h (rim_mem hne d (k + 2))) hab hnab
  right; right
  refine ⟨k % n, Nat.mod_lt _ hpos, ?_, ?_, intl q (ℓ - 1), ?_, ?_, rim cl d k, rim cl d (k + 2),
    ?_, ?_, ?_, ?_⟩
  · rw [rec_iff hne d, rk 1, show rim cl d (k % n) = rim cl d k by simpa using rk 0]; exact hcomp0
  · rw [rec_iff hne d, rk, Nat.add_assoc, rk]; exact ⟨hcomp1.1, by simpa [Nat.add_assoc] using hcomp1.2⟩
  · intro h; have := congrArg List.length h; rw [intl_length] at this; simp at this; omega
  · intro x hx
    obtain ⟨t, h1, h2, rfl⟩ := mem_intl.mp hx
    exact hqF t h1 (by omega)
  · rw [cycE]; simp
  · rw [cycE]
  · have := isInducedPath_of_IP hq
    rwa [range_map_split q ℓ (by omega), hq0, hqℓ] at this
  · intro x hx t ht3 htn u hu hxu
    obtain ⟨t', h1, h2, rfl⟩ := mem_intl.mp hx
    rw [cycE, Option.some.injEq] at hu; subst hu
    have := hD t htn ⟨q t', hqF t' h1 (by omega), hxu⟩
    omega
end s162b
end SPGT.S16.L
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.S16.L
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
section s162c
variable [Fintype V] [DecidableEq V]
theorem min_case {G : SimpleGraph V} (hG : F6 G) {cl : List V} {Y : Set V}
    (hW : IsWheel G cl Y) {F : Set V} (hFC : ∀ f ∈ F, f ∉ cl) (hFY : ∀ f ∈ F, f ∉ Y)
    (hFc : IsConnectedSet G F) (hFn : ∀ f ∈ F, ¬ IsCompleteTo G f Y)
    (hopp : HOpp G cl Y F) (hnon : HNon G cl F)
    (hmin : ∀ F' ⊆ F, IsConnectedSet G F' → HOpp G cl Y F' → HNon G cl F' → F' = F) :
    Out162 G cl Y F := by
  have hB : IsBerge G := hG.1.1.1
  have hne := wh_ne_nil hW
  by_cases hpair : ∃ x1 ∈ cl, ∃ x2 ∈ cl, (∃ f ∈ F, G.Adj f x1) ∧ (∃ f ∈ F, G.Adj f x2) ∧
      ¬ G.Adj x1 x2 ∧ ¬ SameWheelParity G cl Y x1 x2
  swap
  · refine claim1_case hG hW hFC hFc hopp hnon ?_
    intro x1 h1 x2 h2 a1 a2 hn
    by_contra hs
    exact hpair ⟨x1, h1, x2, h2, a1, a2, hn, hs⟩
  obtain ⟨x1, hx1, x2, hx2, ⟨fa, hfa, hfaA⟩, ⟨fb, hfb, hfbA⟩, hnx, hsx⟩ := hpair
  have hx12 : x1 ≠ x2 := by
    rintro rfl; exact hsx (swp_refl' hB hW hx1)
  obtain ⟨q, ℓ, hℓ2, hq, hq0, hqℓ, hqF⟩ := path_through hFc hfa hfb hfaA hfbA
    (fun h => hFC _ h hx1) (fun h => hFC _ h hx2) hx12 hnx
  let fs := intl q (ℓ - 1)
  have hadjq : ∀ t, t + 1 ≤ ℓ → G.Adj (q t) (q (t + 1)) := fun t ht =>
    (hq.adj t (t + 1) (by omega) ht).mpr (Or.inl rfl)
  have hSeq : {x | x ∈ fs} = {z | ∃ t, 1 ≤ t ∧ t ≤ ℓ - 1 ∧ q t = z} := by
    ext x; exact mem_intl
  have hSF : {x | x ∈ fs} ⊆ F := by
    intro x hx; rw [hSeq] at hx; obtain ⟨t, h1, h2, rfl⟩ := hx; exact hqF t h1 (by omega)
  have hSc : IsConnectedSet G {x | x ∈ fs} := by
    rw [hSeq]; exact seg_conn' (fun t _ h2 => hadjq t (by omega))
  have hq1 : q 1 ∈ {x | x ∈ fs} := by rw [hSeq]; exact ⟨1, le_rfl, by omega, rfl⟩
  have hql : q (ℓ - 1) ∈ {x | x ∈ fs} := by rw [hSeq]; exact ⟨ℓ - 1, by omega, le_rfl, rfl⟩
  have hx1a : G.Adj (q 1) x1 := by rw [← hq0]; exact (hadjq 0 (by omega)).symm
  have hx2a : G.Adj (q (ℓ - 1)) x2 := by
    rw [← hqℓ]; have := hadjq (ℓ - 1) (by omega); rwa [Nat.sub_add_cancel (by omega)] at this
  have hSopp : HOpp G cl Y {x | x ∈ fs} := ⟨x1, hx1, x2, hx2, ⟨_, hq1, hx1a⟩, ⟨_, hql, hx2a⟩, hsx⟩
  have hSnon : HNon G cl {x | x ∈ fs} := ⟨x1, hx1, x2, hx2, ⟨_, hq1, hx1a⟩, ⟨_, hql, hx2a⟩, hx12, hnx⟩
  have hSF' := hmin _ hSF hSc hSopp hSnon
  by_cases hℓ : ℓ = 2
  · subst hℓ
    have hF1 : F = {q 1} := by
      rw [← hSF', hSeq]; ext z
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, h1, h2, rfl⟩; rw [show t = 1 by omega]
      · rintro rfl; exact ⟨1, le_rfl, le_rfl, rfl⟩
    rw [hF1] at hopp hnon ⊢
    have hq1F : q 1 ∈ F := by rw [hF1]; rfl
    exact single_case hG hW (hFC _ hq1F) (hFY _ hq1F) (hFn _ hq1F) hopp hnon
  · exfalso
    have hmem : ∀ x ∈ fs, x ∈ F := fun x hx => hSF hx
    have hP : IsInducedPath G (x1 :: fs ++ [x2]) := by
      have := isInducedPath_of_IP hq
      rwa [range_map_split q ℓ (by omega), hq0, hqℓ] at this
    refine SPGT.S16.crst_16_2_path G hG cl Y hW x1 x2 fs hx1 hx2 hnx hsx hP
      (by simp only [fs, intl_length]; omega) (fun f hf => hFC f (hmem f hf))
      (fun f hf => hFY f (hmem f hf)) (fun f hf => hFn f (hmem f hf)) ?_ ?_
    · 
      by_contra h
      rw [not_or] at h
      obtain ⟨h1, h2⟩ := h
      have hS1eq : {x | x ∈ fs.dropLast} = {z | ∃ t, 1 ≤ t ∧ t ≤ ℓ - 2 ∧ q t = z} := by
        ext x; simp only [Set.mem_setOf_eq, fs, mem_intl_dropLast]
        constructor
        · rintro ⟨t, a, b, c⟩; exact ⟨t, a, by omega, c⟩
        · rintro ⟨t, a, b, c⟩; exact ⟨t, a, by omega, c⟩
      have hS1F : {x | x ∈ fs.dropLast} ⊆ F := by
        intro x hx; rw [hS1eq] at hx; obtain ⟨t, a, b, rfl⟩ := hx; exact hqF t a (by omega)
      have hS1c : IsConnectedSet G {x | x ∈ fs.dropLast} := by
        rw [hS1eq]; exact seg_conn' (fun t _ h2 => hadjq t (by omega))
      have hO : HOpp G cl Y {x | x ∈ fs.dropLast} := by
        by_contra hh; apply h1
        intro u hu w hw hu' hw'
        by_contra hs; exact hh ⟨u, hu, w, hw, hu', hw', hs⟩
      have hN : HNon G cl {x | x ∈ fs.dropLast} := by
        by_contra hh; apply h2
        intro u hu w hw hu' hw' huw
        by_contra hs; exact hh ⟨u, hu, w, hw, hu', hw', huw, hs⟩
      have := hmin _ hS1F hS1c hO hN
      have hlast : q (ℓ - 1) ∈ F := hqF _ (by omega) (by omega)
      rw [← this, hS1eq] at hlast
      obtain ⟨t, a, b, c⟩ := hlast
      have := hq.inj t (ℓ - 1) (by omega) (by omega) c
      omega
    · 
      by_contra h
      rw [not_or] at h
      obtain ⟨h1, h2⟩ := h
      have hS2eq : {x | x ∈ fs.tail} = {z | ∃ t, 2 ≤ t ∧ t ≤ ℓ - 1 ∧ q t = z} := by
        ext x; simp only [Set.mem_setOf_eq, fs, mem_intl_tail]
      have hS2F : {x | x ∈ fs.tail} ⊆ F := by
        intro x hx; rw [hS2eq] at hx; obtain ⟨t, a, b, rfl⟩ := hx; exact hqF t (by omega) (by omega)
      have hS2c : IsConnectedSet G {x | x ∈ fs.tail} := by
        rw [hS2eq]; exact seg_conn' (fun t _ h2 => hadjq t (by omega))
      have hO : HOpp G cl Y {x | x ∈ fs.tail} := by
        by_contra hh; apply h1
        intro u hu w hw hu' hw'
        by_contra hs; exact hh ⟨u, hu, w, hw, hu', hw', hs⟩
      have hN : HNon G cl {x | x ∈ fs.tail} := by
        by_contra hh; apply h2
        intro u hu w hw hu' hw' huw
        by_contra hs; exact hh ⟨u, hu, w, hw, hu', hw', huw, hs⟩
      have := hmin _ hS2F hS2c hO hN
      have hfirst : q 1 ∈ F := hqF _ le_rfl (by omega)
      rw [← this, hS2eq] at hfirst
      obtain ⟨t, a, b, c⟩ := hfirst
      have := hq.inj t 1 (by omega) (by omega) c
      omega
theorem main162 {G : SimpleGraph V} (hG : F6 G) {cl : List V} {Y : Set V}
    (hW : IsWheel G cl Y) : ∀ (N : ℕ) (F : Set V), F.ncard = N → (∀ f ∈ F, f ∉ cl) →
      (∀ f ∈ F, f ∉ Y) → IsConnectedSet G F → (∀ f ∈ F, ¬ IsCompleteTo G f Y) →
      HOpp G cl Y F → HNon G cl F → Out162 G cl Y F := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro F hN hFC hFY hFc hFn hopp hnon
    by_cases hex : ∃ F' ⊆ F, F' ≠ F ∧ IsConnectedSet G F' ∧ HOpp G cl Y F' ∧ HNon G cl F'
    · obtain ⟨F', hsub, hne, hc, ho, hn⟩ := hex
      have hlt : F'.ncard < F.ncard :=
        Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) (Set.toFinite F)
      exact out_mono hsub (ih _ (hN ▸ hlt) F' rfl (fun f h => hFC f (hsub h))
        (fun f h => hFY f (hsub h)) hc (fun f h => hFn f (hsub h)) ho hn)
    · refine min_case hG hW hFC hFY hFc hFn hopp hnon ?_
      intro F' hsub hc ho hn
      by_contra hne
      exact hex ⟨F', hsub, hne, hc, ho, hn⟩
end s162c
end SPGT.S16.L
open StrongPerfectGraph.Main SPGT
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F6 G) (cl : List V) (Y : Set V) (hW : SPGT.S16.IsWheel G cl Y) (F : Set V)
    (hFC : ∀ f ∈ F, f ∉ cl) (hFY : ∀ f ∈ F, f ∉ Y) (hFc : IsConnectedSet G F)
    (hFn : ∀ f ∈ F, ¬ IsCompleteTo G f Y)
    (hopp : ∃ u ∈ cl, ∃ w ∈ cl, (∃ f ∈ F, G.Adj f u) ∧ (∃ f ∈ F, G.Adj f w) ∧
      ¬ SPGT.S16.SameWheelParity G cl Y u w)
    (hnonadj : ∃ u ∈ cl, ∃ w ∈ cl, (∃ f ∈ F, G.Adj f u) ∧ (∃ f ∈ F, G.Adj f w) ∧
      u ≠ w ∧ ¬ G.Adj u w) :
    (∃ v ∈ F, SPGT.S16.IsWheel G cl (insert v Y)) ∨
    (∃ v ∈ F, 4 ≤ {u | u ∈ cl ∧ G.Adj v u}.ncard ∧ ∃ k, k < cl.length ∧
        SPGT.S16.RimEdgeComplete G cl (insert v Y) k ∧ SPGT.S16.RimEdgeComplete G cl (insert v Y) (k + 1) ∧
        ∀ p1, cyc cl k 0 = some p1 → ∀ u ∈ cl, G.Adj v u →
          cyc cl k 0 ≠ some u → cyc cl k 1 ≠ some u → cyc cl k 2 ≠ some u →
          SPGT.S16.SameWheelParity G cl Y u p1) ∨
    (∃ k, k < cl.length ∧ SPGT.S16.RimEdgeComplete G cl Y k ∧ SPGT.S16.RimEdgeComplete G cl Y (k + 1) ∧
      ∃ f : List V, f ≠ [] ∧ (∀ x ∈ f, x ∈ F) ∧
        ∃ p1 p3, cyc cl k 0 = some p1 ∧ cyc cl k 2 = some p3 ∧
          IsInducedPath G (p1 :: f ++ [p3]) ∧
          ∀ x ∈ f, ∀ t, 3 ≤ t → t < cl.length → ∀ u, cyc cl k t = some u → ¬ G.Adj x u) :=
  SPGT.S16.L.main162 hG hW _ F rfl hFC hFY hFc hFn hopp hnonadj
