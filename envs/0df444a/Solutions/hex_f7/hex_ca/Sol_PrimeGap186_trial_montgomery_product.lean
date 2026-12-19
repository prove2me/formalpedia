-- Prove2me | solution 1 for PrimeGap186.trial_montgomery_product
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:21:31.671388+00:00
-- url     : https://prove2.me/submissions/69388e38-d56d-4ab5-b2d3-e31928088c06

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set PrimeGap186
set_option maxHeartbeats 1000000 in
private theorem reduceWord (R p inv a b : ℕ) (hp : 0 < p) (hsize : 2*p ≤ R)
    (hinv : p*inv+1 ≡ 0 [MOD R]) (ha : a < p) (hb : b < p) :
    let v := a*b
    let q := ((v%R)*inv)%R
    let t := v+q*p
    let s := t/R
    let out := if s < p then s else s-p
    v < R*R ∧ t < R*R ∧ s < R ∧ R ∣ t ∧
      out < p ∧ out*R ≡ a*b [MOD p] := by
  intro v q t s out
  have hr : 0 < R := by omega
  have hpr : p < R := by omega
  have hq : q < R := Nat.mod_lt _ hr
  have hv : v < R*p :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b (ha.le.trans hpr.le))
      (Nat.mul_lt_mul_of_pos_left hb hr)
  have ht : t < 2*p*R := by
    have H := Nat.mul_lt_mul_of_pos_right hq hp
    unfold t
    rw [show 2*p*R = R*p+R*p by ring]
    exact Nat.add_lt_add hv H
  have ht' : t < R*R := by
    have h := ht.trans_le (Nat.mul_le_mul_right R hsize)
    exact h
  have hs : s < 2*p := (Nat.div_lt_iff_lt_mul hr).mpr ht
  have hdiv : R ∣ t := by
    have hq' : q ≡ v*inv [MOD R] :=
      (Nat.mod_modEq _ _).trans ((Nat.mod_modEq v R).mul_right inv)
    apply Nat.modEq_zero_iff_dvd.mp
    refine ((hq'.mul_right p).add_left v).trans ?_
    rw [show v+v*inv*p = v*(p*inv+1) by ring]
    simpa only [Nat.mul_zero] using hinv.mul_left v
  have reduce (z m : ℕ) (hz : z < 2*m) (hm : 0 < m) : z-m < m := by omega
  have hout : out < p ∧ out ≡ s [MOD p] := by
    unfold out
    split
    · exact ⟨by assumption, Nat.ModEq.refl _⟩
    · refine ⟨reduce s p hs hp,?_⟩
      have hh : p ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
      simpa only [Nat.sub_zero] using Nat.ModEq.sub (le_of_not_gt (by assumption) : p ≤ s)
        (Nat.zero_le s) (Nat.ModEq.refl s) hh
  refine ⟨lt_of_le_of_lt (Nat.le_add_right v (q*p)) ht',ht',hs.trans_le hsize,hdiv,hout.1,?_⟩
  apply (hout.2.mul_right R).trans
  rw [show s*R = t from Nat.div_mul_cancel hdiv]
  exact Nat.add_mul_mod_self_right v q p

set_option maxHeartbeats 2400000 in
theorem solution (p a b : ℕ) (h : p ∈ ([2305843009211596801,2305843009210023937,2305843009208713217,2305843009202159617,2305843009200586753,2305843009196916737,2305843009195868161] : List ℕ)) (ha : a < p) (hb : b < p) :
    let R : ℕ := 2^64
    let step := fun z : ℕ => z * ((R+2-(z*p)%R)%R) % R
    let inv := (R - step^[6] 1) % R
    let v := a*b
    let q := ((v%R)*inv)%R
    let t := v+q*p
    let s := t/R
    let out := if s < p then s else s-p
    v < R*R ∧ t < R*R ∧ s < R ∧ R ∣ t ∧
      out < p ∧ out*R ≡ a*b [MOD p] := by
  intro R step inv
  have ok : 0 < p ∧ 2*p ≤ R ∧ p*inv+1 ≡ 0 [MOD R] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact reduceWord R p inv a b ok.1 ok.2.1 ok.2.2 ha hb
