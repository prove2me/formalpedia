-- Prove2me | solution 1 for MindUpload.MajorityMargins.exactlyWhichMajorityCountsFitThreeMarginals
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T22:10:20.499115+00:00
-- url     : https://prove2.me/submissions/bc7f6ca8-c03f-47af-8b91-73ac51fe0100

import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega

private def p2m_feasible (n a b c k : ℤ) : Prop :=
  ∃ z u v w x y t r : ℤ,
    0 ≤ z ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ t ∧ 0 ≤ r ∧
    z+u+v+w+x+y+t+r=n ∧
    u+y+t+r=a ∧ v+x+t+r=b ∧ w+x+y+r=c ∧ x+y+t+r=k

private theorem p2m_pos_parts (x : ℤ) : max 0 x - max 0 (-x) = x := by
  by_cases h : 0 ≤ x
  · rw [Int.max_eq_right h, Int.max_eq_left (by omega : -x ≤ 0)]
    omega
  · rw [Int.max_eq_left (by omega : x ≤ 0), Int.max_eq_right (by omega : 0 ≤ -x)]
    omega

theorem solution (n a b c k : ℤ) :
    p2m_feasible n a b c k ↔
      max 0 (k-a) + max 0 (k-b) + max 0 (k-c) ≤ k ∧
      max 0 (a-k) + max 0 (b-k) + max 0 (c-k) ≤ n-k := by
  constructor
  · rintro ⟨z,u,v,w,x,y,t,r,hz,hu,hv,hw,hx,hy,ht,hr,hn,ha,hb,hc,hk⟩
    have hxa : max 0 (k-a) ≤ x := Int.max_le.mpr ⟨hx, by omega⟩
    have hyb : max 0 (k-b) ≤ y := Int.max_le.mpr ⟨hy, by omega⟩
    have htc : max 0 (k-c) ≤ t := Int.max_le.mpr ⟨ht, by omega⟩
    have hua : max 0 (a-k) ≤ u := Int.max_le.mpr ⟨hu, by omega⟩
    have hvb : max 0 (b-k) ≤ v := Int.max_le.mpr ⟨hv, by omega⟩
    have hwc : max 0 (c-k) ≤ w := Int.max_le.mpr ⟨hw, by omega⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨hk,hn⟩
    let x := max 0 (k-a)
    let y := max 0 (k-b)
    let t := max 0 (k-c)
    let u := max 0 (a-k)
    let v := max 0 (b-k)
    let w := max 0 (c-k)
    change x+y+t ≤ k at hk
    change u+v+w ≤ n-k at hn
    have hxa : x-u=k-a := by
      simpa only [x,u,show -(k-a)=a-k by omega] using p2m_pos_parts (k-a)
    have hyb : y-v=k-b := by
      simpa only [y,v,show -(k-b)=b-k by omega] using p2m_pos_parts (k-b)
    have htc : t-w=k-c := by
      simpa only [t,w,show -(k-c)=c-k by omega] using p2m_pos_parts (k-c)
    refine ⟨n-k-u-v-w,u,v,w,x,y,t,k-x-y-t,by omega,
      Int.le_max_left _ _,Int.le_max_left _ _,Int.le_max_left _ _,Int.le_max_left _ _,Int.le_max_left _ _,
      Int.le_max_left _ _,by omega,by omega,by omega,by omega,by omega,by omega⟩

