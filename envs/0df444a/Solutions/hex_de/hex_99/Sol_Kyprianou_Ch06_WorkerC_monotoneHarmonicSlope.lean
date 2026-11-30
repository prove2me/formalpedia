-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.monotoneHarmonicSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:46:54.600128+00:00
-- url     : https://prove2.me/submissions/0de52f87-7cac-4979-8ce4-0085b287f74f

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- For a nonnegative locally monotone function, convergence of the
slope at reciprocal integer times determines the full right slope. -/
theorem solution (f : NNReal → NNReal) (a delta : NNReal) (hd : 0 < delta)
    (hm : MonotoneOn f (Iio delta))
    (h : Tendsto (fun n : Nat => f (1/((n : NNReal)+1))/(1/((n : NNReal)+1)))
      atTop (nhds a)) :
    Tendsto (fun t : NNReal => f t/t) (nhdsWithin 0 (Ioi 0)) (nhds a) := by
  classical
  let q (n : Nat) : NNReal := 1/((n : NNReal)+1)
  have hq0 (n : Nat) : 0 < q n := by positivity
  have hq : Tendsto q atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hanti : Antitone q := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hratio : Tendsto (fun n : Nat => q (n+1)/q n) atTop (nhds 1) := by
    have ht : Tendsto (fun n : Nat => 1/((n : NNReal)+2)) atTop (nhds 0) := by
      simpa [q,Function.comp_def,Nat.cast_add,add_assoc,show (1 : NNReal)+1=2 by norm_num] using hq.comp (tendsto_add_atTop_nat 1)
    have ht' := (tendsto_const_nhds (x := (1 : NNReal)) (f := (atTop : Filter Nat))).sub ht
    convert ht' using 1
    · funext n
      apply NNReal.eq
      push_cast
      rw [NNReal.coe_sub (by
        exact div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ n+2 by omega)) (by positivity))]
      push_cast
      simp [q,Nat.cast_add]
      field_simp
      ring
    · simp
  have hr' : Tendsto (fun n : Nat => q n/q (n+1)) atTop (nhds 1) := by
    have ht := hratio.inv₀ (show (1 : NNReal) ≠ 0 from one_ne_zero)
    simpa [Function.comp_def,inv_div] using ht
  have hl : Tendsto (fun n : Nat => f (q (n+1))/q n) atTop (nhds a) := by
    have ht := (h.comp (tendsto_add_atTop_nat 1)).mul hratio
    convert ht using 1
    · funext n
      change f (q (n+1)) / q n = (f (q (n+1)) / q (n+1)) * (q (n+1) / q n)
      field_simp [ne_of_gt (hq0 n),ne_of_gt (hq0 (n+1))] <;> ring
    · simp
  have hu : Tendsto (fun n : Nat => f (q n)/q (n+1)) atTop (nhds a) := by
    have ht := h.mul hr'
    convert ht using 1
    · funext n
      change f (q n) / q (n+1) = (f (q n) / q n) * (q n / q (n+1))
      field_simp [ne_of_gt (hq0 n),ne_of_gt (hq0 (n+1))] <;> ring
    · simp
  have hbracket (N : Nat) (t : NNReal) (ht : 0 < t) (hN : t < q N) :
      ∃ n ≥ N, q (n+1) ≤ t ∧ t ≤ q n := by
    have hex : ∃ n : Nat, q n ≤ t :=
      (hq.eventually (gt_mem_nhds ht)).exists.imp (fun _ hh => hh.le)
    let k := Nat.find hex
    have hk : q k ≤ t := Nat.find_spec hex
    have hNk : N < k := by
      by_contra! hn
      exact (not_le_of_gt hN) ((hanti hn).trans hk)
    refine ⟨k-1,by omega,?_,?_⟩
    · have he : k-1+1 = k := by omega
      simpa [he] using hk
    · exact (lt_of_not_ge (Nat.find_min hex (by omega : k-1 < k))).le
  have hsmall : ∀ᶠ n : Nat in atTop, q n < delta := hq.eventually (gt_mem_nhds hd)
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((hl.eventually (lt_mem_nhds hb)).and hsmall)
    filter_upwards [Ioo_mem_nhdsGT (hq0 N)] with t ht
    obtain ⟨n,hn,hlo,hhi⟩ := hbracket N t ht.1 ht.2
    obtain ⟨hb',hd'⟩ := hN n hn
    have hlt : t < delta := hhi.trans_lt hd'
    have hq' : q (n+1) < delta := hlo.trans_lt hlt
    apply hb'.trans_le
    calc
      f (q (n+1))/q n ≤ f (q (n+1))/t :=
        div_le_div_of_nonneg_left zero_le ht.1 hhi
      _ ≤ f t/t := div_le_div_of_nonneg_right (hm hq' hlt hlo) zero_le
  · intro b hb
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((hu.eventually (gt_mem_nhds hb)).and hsmall)
    filter_upwards [Ioo_mem_nhdsGT (hq0 N)] with t ht
    obtain ⟨n,hn,hlo,hhi⟩ := hbracket N t ht.1 ht.2
    obtain ⟨hb',hd'⟩ := hN n hn
    have hlt : t < delta := hhi.trans_lt hd'
    apply lt_of_le_of_lt _ hb'
    calc
      f t/t ≤ f (q n)/t := div_le_div_of_nonneg_right (hm hlt hd' hhi) zero_le
      _ ≤ f (q n)/q (n+1) := div_le_div_of_nonneg_left zero_le (hq0 _) hlo
