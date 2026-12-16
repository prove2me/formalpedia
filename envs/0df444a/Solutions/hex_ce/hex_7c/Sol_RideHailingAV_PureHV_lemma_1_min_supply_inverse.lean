-- Prove2me | solution 1 for RideHailingAV.PureHV.lemma_1_min_supply_inverse
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:39:41.560932+00:00
-- url     : https://prove2.me/submissions/1738b113-4df4-46a5-9b81-292d0ef73101

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Hom.Set
import Definitions.hex_89.hex_e6.Def_RideHailingAV_PureHV_Market
import Definitions.hex_23.hex_ea.Def_RideHailingAV_PureHV_minSupply

open RideHailingAV.PureHV
set_option autoImplicit false

private theorem supplyCore (M : Market) (ha : 0 < M.a) (ht2 : 0 < M.t2) :
    StrictMonoOn (minSupply M) (Set.Ici 0) ∧
      Set.BijOn (minSupply M) (Set.Ici 0) (Set.Ici 0) := by
  let r : ℝ → ℝ := fun s => M.a * s ^ (-M.r) + M.t2
  let costs : ℝ → Set ℝ := fun d => (fun s => s + d * r s) '' Set.Ioi 0
  have hrate (s : ℝ) (hs : 0 < s) : M.t2 ≤ r s :=
    le_add_of_nonneg_left (mul_nonneg ha.le (Real.rpow_nonneg hs.le _))
  have hne (d : ℝ) : (costs d).Nonempty := ⟨1 + d * r 1, 1, (show (0:ℝ) < 1 from zero_lt_one), rfl⟩
  have hlb (d : ℝ) (hd : 0 ≤ d) : ∀ z ∈ costs d, d * M.t2 ≤ z := by
    rintro _ ⟨s,hs,rfl⟩
    exact (mul_le_mul_of_nonneg_left (hrate s hs) hd).trans
      (le_add_of_nonneg_left (le_of_lt hs))
  have hmin (d s : ℝ) (hd : 0 ≤ d) (hs : 0 < s) :
      minSupply M d ≤ s + d * r s :=
    csInf_le (s := costs d) ⟨d * M.t2, hlb d hd⟩ ⟨s,hs,rfl⟩
  have hlo (d : ℝ) (hd : 0 ≤ d) : d * M.t2 ≤ minSupply M d :=
    le_csInf (hne d) (hlb d hd)
  have hmono : StrictMonoOn (minSupply M) (Set.Ici 0) := by
    intro x hx y _ hxy
    have hb : minSupply M x + (y-x) * M.t2 ≤ minSupply M y := by
      apply le_csInf (hne y)
      rintro _ ⟨s,hs,rfl⟩
      have hk := mul_le_mul_of_nonneg_left (hrate s hs) (sub_nonneg.mpr hxy.le)
      nlinarith only [hk, hmin x s hx hs]
    exact (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hxy) ht2)).trans_le hb
  refine ⟨hmono, ?_, hmono.injOn, ?_⟩
  · intro x hx
    exact (mul_nonneg (show 0 ≤ x from hx) ht2.le).trans (hlo x hx)
  intro y hy
  change 0 ≤ y at hy
  let A : Set ℝ := {d | 0 ≤ d ∧ y ≤ minSupply M d}
  have hA : A.Nonempty := by
    have hd := div_nonneg hy ht2.le
    exact ⟨y / M.t2, hd, (div_mul_cancel₀ y ht2.ne').symm.le.trans (hlo _ hd)⟩
  let D := sInf A
  have hD : 0 ≤ D := le_csInf hA fun _ h => h.1
  have habove : y ≤ minSupply M D := by
    apply le_csInf (hne D)
    rintro _ ⟨s,hs,rfl⟩
    have hr := ht2.trans_le (hrate s hs)
    have hq : (y-s) / r s ≤ D := by
      apply le_csInf hA
      intro d hd
      apply (div_le_iff₀ hr).mpr
      have : y ≤ s + d * r s := hd.2.trans (hmin d s hd.1 hs)
      linarith
    linarith [(div_le_iff₀ hr).mp hq]
  refine ⟨D, hD, le_antisymm ?_ habove⟩
  by_contra! h
  have hpos : 0 < minSupply M D := hy.trans_lt h
  have hDpos : 0 < D := by
    by_contra! hzero
    have hz := hmin D (minSupply M D / 2) hD (half_pos hpos)
    have hD0 := le_antisymm hzero hD
    rw [hD0, zero_mul, add_zero] at hz
    rw [hD0] at hpos
    linarith
  let c := y / minSupply M D
  have hc : 0 ≤ c := div_nonneg hy hpos.le
  have hc1 : c < 1 := (div_lt_one hpos).mpr h
  have hsmall : c * D ∈ A := by
    refine ⟨mul_nonneg hc hD, le_csInf (hne (c * D)) ?_⟩
    rintro _ ⟨s,hs,rfl⟩
    calc
      y = c * minSupply M D := (div_mul_cancel₀ y hpos.ne').symm
      _ ≤ c * (s + D * r s) := mul_le_mul_of_nonneg_left (hmin D s hD hs) hc
      _ ≤ s + c * D * r s := by
        rw [mul_add, ← mul_assoc]
        exact add_le_add_left (mul_le_of_le_one_left (le_of_lt hs) hc1.le) _
  have hcontra : D ≤ c * D := csInf_le ⟨0, fun _ hd => hd.1⟩ hsmall
  exact (not_le_of_gt (mul_lt_of_lt_one_left hDpos hc1)) hcontra

theorem solution (M : Market) (ha : 0 < M.a) (_hr0 : 0 ≤ M.r)
    (_hr1 : M.r < 1) (ht2 : 0 < M.t2) :
    StrictMonoOn (minSupply M) (Set.Ici 0) ∧
      Set.BijOn (minSupply M) (Set.Ici 0) (Set.Ici 0) := supplyCore M ha ht2
