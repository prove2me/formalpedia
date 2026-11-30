-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.strictGridJointEpochHeightLimitV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:26:00.880342+00:00
-- url     : https://prove2.me/submissions/ba04d9bf-d3fc-4312-afda-5bcb3e29a587

import Theorems.hex_33.hex_20.Thm_Kyprianou_Ch06_Bridges_strictGridHorizonLimitV2
import Theorems.hex_33.hex_98.Thm_Kyprianou_Ch06_Bridges_strictGridRightApproximationV2
import Theorems.hex_51.hex_4b.Thm_Kyprianou_Ch06_Bridges_gridMaximumAndEpochLimitV2
open Filter Set
open scoped NNReal Topology
set_option autoImplicit false

/-- At a positive horizon continuous from the left, arbitrary choices of
maximising grid indices converge jointly in epoch and height when the
completed maximum epoch is unique. The endpoint itself converges as well. -/
theorem solution (f : NNReal → Real) (e g : NNReal) (he : 0 < e)
    (d : Nat → NNReal) (hd : ∀ n, 0 < d n) (hdl : Tendsto d atTop (𝓝 0))
    (G : Nat → Nat)
    (hG : ∀ n, G n ≤ Nat.ceil ((e : Real)/(d n : Real))-1)
    (hmax : ∀ n k : Nat, k ≤ Nat.ceil ((e : Real)/(d n : Real))-1 →
      f ((k : NNReal)*d n) ≤ f ((G n : NNReal)*d n))
    (hbounded : BddAbove (f '' Icc 0 e))
    (hr : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hl : ContinuousWithinAt f (Iio e) e)
    (hunique : ∀ r : NNReal, r ≤ e →
      (∀ eps : Real, 0 < eps → ∃ v : NNReal, v ≤ e ∧
        |(v : Real) - (r : Real)| < eps ∧ sSup (f '' Icc 0 e) - eps < f v) → r = g) :
    let N := fun n => Nat.ceil ((e : Real)/(d n : Real))-1
    Tendsto (fun n => ((G n : NNReal)*d n, f ((G n : NNReal)*d n))) atTop
      (𝓝 (g, sSup (f '' Icc 0 e))) ∧
    Tendsto (fun n => ((N n : NNReal)*d n, f ((N n : NNReal)*d n))) atTop
      (𝓝 (e,f e)) := by
  dsimp only
  let N := fun n => Nat.ceil ((e : Real)/(d n : Real))-1
  obtain ⟨hidx,hend⟩ := Kyprianou.Ch06.Bridges.strictGridHorizonLimitV2 d hd hdl e he
  have hend' : Tendsto (fun n => (N n : NNReal)*d n) atTop (𝓝 e) :=
    hend.mono_right nhdsWithin_le_nhds
  have hleft : Tendsto (fun n => f ((N n : NNReal)*d n)) atTop (𝓝 (f e)) :=
    (show Tendsto f (𝓝[Iio e] e) (𝓝 (f e)) from hl).comp hend
  have hp : ∀ eps : Real, 0 < eps → ∃ t : NNReal, t < e ∧
      sSup (f '' Icc 0 e)-eps < f t := by
    intro eps heps
    have hne : (f '' Icc 0 e).Nonempty := ⟨f 0,0,⟨le_rfl,zero_le⟩,rfl⟩
    have ha : sSup (f '' Icc 0 e)-eps < sSup (f '' Icc 0 e) := sub_lt_self _ heps
    obtain ⟨y,hy,hylt⟩ := (lt_csSup_iff hbounded hne).mp ha
    obtain ⟨t,ht,rfl⟩ := hy
    rcases lt_or_eq_of_le ht.2 with hte | rfl
    · exact ⟨t,hte,hylt⟩
    · have hev := (tendsto_order.mp hleft).1 _ hylt
      obtain ⟨n,hn⟩ := hev.exists
      exact ⟨(N n : NNReal)*d n,(hidx n _).mp le_rfl,hn⟩
  let S (n : Nat) : Set NNReal := (fun k : Nat => (k : NNReal)*d n) ''
    {k : Nat | k ≤ N n}
  let u (n : Nat) := (G n : NNReal)*d n
  have hS (n : Nat) : S n ⊆ Icc 0 e := by
    rintro _ ⟨k,hk,rfl⟩
    exact ⟨zero_le,((hidx n k).mp hk).le⟩
  have hu (n : Nat) : u n ∈ S n := ⟨G n,hG n,rfl⟩
  have hm (n : Nat) (t : NNReal) (ht : t ∈ S n) : f t ≤ f (u n) := by
    obtain ⟨k,hk,rfl⟩ := ht
    exact hmax n k hk
  have hdense (t : NNReal) (hte : t < e) : ∃ v : Nat → NNReal,
      (∀ᶠ n in atTop, v n ∈ S n ∧ t ≤ v n) ∧ Tendsto v atTop (𝓝 t) := by
    obtain ⟨k,hk,hkl⟩ := Kyprianou.Ch06.Bridges.strictGridRightApproximationV2 d hd hdl t e hte
    refine ⟨fun n => (k n : NNReal)*d n,?_,hkl⟩
    filter_upwards [hk] with n hn
    exact ⟨⟨k n,(hidx n _).mpr hn.2,rfl⟩,hn.1⟩
  obtain ⟨hheight,hepoch⟩ := Kyprianou.Ch06.Bridges.gridMaximumAndEpochLimitV2
    f e g u S hS hu hm hbounded hr hdense hp hunique
  exact ⟨hepoch.prodMk_nhds hheight,hend'.prodMk_nhds hleft⟩
