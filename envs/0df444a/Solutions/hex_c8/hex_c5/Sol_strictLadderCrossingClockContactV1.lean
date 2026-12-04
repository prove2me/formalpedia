-- Prove2me | solution 1 for strictLadderCrossingClockContactV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:52:26.468166+00:00
-- url     : https://prove2.me/submissions/7512ca90-6646-4d01-916e-49e5d286f481

import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Order.DenselyOrdered
open Set Filter Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (w : Ω) (t : NNReal) (x : ℝ)
    (hL : Monotone (fun u => L u w))
    (hR : ContinuousWithinAt (fun u => L u w) (Ici t) t)
    (hUp : ∀ u > t, L t w < L u w)
    (hPre : ∀ u ≤ t, runningMaximum X u w ≤ x)
    (hPost : ∀ u > t, x < runningMaximum X u w) :
    let Y := fun r z => runningMaximum X ((inverseLocalTime L r z).untopD 0) z
    let death := fun z => sSup (Set.range fun u => (L u z : WithTop NNReal))
    strictUpcrossing Y death x w = (L t w : WithTop NNReal) ∧
      passageOvershoot Y death x w = runningMaximum X t w - x := by
  classical
  dsimp only
  let T := fun r => inverseLocalTime L r w
  let D := sSup (Set.range fun u => (L u w : WithTop NNReal))
  let M := fun u => runningMaximum X u w
  have hInvLE (r u : NNReal) (h : r < L u w) : T r ≤ (u : WithTop NNReal) := by
    exact sInf_le ⟨u,h,rfl⟩
  have hInvLT (r u : NNReal) (h : T r < (u : WithTop NNReal)) : r < L u w := by
    change sInf ((fun v : NNReal => (v : WithTop NNReal)) '' {v | r < L v w}) <
      (u : WithTop NNReal) at h
    obtain ⟨_,⟨v,hv,rfl⟩,hvu⟩ := sInf_lt_iff.mp h
    exact hv.trans_le (hL (WithTop.coe_lt_coe.mp hvu).le)
  have hInvAt : T (L t w) = (t : WithTop NNReal) := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨y,hty,hy⟩ := exists_between h
      obtain ⟨u,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hy)
      exact (not_le_of_gt hy) (hInvLE _ _ (hUp _ (WithTop.coe_lt_coe.mp hty)))
    · exact le_of_not_gt fun h => (lt_irrefl _) (hInvLT _ _ h)
  have hSurv (r : NNReal) (hr : (r : WithTop NNReal) < D) : T r ≠ ⊤ := by
    obtain ⟨_,⟨u,rfl⟩,hu⟩ := lt_sSup_iff.mp hr
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (hInvLE r u (WithTop.coe_lt_coe.mp hu))
  have hLater (r : NNReal) (hr : L t w < r) : (t : WithTop NNReal) < T r := by
    have ev : ∀ᶠ u in 𝓝[Ici t] t, L u w < r :=
      hR.eventually (Iio_mem_nhds hr)
    have ev' : ∀ᶠ u in 𝓝[Ioi t] t, L u w < r :=
      ev.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
    haveI : (𝓝[Ioi t] t).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨u,hu⟩ := (ev'.and (self_mem_nhdsWithin : ∀ᶠ u in 𝓝[Ioi t] t, u ∈ Ioi t)).exists
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hu.2)
      (le_of_not_gt fun h => (not_lt_of_ge hu.1.le) (hInvLT _ _ h))
  let C : Set (WithTop NNReal) := (fun r : NNReal => (r : WithTop NNReal)) ''
    {r | 0 < r ∧ (r : WithTop NNReal) < D ∧ x < M ((T r).untopD 0)}
  have hC (r : NNReal) : (r : WithTop NNReal) ∈ C ↔
      L t w < r ∧ (r : WithTop NNReal) < D := by
    constructor
    · rintro ⟨q,⟨_,hD,hY⟩,he⟩
      have hqr : q = r := WithTop.coe_injective he
      subst q
      refine ⟨lt_of_not_ge fun h => ?_,hD⟩
      have hinv : T r ≤ (t : WithTop NNReal) := by
        rw [← hInvAt]
        exact sInf_le_sInf fun _ ⟨u,hu,he⟩ => ⟨u,h.trans_lt hu,he⟩
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (hSurv r hD)
      rw [← hu,WithTop.untopD_coe] at hY
      exact (not_lt_of_ge (hPre u (WithTop.coe_le_coe.mp (hu ▸ hinv)))) hY
    · rintro ⟨hrt,hrD⟩
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (hSurv r hrD)
      have htu : t < u := WithTop.coe_lt_coe.mp (hu ▸ hLater r hrt)
      exact ⟨r,⟨lt_of_le_of_lt (show 0 ≤ L t w from bot_le) hrt,hrD,by rw [← hu,WithTop.untopD_coe]; exact hPost u htu⟩,rfl⟩
  have htD : (L t w : WithTop NNReal) < D := by
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (hUp (t+1) (by simp)))
      (le_sSup (Set.mem_range_self (t+1)))
  have hCross : sInf C = (L t w : WithTop NNReal) := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨y,hy1,hy2⟩ := exists_between (lt_min h htD)
      obtain ⟨u,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt (lt_of_lt_of_le hy2 (min_le_right ..)))
      exact (not_le_of_gt (lt_of_lt_of_le hy2 (min_le_left ..)))
        (sInf_le ((hC u).mpr ⟨WithTop.coe_lt_coe.mp hy1, lt_of_lt_of_le hy2 (min_le_right ..)⟩))
    · apply le_sInf
      rintro _ ⟨r,hr,rfl⟩
      exact WithTop.coe_le_coe.mpr ((hC r).mp ⟨r,hr,rfl⟩).1.le
  change sInf C = (L t w : WithTop NNReal) ∧
    M ((T ((sInf C).untopD 0)).untopD 0) - x = M t - x
  rw [hCross,WithTop.untopD_coe,hInvAt,WithTop.untopD_coe]
  exact ⟨rfl,rfl⟩

