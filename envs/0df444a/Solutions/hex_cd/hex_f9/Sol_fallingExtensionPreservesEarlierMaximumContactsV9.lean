-- Prove2me | solution 1 for fallingExtensionPreservesEarlierMaximumContactsV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T09:49:18.155386+00:00
-- url     : https://prove2.me/submissions/aa5ed46d-f44f-461f-9389-fe55b351f469

import Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactClockPaths
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (x : NNReal → ℝ) (T : NNReal)
    (hrc : ∀ q, ContinuousWithinAt x (Ici q) q)
    (hBd : ∀ q, BddAbove (x '' Icc 0 q))
    (hFin : ∀ q, {u | 0 < u ∧ u ≤ q ∧ x u = sSup (x '' Icc 0 u)}.Finite) :
    let y (q : NNReal) := x (min q T) - ((q-T : NNReal) : ℝ)
    let S (f : NNReal → ℝ) (q : NNReal) := {u | 0 < u ∧ u ≤ q ∧ f u = sSup (f '' Icc 0 u)}
    (∀ q, ContinuousWithinAt y (Ici q) q) ∧
    (∀ q, BddAbove (y '' Icc 0 q)) ∧
    (∀ q, S y q = S x (min q T)) ∧
    (∀ q, (S y q).Finite) ∧
    (∀ q, ∀ᶠ u in nhdsWithin q (Ici q), (S y u).ncard = (S y q).ncard) := by
  dsimp only
  let y (q : NNReal) := x (min q T) - ((q-T : NNReal) : ℝ)
  let S (f : NNReal → ℝ) (q : NNReal) := {u | 0 < u ∧ u ≤ q ∧ f u = sSup (f '' Icc 0 u)}
  have hh (q : NNReal) (hq : q ≤ T) : y q = x q := by
    simp [y,min_eq_left hq,tsub_eq_zero_of_le hq]
  have hyBd (q : NNReal) : BddAbove (y '' Icc 0 q) := by
    obtain ⟨b,hb⟩ := hBd q
    refine ⟨b, ?_⟩
    rintro _ ⟨u,hu,rfl⟩
    apply le_trans (sub_le_self _ (NNReal.coe_nonneg _))
    exact hb ⟨min u T,⟨zero_le,(min_le_left _ _).trans hu.2⟩,rfl⟩
  have hset (q : NNReal) : S y q = S x (min q T) := by
    ext u
    change (0 < u ∧ u ≤ q ∧ y u = sSup (y '' Icc 0 u)) ↔
      (0 < u ∧ u ≤ min q T ∧ x u = sSup (x '' Icc 0 u))
    by_cases hu : u ≤ T
    · have hsup : y '' Icc 0 u = x '' Icc 0 u := by
        ext r
        constructor <;> rintro ⟨v,hv,rfl⟩
        · exact ⟨v,hv,(hh v (hv.2.trans hu)).symm⟩
        · exact ⟨v,hv,hh v (hv.2.trans hu)⟩
      rw [hh u hu,hsup]
      simp only [le_min_iff,hu,and_true]
    · have hTu := lt_of_not_ge hu
      have he : y u < y T := by
        have hp : (0 : ℝ) < ((u-T : NNReal) : ℝ) := NNReal.coe_pos.mpr (tsub_pos_of_lt hTu)
        rw [hh T le_rfl,show y u = x T - ((u-T : NNReal) : ℝ) from by simp only [y,min_eq_right hTu.le]]
        exact sub_lt_self _ hp
      have hle : y T ≤ sSup (y '' Icc 0 u) := le_csSup (hyBd u) ⟨T,⟨zero_le,hTu.le⟩,rfl⟩
      simp only [(he.trans_le hle).ne,and_false,le_min_iff,hu,false_and,iff_self]
  have hyFin (q : NNReal) : (S y q).Finite := hset q ▸ hFin (min q T)
  refine ⟨?_,hyBd,hset,hyFin,?_⟩
  · intro q
    have hcont : ContinuousWithinAt (fun v : NNReal => min v T) (Ici q) q :=
      (continuous_id.min continuous_const).continuousWithinAt
    have ht : Tendsto (fun v : NNReal => min v T) (nhdsWithin q (Ici q))
        (nhdsWithin (min q T) (Ici (min q T))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hcont.tendsto,?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Ici q)] with v hv
      change q ≤ v at hv
      exact min_le_min hv le_rfl
    have hcx : ContinuousWithinAt (fun v => x (min v T)) (Ici q) q :=
      (hrc (min q T)).tendsto.comp ht
    have hct : Continuous (fun v : NNReal => ((v-T : NNReal) : ℝ)) :=
      NNReal.continuous_coe.comp (continuous_id.sub continuous_const)
    exact hcx.sub hct.continuousWithinAt
  · let C : Set NNReal := {u | y u = sSup (y '' Icc 0 u)}
    have he (q : NNReal) : S y q = C ∩ Ioc 0 q := by
      ext u
      simp [S,C,and_assoc,and_comm,and_left_comm]
    have hLoc := (Kyprianou.Ch06.WorkerC.locallyFiniteContactClockPaths C
      (fun q => he q ▸ hyFin q) (fun _ => 0)).2.2.2.2
    intro q
    filter_upwards [hLoc q] with u hu
    change (S y u).ncard = (S y q).ncard
    rw [he,he]
    exact hu.1
