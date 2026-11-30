-- Prove2me | solution 1 for Kyprianou.Ch05.exercise54CrossingJumpCoordinates
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:23:07.028628+00:00
-- url     : https://prove2.me/submissions/e3abd73c-2495-4fbe-9aff-f6c99215640a

import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Mathlib
import Definitions.hex_fb.hex_2b.Def_Kyprianou_Ch03_IsSubordinator
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Set Topology Kyprianou.Ch05
open scoped Topology Classical

/-- The first strict crossing has no earlier values above the barrier. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Y Xleft Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta dX dY : Real)
    (Pi U : Measure (Real × Real))
    (hBivariate : IsKilledBivariateSubordinator P X Y death eta dX dY Pi)
    (hPotential : IsBivariateKilledPotential P X Y death U)
    (hLeftX : IsLeftLimitVersion P X Xleft)
    (hLeftY : IsLeftLimitVersion P Y Yleft) :
  ∀ x : Real, 0 < x →
    ∀ᵐ omega : Omega ∂P,
      PassageFinite Y death x omega →
      0 < Y (passageFiniteTime Y death x omega) omega - x →
      Yleft (passageFiniteTime Y death x omega) omega ≤ x ∧
      x < Y (passageFiniteTime Y death x omega) omega ∧
      (Y (passageFiniteTime Y death x omega) omega - x) =
        (Yleft (passageFiniteTime Y death x omega) omega +
          (Y (passageFiniteTime Y death x omega) omega -
            Yleft (passageFiniteTime Y death x omega) omega)) - x
 := by
  classical
  intro x hx
  filter_upwards [hLeftY] with w hl
  intro hfin ho
  let f : NNReal → Real := fun s => Y s w
  have hz : f 0 = 0 := congrFun hBivariate.2.1.1.start_zero w
  let Q : Set ENNReal := (fun s : NNReal => (s : ENNReal)) ''
    {s : NNReal | 0 < s ∧ x < f s}
  let tExt : ENNReal := sInf Q
  have hk := strictKilledClockFromUnkilledV1 Y death x w tExt rfl
  have hd : tExt < (death w : ENNReal) := by
    by_contra h
    rw [if_neg h] at hk
    exact hfin hk
  rw [if_pos hd] at hk
  have ht : passageFiniteTime Y death x w = tExt.toNNReal :=
    congrArg ENNReal.toNNReal hk
  let t := tExt.toNNReal
  rw [ht] at ho ⊢
  have hpost : x < f t := sub_pos.mp ho
  have htpos : 0 < t := by
    by_contra! h
    have he : t = 0 := le_antisymm h bot_le
    rw [he,hz] at hpost
    linarith
  have hcoe : (t : ENNReal) = tExt :=
    ENNReal.coe_toNNReal (ne_of_lt (hd.trans_le le_top))
  have hbound (s : NNReal) (hs : s < t) : f s ≤ x := by
    by_cases hs0 : s = 0
    · rw [hs0,hz]
      exact hx.le
    by_contra! h
    have hmem : (s : ENNReal) ∈ Q :=
      ⟨s, ⟨pos_of_ne_zero hs0,h⟩, rfl⟩
    have hle : tExt ≤ (s : ENNReal) := sInf_le hmem
    have hlt : (s : ENNReal) < (t : ENNReal) := by exact_mod_cast hs
    rw [hcoe] at hlt
    exact (not_lt_of_ge hle) hlt
  letI : (nhdsWithin t (Iio t)).NeBot :=
    nhdsLT_neBot_of_exists_lt ⟨0,htpos⟩
  have hpre : Yleft t w ≤ x := by
    apply le_of_tendsto (hl t htpos)
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hbound s hs
  exact ⟨hpre,hpost,by ring⟩
