-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.noncompoundUniqueCompletedExtremaAtExpTimeV2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:13:26.11303+00:00
-- url     : https://prove2.me/submissions/88ee35cd-8e44-4dfb-8046-77595898a4b4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_17.hex_88.Thm_Kyprianou_Ch06_Bridges_noncompoundSeparatedSupremaGoodGapV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

open Set

private theorem uniqueOfGrid (f : NNReal → Real) (e : NNReal)
    (d : Nat → NNReal) (c : Nat → Nat → NNReal)
    (hd : ∀ a b : NNReal, a < b → ∃ i : Nat, a < d i ∧ d i < b)
    (hc : ∀ i j : Nat, d i < d j → d i < c i j ∧ c i j < d j)
    (hb : BddAbove (f '' Icc 0 e))
    (hsep : ∀ i j : Nat, d i < d j → c i j ≤ e →
      sSup (f '' Icc 0 (d i)) ≠ sSup (f '' Icc (c i j) e)) :
    Set.Subsingleton {r : NNReal | r ≤ e ∧
      ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e ∧
        |(u : Real)-(r : Real)| < eps ∧ sSup (f '' Icc 0 e)-eps < f u} := by
  let H := sSup (f '' Icc 0 e)
  let S := {r : NNReal | r ≤ e ∧
    ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e ∧
      |(u : Real)-(r : Real)| < eps ∧ H-eps < f u}
  have hbad (r s : NNReal) (hr : r ∈ S) (hs : s ∈ S) (hrs : r < s) : False := by
    obtain ⟨i,hri,his⟩ := hd r s hrs
    obtain ⟨j,hij,hjs⟩ := hd (d i) s his
    have hcij := hc i j hij
    have hcs := hcij.2.trans hjs
    have hje := hcs.le.trans hs.1
    let A := f '' Icc 0 (d i)
    let B := f '' Icc (c i j) e
    have hAs : A ⊆ f '' Icc 0 e := by
      rintro _ ⟨u,hu,rfl⟩
      exact ⟨u,⟨hu.1,hu.2.trans (hcij.1.le.trans hje)⟩,rfl⟩
    have hBs : B ⊆ f '' Icc 0 e := by
      rintro _ ⟨u,hu,rfl⟩
      exact ⟨u,⟨zero_le,hu.2⟩,rfl⟩
    have hAb : BddAbove A := hb.mono hAs
    have hBb : BddAbove B := hb.mono hBs
    have hAne : A.Nonempty := ⟨f 0,0,⟨le_rfl,zero_le⟩,rfl⟩
    have hBne : B.Nonempty := ⟨f (c i j),c i j,⟨le_rfl,hje⟩,rfl⟩
    have hA : sSup A = H := by
      apply le_antisymm
      · exact csSup_le hAne fun x hx => le_csSup hb (hAs hx)
      · by_contra! hlt
        let eps := min (((d i : NNReal) : Real)-(r : Real)) (H-sSup A)
        have heps : 0 < eps := lt_min (sub_pos.mpr (by exact_mod_cast hri))
          (sub_pos.mpr hlt)
        obtain ⟨u,hu,hclose,hval⟩ := hr.2 eps heps
        have hUi : u ≤ d i := by
          apply NNReal.coe_le_coe.mp
          rw [abs_lt] at hclose
          have hh := min_le_left (((d i : NNReal) : Real)-(r : Real)) (H-sSup A)
          change eps ≤ _ at hh
          linarith
        have hval' : f u ≤ sSup A := le_csSup hAb ⟨u,⟨zero_le,hUi⟩,rfl⟩
        have hh := min_le_right (((d i : NNReal) : Real)-(r : Real)) (H-sSup A)
        change eps ≤ _ at hh
        linarith
    have hB : sSup B = H := by
      apply le_antisymm
      · exact csSup_le hBne fun x hx => le_csSup hb (hBs hx)
      · by_contra! hlt
        let eps := min ((s : Real)-((c i j : NNReal) : Real)) (H-sSup B)
        have heps : 0 < eps := lt_min (sub_pos.mpr (by exact_mod_cast hcs))
          (sub_pos.mpr hlt)
        obtain ⟨u,hu,hclose,hval⟩ := hs.2 eps heps
        have hJu : c i j ≤ u := by
          apply NNReal.coe_le_coe.mp
          rw [abs_lt] at hclose
          have hh := min_le_left ((s : Real)-((c i j : NNReal) : Real)) (H-sSup B)
          change eps ≤ _ at hh
          linarith
        have hval' : f u ≤ sSup B := le_csSup hBb ⟨u,⟨hJu,hu⟩,rfl⟩
        have hh := min_le_right ((s : Real)-((c i j : NNReal) : Real)) (H-sSup B)
        change eps ≤ _ at hh
        linarith
    exact hsep i j hij hje (hA.trans hB.symm)
  intro r hr s hs
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact hbad r s hr hs hlt
  · exact hbad s r hs hr hlt

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (e : Omega → NNReal) (p : Real)
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hLup : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLdown :
      IsAdmissibleLocalTimeAtMaximum P F
        (fun t omega => -X t omega) Ldown)
    (hExpMeas : Measurable e)
    (hExp : ∀ t : NNReal,
      P {omega | t < e omega} =
        ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hExpIndependent : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {omega | e omega ∈ B ∧
        (∀ i : Fin m, X (times i) omega ∈ A i)} =
        P {omega | e omega ∈ B} *
        P {omega | ∀ i : Fin m, X (times i) omega ∈ A i}) :
    ∀ᵐ w ∂P,
      Set.Subsingleton {r : NNReal | r ≤ e w ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
          |(u : Real) - (r : Real)| < eps ∧
          runningMaximum X (e w) w - eps < X u w} ∧
      Set.Subsingleton {r : NNReal | r ≤ e w ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
          |(u : Real) - (r : Real)| < eps ∧
          runningMaximum (fun t w => -X t w) (e w) w - eps < -X u w} := by
  classical
  let d := TopologicalSpace.denseSeq NNReal
  have hd : ∀ a b : NNReal, a < b → ∃ i : Nat, a < d i ∧ d i < b := by
    intro a b hab
    obtain ⟨v,⟨i,rfl⟩,ha,hb⟩ := (TopologicalSpace.denseRange_denseSeq NNReal).exists_between hab
    exact ⟨i,ha,hb⟩
  have hgap := Bridges.noncompoundSeparatedSupremaGoodGapV2 P X F Lup Ldown e p hp hX
    hNonCompound hLup hLdown hExpMeas hExp hExpIndependent
  have hex (i j : Nat) : ∃ c : NNReal, d i < d j →
      d i < c ∧ c < d j ∧ ∀ᵐ w ∂P, c ≤ e w →
        sSup ((fun t => X t w) '' Icc 0 (d i)) ≠ sSup ((fun t => X t w) '' Icc c (e w)) ∧
        sSup ((fun t => -X t w) '' Icc 0 (d i)) ≠ sSup ((fun t => -X t w) '' Icc c (e w)) := by
    by_cases h : d i < d j
    · obtain ⟨c,hc,hd,he⟩ := hgap (d i) (d j) h
      exact ⟨c,fun _ => ⟨hc,hd,he⟩⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose c hc using hex
  have hsep : ∀ᵐ w ∂P, ∀ i j, d i < d j → c i j ≤ e w →
      sSup ((fun t => X t w) '' Icc 0 (d i)) ≠ sSup ((fun t => X t w) '' Icc (c i j) (e w)) ∧
      sSup ((fun t => -X t w) '' Icc 0 (d i)) ≠ sSup ((fun t => -X t w) '' Icc (c i j) (e w)) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases h : d i < d j
    · filter_upwards [(hc i j h).2.2] with w hw _ he
      exact hw he
    · exact Eventually.of_forall (fun w h' => (h h').elim)
  filter_upwards [hsep,hX.2.2.2.2] with w hs hcpath
  have hr (t : NNReal) := (hcpath t).1
  have hl' (t : NNReal) : ∃ x : Real,
      Tendsto (fun r => X r w) (nhdsWithin t (Iio t)) (nhds x) := by
    by_cases ht : t = 0
    · subst t
      exact ⟨0,by simp⟩
    · exact (hcpath t).2.resolve_left ht
  have hB (c : Real) (t : NNReal) :
      BddAbove ((fun u => c*X u w) '' Icc 0 t) := by
    have hb := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun u => c*X u w) (fun r => tendsto_const_nhds.mul (hr r).tendsto)
      (fun r => by
        obtain ⟨x,hx⟩ := hl' r
        exact ⟨c*x,tendsto_const_nhds.mul hx⟩) t
    convert hb using 1
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨u.val,u.property,rfl⟩
  have hb (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
    simpa only [one_mul] using hB 1 t
  have hbn (t : NNReal) : BddAbove ((fun u => -X u w) '' Icc 0 t) := by
    simpa only [neg_one_mul] using hB (-1) t
  have hord : ∀ i j, d i < d j → d i < c i j ∧ c i j < d j :=
    fun i j h => ⟨(hc i j h).1,(hc i j h).2.1⟩
  exact ⟨uniqueOfGrid (fun t => X t w) (e w) d c hd hord (hb _) (fun i j h he => (hs i j h he).1),
    uniqueOfGrid (fun t => -X t w) (e w) d c hd hord (hbn _) (fun i j h he => (hs i j h he).2)⟩
