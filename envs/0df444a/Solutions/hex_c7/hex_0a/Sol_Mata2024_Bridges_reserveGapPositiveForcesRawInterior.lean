-- Prove2me | solution 1 for Mata2024.Bridges.reserveGapPositiveForcesRawInterior
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:59:37.958913+00:00
-- url     : https://prove2.me/submissions/a3aa46d6-e646-4e09-8c6d-504dc3bdf793

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (Y Z : ℝ→ℝ) (a : ℝ) (L R U V : StieltjesFunction ℝ)
    (hL0 : L 0=0) (hV0 : V 0=0)
    (hY : ∀ t : ℝ≥0,Y t-L t+R t∈Icc 0 a)
    (hZ : ∀ t : ℝ≥0,Z t-U t+V t∈Icc 0 a)
    (hL : L.measure {t | Y t-L t+R t<a}=0)
    (hV : V.measure {t | 0<Z t-U t+V t}=0)
    (hR : ∀ t : ℝ≥0,0≤R t) (hU : ∀ t : ℝ≥0,0≤U t)
    (hanti : Antitone (fun t : ℝ≥0 => (Z t-U t+V t)-(Y t-L t+R t))) :
    ∀ t : ℝ≥0, 0<(Z t-U t+V t)-(Y t-L t+R t) → Y t<a ∧ 0<Z t := by
  intro t ht
  have H (s : ℝ≥0) (hs : s≤t) :
      Y s-L s+R s<a ∧ 0<Z s-U s+V s := by
    have H := ht.trans_le (hanti hs)
    constructor <;> linarith [(hY s).1,(hZ s).2]
  have eL : L.measure (Ioc (0:ℝ) (t:ℝ))=0 := by
    apply measure_mono_null _ hL
    intro s hs
    have he := (H s.toNNReal (by exact_mod_cast (show (s.toNNReal:ℝ)≤t by
      rw [Real.coe_toNNReal _ hs.1.le]; exact hs.2))).1
    rwa [Real.coe_toNNReal _ hs.1.le] at he
  have eV : V.measure (Ioc (0:ℝ) (t:ℝ))=0 := by
    apply measure_mono_null _ hV
    intro s hs
    have he := (H s.toNNReal (by exact_mod_cast (show (s.toNNReal:ℝ)≤t by
      rw [Real.coe_toNNReal _ hs.1.le]; exact hs.2))).2
    rwa [Real.coe_toNNReal _ hs.1.le] at he
  rw [StieltjesFunction.measure_Ioc,hL0,sub_zero,ENNReal.ofReal_eq_zero] at eL
  rw [StieltjesFunction.measure_Ioc,hV0,sub_zero,ENNReal.ofReal_eq_zero] at eV
  have H₀ := H t le_rfl
  constructor <;> linarith [H₀.1,H₀.2,hR t,hU t]
