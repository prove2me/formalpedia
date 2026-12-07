-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.canonical_affine_cumulant_from_characteristics
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:53:50.678772+00:00
-- url     : https://prove2.me/submissions/3938630a-f3ef-4a37-943b-d0891d4056ca

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (F : Time → Time → Time → ℝ) (ψ : ℝ → ℝ)
    (hF : ∀ x t : Time, Continuous (F x t) ∧ Antitone (F x t) ∧ ∀ q, F x t q ∈ Icc 0 1)
    (hZero : ∀ t q, F 0 t q = 1)
    (hFlow : ∀ q H : ℝ, 0 < q → 0 ≤ H →
      ∃ y : ℝ → ℝ, y 0 = q ∧ ∀ t ∈ Icc 0 H, 0 < y t ∧
        HasDerivWithinAt y (-(ψ (y t))) (Icc 0 H) t)
    (hChar : ∀ (x : Time), 0 < x → ∀ (q T H : ℝ), 0 < q → 0 ≤ T → T < H →
      ∀ y : ℝ → ℝ, y 0 = q →
      (∀ t ∈ Icc 0 H, 0 < y t ∧ HasDerivWithinAt y (-(ψ (y t))) (Icc 0 H) t) →
      F x (Real.toNNReal T) (Real.toNNReal q) = Real.exp (-(y T*(x : ℝ)))) :
    let U (t : ℝ) (q : Time) := -Real.log (F 1 (Real.toNNReal t) q)
    (∀ t : ℝ, Continuous (U t) ∧ Monotone (U t) ∧ ∀ q, 0 ≤ U t q) ∧
    (∀ x t q : Time, F x t q = Real.exp (-(U (t : ℝ) q*(x : ℝ)))) ∧
    (∀ q : Time, 0 < q → U 0 q = (q : ℝ) ∧
      ∀ t ≥ 0, HasDerivWithinAt (fun s => U s q) (-(ψ (U t q))) (Ici 0) t) := by
  let U (t : ℝ) (q : Time) := -Real.log (F 1 (Real.toNNReal t) q)
  have he (q : Time) (hq : 0 < q) (H : ℝ) (y : ℝ → ℝ) (hy0 : y 0 = (q : ℝ))
      (hy : ∀ t ∈ Icc 0 H, 0 < y t ∧ HasDerivWithinAt y (-(ψ (y t))) (Icc 0 H) t)
      (t : ℝ) (ht : 0 ≤ t) (htH : t < H) : U t q = y t := by
    have h := hChar 1 zero_lt_one (q : ℝ) t H (NNReal.coe_pos.mpr hq) ht htH y hy0 hy
    simp only [Real.toNNReal_coe,NNReal.coe_one,mul_one] at h
    simp only [U,h,Real.log_exp,neg_neg]
  have hAff (x t q : Time) (hq : 0 < q) :
      F x t q = Real.exp (-(U (t : ℝ) q*(x : ℝ))) := by
    by_cases hx : 0 < x
    · obtain ⟨y,hy0,hy⟩ := hFlow (q : ℝ) ((t : ℝ)+1) (NNReal.coe_pos.mpr hq) (by positivity)
      rw [he q hq ((t : ℝ)+1) y hy0 hy (t : ℝ) t.coe_nonneg (lt_add_one _)]
      simpa only [Real.toNNReal_coe] using
        hChar x hx (q : ℝ) (t : ℝ) ((t : ℝ)+1) (NNReal.coe_pos.mpr hq)
          t.coe_nonneg (lt_add_one _) y hy0 hy
    · have hX : x = 0 := le_antisymm (le_of_not_gt hx) zero_le
      simp [hX,hZero]
  have hP (t q : Time) : 0 < F 1 t q := by
    have h : 0 < F 1 t (q+1) := by
      rw [hAff 1 t (q+1) (by positivity)]
      exact Real.exp_pos _
    exact h.trans_le ((hF 1 t).2.1 (show q ≤ q+1 from le_self_add))
  have hU (t : ℝ) : Continuous (U t) ∧ Monotone (U t) ∧ ∀ q, 0 ≤ U t q := by
    let s := Real.toNNReal t
    have hc := (hF 1 s).1
    refine ⟨(hc.log (fun q => (hP s q).ne')).neg, ?_, ?_⟩
    · intro a b hab
      exact neg_le_neg (Real.log_le_log (hP s b) ((hF 1 s).2.1 hab))
    · intro q
      exact neg_nonneg.mpr (Real.log_nonpos (hP s q).le ((hF 1 s).2.2 q).2)
  change (∀ t : ℝ, Continuous (U t) ∧ Monotone (U t) ∧ ∀ q, 0 ≤ U t q) ∧ _ ∧ _
  refine ⟨hU, ?_, ?_⟩
  · intro x t q
    by_cases hq : 0 < q
    · exact hAff x t q hq
    have hq0 : q = 0 := le_antisymm (le_of_not_gt hq) zero_le
    subst q
    let g (q : Time) := Real.exp (-(U (t : ℝ) q * (x : ℝ)))
    have hg : Continuous g := Real.continuous_exp.comp (((hU (t : ℝ)).1.mul continuous_const).neg)
    have hL : NeBot (𝓝[Ioi (0 : Time)] (0 : Time)) := nhdsGT_neBot_of_exists_gt ⟨1,zero_lt_one⟩
    have hs : F x t =ᶠ[𝓝[Ioi (0 : Time)] (0 : Time)] g :=
      (show ∀ᶠ q in 𝓝[Ioi (0 : Time)] (0 : Time), 0 < q from self_mem_nhdsWithin).mono
        (fun q hq => hAff x t q hq)
    exact tendsto_nhds_unique ((hF x t).1.continuousWithinAt.tendsto)
      (hg.continuousWithinAt.tendsto.congr' hs.symm)
  · intro q hq
    constructor
    · obtain ⟨y,h0,hy⟩ := hFlow (q : ℝ) 1 (NNReal.coe_pos.mpr hq) zero_le_one
      exact (he q hq 1 y h0 hy 0 le_rfl zero_lt_one).trans h0
    intro t ht
    let H := t+1
    have hH : 0 ≤ H := by dsimp [H]; linarith
    have htH : t < H := lt_add_one t
    obtain ⟨y,hy0,hy⟩ := hFlow (q : ℝ) H (NNReal.coe_pos.mpr hq) hH
    have hAt := (hy t ⟨ht,htH.le⟩).2
    have hEq : U t q = y t := he q hq H y hy0 hy t ht htH
    have hI : Icc (0 : ℝ) H ∈ 𝓝[Ici (0 : ℝ)] t := by
      have hA : Iio H ∈ 𝓝[Ici (0 : ℝ)] t := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htH : Iio H ∈ 𝓝 t)
      have hB : Ici (0 : ℝ) ∈ 𝓝[Ici (0 : ℝ)] t := self_mem_nhdsWithin
      exact mem_of_superset (inter_mem hB hA) (fun s hs => ⟨hs.1,hs.2.le⟩)
    have hE : (fun s => U s q) =ᶠ[𝓝[Ici (0 : ℝ)] t] y := by
      have hA : Iio H ∈ 𝓝[Ici (0 : ℝ)] t := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htH : Iio H ∈ 𝓝 t)
      have hB : Ici (0 : ℝ) ∈ 𝓝[Ici (0 : ℝ)] t := self_mem_nhdsWithin
      filter_upwards [hA,hB] with s hSH hS0
      exact he q hq H y hy0 hy s hS0 hSH
    change HasDerivWithinAt (fun s => U s q) (-(ψ (U t q))) (Ici 0) t
    rw [hEq]
    exact (hAt.mono_of_mem_nhdsWithin hI).congr_of_eventuallyEq hE hEq
