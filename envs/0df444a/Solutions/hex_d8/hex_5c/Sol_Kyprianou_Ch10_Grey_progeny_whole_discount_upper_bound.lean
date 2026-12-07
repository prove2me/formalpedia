-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.progeny_whole_discount_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T20:17:57.583857+00:00
-- url     : https://prove2.me/submissions/c6453fd0-9f61-4caa-bc8c-d325e2a3159d

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_43.hex_d9.Thm_Kyprianou_Ch10_Grey_joint_population_version
import Theorems.hex_5a.hex_20.Thm_Kyprianou_Ch10_Grey_expected_averaged_mesh_discount_upper
import Theorems.hex_8f.hex_89.Thm_Kyprianou_Ch10_Grey_dyadic_mesh_size_arithmetic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (hY : HasCadlagPaths Y)
    (x q a ε η : Time) (hε : 0 < ε) (hη : 0 < η) (B : Mass)
    (hb : ∀ h s : Time, 0 < h → h < η → s ≤ h → ∀ n : ℕ, a ≤ (n : Time)*(ε*h) →
      (∫⁻ w, Immigration.expNegExtended ((↑(q*h) : Mass) *
        ∑ i ∈ Finset.range (n+1), Y.process (s+(i : Time)*h) w) ∂Y.law x) ≤ B) :
    (∫⁻ w, Immigration.expNegExtended ((q : Mass) * Progeny.total Y.process w) ∂Y.law x) ≤ B := by
  have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨H,hH⟩ := exists_nat_gt ((a : ℝ)/(ε : ℝ)+1)
  have hHp : 0 < H := by
    by_contra! H0
    rw [Nat.le_zero.mp H0,Nat.cast_zero] at hH
    linarith [div_nonneg a.coe_nonneg hεR.le]
  let h := fun m : ℕ => ((2 : Time)^m)⁻¹
  let n := fun m : ℕ => H*2^m-1
  obtain ⟨ht,hN⟩ := dyadic_mesh_size_arithmetic H hHp
  have he : ∀ᶠ m in atTop, h m < η := ht.eventually (Iio_mem_nhds hη)
  obtain ⟨m,hm⟩ := he.exists
  obtain ⟨hh,hh1,_,hnh⟩ := hN m
  let N := n m+1
  let Δ := h m
  have hhR : 0 < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ from hh)
  have hPeriod : (N : ℝ)*(Δ : ℝ) = (H : ℝ) := by
    exact_mod_cast (show (N : Time)*Δ = (H : Time) from hnh)
  have hProgress : a ≤ (n m : Time)*(ε*Δ) := by
    have heH : (a : ℝ) < ((H : ℝ)-1)*(ε : ℝ) :=
      (div_lt_iff₀ hεR).mp (by linarith)
    have h1 : (Δ : ℝ) ≤ 1 := by exact_mod_cast (show Δ ≤ 1 from hh1)
    have hP : ((n m : ℕ) : ℝ)*(Δ : ℝ) + (Δ : ℝ) = (H : ℝ) := by
      simpa only [N,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using hPeriod
    have h := mul_le_mul_of_nonneg_right
      (show (H : ℝ)-1 ≤ ((n m : ℕ) : ℝ)*(Δ : ℝ) by linarith) hεR.le
    exact_mod_cast (show (a : ℝ) ≤ ((n m : ℕ) : ℝ)*((ε : ℝ)*(Δ : ℝ)) by
      calc
        _ ≤ ((H : ℝ)-1)*(ε : ℝ) := heH.le
        _ ≤ ((n m : ℕ) : ℝ)*(Δ : ℝ)*(ε : ℝ) := h
        _ = _ := by ring)
  obtain ⟨U,hU,hEq⟩ := joint_population_version Y hY
  let f := fun p : ℝ × Ω => U (p.1.toNNReal,p.2)
  have hf : Measurable f := hU.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  letI : IsProbabilityMeasure (Y.law x) := Y.probability x
  have hqΔ : ENNReal.ofReal ((q : ℝ)*(Δ : ℝ)) = (↑(q*Δ) : Mass) := by
    change ENNReal.ofReal ((q*Δ : Time) : ℝ) = _
    exact ENNReal.ofReal_coe_nnreal
  have hQ : ENNReal.ofReal (q : ℝ) = (q : Mass) := ENNReal.ofReal_coe_nnreal
  have hExpected := expected_averaged_mesh_discount_upper (Y.law x) f hf (q : ℝ) (Δ : ℝ)
    q.coe_nonneg hhR N B
  have hTypical : ∀ s ∈ Ioc (0 : ℝ) (Δ : ℝ),
      (∫⁻ w, Immigration.expNegExtended (ENNReal.ofReal ((q : ℝ)*(Δ : ℝ)) *
         ∑ i ∈ Finset.range N, f (s+(i : ℝ)*(Δ : ℝ),w)) ∂Y.law x) ≤ B := by
    intro s hs
    let S : Time := s.toNNReal
    have hS : S ≤ Δ := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1.le]
      exact hs.2
    rw [hqΔ]
    refine (lintegral_congr_ae ?_).trans_le (hb Δ S hh hm hS (n m) hProgress)
    filter_upwards [hEq x] with w hw
    apply congrArg Immigration.expNegExtended
    apply congrArg ((↑(q*Δ) : Mass) * ·)
    apply Finset.sum_congr rfl
    intro i _
    have hi : (s+(i : ℝ)*(Δ : ℝ)).toNNReal = S+(i : Time)*Δ := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (add_nonneg hs.1.le (mul_nonneg (Nat.cast_nonneg i) Δ.coe_nonneg))]
      simp [S,Real.coe_toNNReal _ hs.1.le]
    simp only [f,hw,hi]
  have hBound := hExpected hTypical
  rw [hQ,hPeriod] at hBound
  refine (lintegral_mono_ae ?_).trans hBound
  filter_upwards [hEq x] with w hw
  have hT : (∫⁻ s in Ioc (0 : ℝ) (H : ℝ), f (s,w) ∂volume) ≤ Progeny.total Y.process w := by
    simp only [f,hw,Progeny.total]
    exact lintegral_mono' (Measure.restrict_mono (fun _ hs => hs.1.le) le_rfl) le_rfl
  have hMul := mul_le_mul' (le_refl (q : Mass)) hT
  by_cases hz : (q : Mass) * Progeny.total Y.process w = ⊤
  · simp [Immigration.expNegExtended,hz]
  have hFin : (q : Mass) * (∫⁻ s in Ioc (0 : ℝ) (H : ℝ), f (s,w) ∂volume) ≠ ⊤ :=
    ne_top_of_le_ne_top hz hMul
  simp only [Immigration.expNegExtended,if_neg hz,if_neg hFin]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (neg_le_neg (ENNReal.toReal_mono hz hMul)))
