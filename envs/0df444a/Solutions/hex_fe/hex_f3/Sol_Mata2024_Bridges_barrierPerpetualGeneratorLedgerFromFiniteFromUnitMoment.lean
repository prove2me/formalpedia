-- Prove2me | solution 1 for Mata2024.Bridges.barrierPerpetualGeneratorLedgerFromFiniteFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:51:56.265481+00:00
-- url     : https://prove2.me/submissions/98d8e8e8-71b4-4ece-89fe-c35f33ed8081

import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_ec.hex_47.Thm_Noba2021_Bridges_discountedOccupiedHorizonLimit
import Theorems.hex_a0.hex_d1.Thm_Noba2021_Bridges_discountedCashFiniteToPerpetual
import Theorems.hex_55.hex_83.Thm_Noba2021_Bridges_finiteCashHorizonMeasurableOnPositiveTime
import Theorems.hex_0e.hex_fe.Thm_Noba2021_Bridges_discountedLedgerInfiniteHorizonLimit
import Theorems.hex_38.hex_5e.Thm_Mata2024_Bridges_positiveBarrierCashFromUnitMoment
import Theorems.hex_bd.hex_02.Thm_Mata2024_Bridges_zeroBarrierCashFromUnitMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (q x β b : ℝ) (hq : 0<q) (hb : Eligible M b) (hb₀ : 0 ≤ b)
    (Y : Ω×ℝ → ℝ) (hY : Measurable Y)
    (hBY : ∀ᵐ ω ∂P, ∀ t≥0,Y (ω,t)∈Icc 0 b)
    (w g : ℝ → ℝ) (hw : Continuous w) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hBound : ∀ t∈Icc 0 b, |g t| ≤ C) :
    let π := barrier M b x
    let V (D : ℝ≥0 → Ω → ℝ) (T : ℝ) := (∫⁻ ω,
      ∫⁻ s in Icc (0:ℝ) T,ENNReal.ofReal (Real.exp (-q*s))
        ∂pathMeasure (fun u => D u ω) ∂P).toReal
    (∀ n : ℕ, Real.exp (-q*((n+1:ℕ):ℝ))*(∫ ω,w (Y (ω,((n+1:ℕ):ℝ))) ∂P)-w x+
        V π.L ((n+1:ℕ):ℝ)-β*V π.R ((n+1:ℕ):ℝ) =
      ∫ ω, ∫ s in Ioc (0:ℝ) ((n+1:ℕ):ℝ),Real.exp (-q*s)*g (Y (ω,s)) ∂volume ∂P) →
    v M q β b x-w x =
      ∫ ω, ∫ s in Ici (0:ℝ),Real.exp (-q*s)*g (Y (ω,s)) ∂volume ∂P := by
  dsimp only
  intro hFin
  let π := barrier M b x
  let V (D : ℝ≥0 → Ω → ℝ) (T : ℝ) := (∫⁻ ω,
    ∫⁻ s in Icc (0:ℝ) T,ENNReal.ofReal (Real.exp (-q*s))
      ∂pathMeasure (fun u => D u ω) ∂P).toReal
  have H := (Noba2021.reflection_exists P F M b x hb).1
  have hCash : dividendNPV P q π < ⊤ ∧ injectionNPV P q π < ⊤ := by
    rcases hb with hp|⟨he,hBV⟩
    · exact (Mata2024.Bridges.positiveBarrierCashFromUnitMoment P F M hM q hq b x hp).2
    · subst b
      exact (Mata2024.Bridges.zeroBarrierCashFromUnitMoment P F M hM q hq x hBV).2
  obtain ⟨hLF,hRF⟩ := hCash
  have ht : Tendsto (fun n : ℕ => n+1) atTop atTop  := by
    apply tendsto_atTop.mpr
    intro N
    exact (eventually_ge_atTop N).mono (fun n hn => hn.trans (Nat.le_succ n))
  have hL : ∀ᵐ ω ∂P, Monotone (fun t => π.L t ω) ∧ 0≤π.L 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => π.L s ω) (Ici t) t :=
    H.1.2.2.mono (fun ω ho => ⟨ho.1,ho.2.2.1,ho.2.2.2.2.1⟩)
  have hR : ∀ᵐ ω ∂P, Monotone (fun t => π.R t ω) ∧ 0≤π.R 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => π.R s ω) (Ici t) t :=
    H.1.2.2.mono (fun ω ho => ⟨ho.2.1,ho.2.2.2.1,ho.2.2.2.2.2⟩)
  have hLS : ∀ᵐ ω ∂P,pathMeasure (fun t => π.L t ω) (Ici (0:ℝ))ᶜ=0 :=
    H.2.mono (fun ω ho => measure_mono_null
      (show (Ici (0:ℝ))ᶜ ⊆ {t : ℝ | 0 ≤ t ∧ reserve M x π t.toNNReal ω = b}ᶜ
        from fun z hz h' => hz h'.1) ho.2.1)
  have hRS : ∀ᵐ ω ∂P,pathMeasure (fun t => π.R t ω) (Ici (0:ℝ))ᶜ=0 :=
    H.2.mono (fun ω ho => measure_mono_null
      (show (Ici (0:ℝ))ᶜ ⊆ {t : ℝ | 0 ≤ t ∧ reserve M x π t.toNNReal ω = 0}ᶜ
        from fun z hz h' => hz h'.1) ho.2.2.1)
  have hLM (t : ℝ≥0) : Measurable (π.L t) := (H.1.1 t).mono (F.le t) le_rfl
  have hRM (t : ℝ≥0) : Measurable (π.R t) := (H.1.2.1 t).mono (F.le t) le_rfl
  have hVL := (Noba2021.Bridges.discountedCashFiniteToPerpetual P π.L q hLS
    (fun n => Noba2021.Bridges.finiteCashHorizonMeasurableOnPositiveTime π.L P hLM hL hLS n q) hLF).comp ht
  have hVR := (Noba2021.Bridges.discountedCashFiniteToPerpetual P π.R q hRS
    (fun n => Noba2021.Bridges.finiteCashHorizonMeasurableOnPositiveTime π.R P hRM hR hRS n q) hRF).comp ht
  have hJ := (Noba2021.Bridges.discountedOccupiedHorizonLimit P Y hY g hg q C hq hC
    (hBY.mono (fun ω ho t ht => hBound _ (ho t ht)))).comp ht
  obtain ⟨K,hK⟩ := (isCompact_Icc.image hw).isBounded.subset_ball (0:ℝ)
  let Z (n : ℕ) := Real.exp (-q*((n+1:ℕ):ℝ))*(∫ ω,w (Y (ω,((n+1:ℕ):ℝ))) ∂P)
  have hExp : Tendsto (fun n : ℕ => Real.exp (-q*((n+1:ℕ):ℝ))) atTop (𝓝 0) := by
    have H := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ht
    exact Real.tendsto_exp_atBot.comp (H.const_mul_atTop_of_neg (neg_neg_of_pos hq))
  have hZ : Tendsto Z atTop (𝓝 0) := by
    have hbound (n : ℕ) : |∫ ω,w (Y (ω,((n+1:ℕ):ℝ))) ∂P| ≤ max K 0 := by
      have hb (ω : Ω) (ho : ∀ t≥0,Y (ω,t)∈Icc 0 b) : ‖w (Y (ω,((n+1:ℕ):ℝ)))‖ ≤ max K 0 := by
        have h := hK (show w (Y (ω,((n+1:ℕ):ℝ)))∈w '' Icc (0:ℝ) b from ⟨_,ho _ (by positivity),rfl⟩)
        rw [Metric.mem_ball,Real.dist_eq,sub_zero] at h
        rw [Real.norm_eq_abs]
        exact h.le.trans (le_max_left ..)
      have hh := norm_integral_le_of_norm_le_const (C:=max K 0) (hBY.mono hb)
      simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using hh
    have H : Tendsto (fun n : ℕ => |Z n|) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) (by simpa only [zero_mul] using hExp.mul_const (max K 0))
      unfold Z
      rw [abs_mul,abs_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hbound n) (Real.exp_pos _).le
    rw [Metric.tendsto_nhds] at H ⊢
    intro ε hε
    filter_upwards [H ε hε] with n hn
    simpa only [Real.dist_eq,sub_zero,abs_abs] using hn
  exact Noba2021.Bridges.discountedLedgerInfiniteHorizonLimit (w x) (VL M q x b) (VR M q x b) β _
    Z (fun n => V π.L ((n+1:ℕ):ℝ)) (fun n => V π.R ((n+1:ℕ):ℝ))
    (fun n => ∫ ω,∫ s in Ioc (0:ℝ) ((n+1:ℕ):ℝ),Real.exp (-q*s)*g (Y (ω,s)) ∂volume ∂P)
    hZ hVL hVR hJ (Eventually.of_forall hFin)
