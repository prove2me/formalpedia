-- Prove2me | solution 1 for DynPrincipalAgent.HJB.example_7_6_admissible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:54:35.688234+00:00
-- url     : https://prove2.me/submissions/8bf79a79-28f3-46a6-bbd8-5f1519d6f94e

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory Set Real

namespace DynPrincipalAgent.HJB
namespace Ex76

theorem paths (C₀ : ℝ) (hC : 0 < C₀) (n : ℝ) (hn : 1 ≤ n) :
    let x0 := -2 * exp (-C₀)
    let η : ℝ → ℝ := fun t => if t < 1 / 2 then C₀ else C₀ - log 3
    let X : ℝ → ℝ := fun s => x0 - ∫ r in (0:ℝ)..s, -exp (-(η r))
    let R0 : ℝ → ℝ := fun t => if t < 1 / 2 then x0 + 3 * exp (-C₀) * t else -exp (-C₀) * (1 - t)
    let R1 : ℝ → ℝ := fun t => if t < 1 / 2 then x0 - n * t else 2 * (x0 - n / 2) * (1 - t)
    let Lbar : ℝ → ℝ := fun t => ∫ _r in t..(1:ℝ), -exp (-C₀)
    let ηt : ℝ := -log (n + 4 * exp (-C₀))
    (∀ t ∈ Icc (0:ℝ) 1, R1 t ≤ R0 t ∧ R0 t ≤ Lbar t ∧ Lbar t = -exp (-C₀) * (1 - t)) ∧
    (∀ s ∈ Ico (0:ℝ) (1 / 2), R0 s - exp (-C₀) < X s) ∧
    X (1 / 2) = R0 (1 / 2) - exp (-C₀) ∧ X 1 = 0 ∧
    (x0 - n / 2) - (∫ _r in (1 / 2 : ℝ)..1, -exp (-ηt)) = 0 ∧
    ∫ _r in (1 / 2 : ℝ)..1, (0 - ηt) = (1 / 2) * log (n + 4 * exp (-C₀)) := by
  intro x0 η X R0 R1 Lbar ηt
  have he : 0 < exp (-C₀) := exp_pos _
  have h3 : exp (-(C₀ - log 3)) = 3 * exp (-C₀) := by
    rw [show -(C₀ - log 3) = log 3 + -C₀ by ring, exp_add, exp_log (by norm_num)]
  -- integral of η on [0, s] for s ≤ 1/2
  have hI1 : ∀ s, 0 ≤ s → s ≤ 1 / 2 → ∫ r in (0:ℝ)..s, -exp (-(η r)) = -exp (-C₀) * s := by
    intro s h0 hs
    rw [intervalIntegral.integral_of_le h0, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := fun _ => -exp (-C₀)) fun r hr => ?_]
    · rw [setIntegral_const, Real.volume_real_Ioo_of_le h0, smul_eq_mul]; ring
    · simp only [η, if_pos (lt_of_lt_of_le hr.2 hs)]
  have hI2 : ∫ r in (1/2:ℝ)..1, -exp (-(η r)) = -(3 * exp (-C₀)) * (1 / 2) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      setIntegral_congr_fun measurableSet_Ioc (g := fun _ => -(3 * exp (-C₀))) fun r hr => ?_]
    · rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]; ring
    · simp only [η, if_neg (not_lt.2 hr.1.le), h3]
  have hm : Measurable (fun r => -exp (-(η r))) := by
    have : Measurable η := Measurable.ite measurableSet_Iio measurable_const measurable_const
    exact (Real.measurable_exp.comp this.neg).neg
  have hII : ∀ a b : ℝ, IntervalIntegrable (fun r => -exp (-(η r))) volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (M := 3 * exp (-C₀)) (by simp)
      hm.aestronglyMeasurable (ae_of_all _ fun r => ?_)
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (exp_pos _)]
    by_cases hr : r < 1 / 2
    · simp only [η, if_pos hr]; linarith
    · simp only [η, if_neg hr, h3]; rfl
  have hpos : 0 < n + 4 * exp (-C₀) := by linarith
  have hηt : exp (-ηt) = n + 4 * exp (-C₀) := by
    simp only [ηt, neg_neg, exp_log hpos]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hL : Lbar t = -exp (-C₀) * (1 - t) := by
      simp only [Lbar, intervalIntegral.integral_const, smul_eq_mul]; ring
    refine ⟨?_, ?_, hL⟩
    · by_cases h : t < 1 / 2
      · simp only [R1, R0, if_pos h, x0]; nlinarith [ht.1]
      · simp only [R1, R0, if_neg h, x0]; nlinarith [ht.2]
    · rw [hL]
      by_cases h : t < 1 / 2
      · simp only [R0, if_pos h, x0]; nlinarith
      · simp only [R0, if_neg h]; rfl
  · intro s hs
    have hX : X s = x0 + exp (-C₀) * s := by
      simp only [X, hI1 s hs.1 hs.2.le]; ring
    rw [hX]
    simp only [R0, if_pos hs.2, x0]
    nlinarith [hs.2]
  · have hX : X (1 / 2) = x0 + exp (-C₀) * (1 / 2) := by
      simp only [X, hI1 (1/2) (by norm_num) le_rfl]; ring
    rw [hX]
    simp only [R0, lt_irrefl, if_false, x0]; ring
  · simp only [X]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hII 0 (1/2)) (hII (1/2) 1),
      hI1 (1/2) (by norm_num) le_rfl, hI2]
    simp only [x0]; ring
  · rw [intervalIntegral.integral_const, smul_eq_mul, hηt]
    simp only [x0]; ring
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    simp only [ηt]; ring
end Ex76
end DynPrincipalAgent.HJB



open MeasureTheory Set Filter Topology Real
open scoped NNReal

namespace DynPrincipalAgent.HJB
namespace Q76c

lemma deriv_h' {k : ℝ} (hk : k ≠ 0) : deriv (fun α : ℝ => α ^ 2 / (2 * k)) = fun α => α / k := by
  funext α
  have h : HasDerivAt (fun α : ℝ => α ^ 2 / (2 * k)) ((2 * α) / (2 * k)) α := by
    simpa using (hasDerivAt_pow 2 α).div_const (2 * k)
  rw [h.deriv]; field_simp

/-- Example 7.6: the closed forms `I^h(θ; t, z) = θ z`, `H(θ; t, z) = θ z² / 2`, and
`I^f(θ; t, y) = −ln(−y)` for `y ≤ f(θ; t, C₀) = −e^{−C₀}`. -/
theorem closed_forms (C₀ Λ₀ Λ₁ : ℝ) (ρ : ℝ → ℝ) (θ₀ θ₁ : ℝ) (h0 : 0 < θ₀) (h1 : 0 < θ₁)
    (R c : Bool → ℝ → ℝ) (cP : ℝ → ℝ) :
    let th : Bool → ℝ := fun b => if b then θ₁ else θ₀
    let M : Model Bool :=
      { T := 1, C₀ := C₀, Λ₀ := Λ₀, Λ₁ := Λ₁, ρ := ρ,
        f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
        c := c, cP := cP }
    ∀ (b : Bool) (t : ℝ),
      (∀ z : ℝ, M.Ih b t z = th b * z) ∧
      (∀ z : ℝ, M.H b t z = th b * z ^ 2 / 2) ∧
      (∀ y : ℝ, y ≤ -exp (-C₀) → M.If b t y = -log (-y)) := by
  intro th M b t
  have hth : 0 < th b := by cases b <;> simp [th, h0, h1]
  have hIh : ∀ z : ℝ, M.Ih b t z = th b * z := by
    intro z
    have hd : deriv (M.h b t) = fun α => α / th b := deriv_h' hth.ne'
    have hex : ∃ a, deriv (M.h b t) a = z := ⟨th b * z, by rw [hd]; field_simp⟩
    have key := Function.invFun_eq hex
    unfold Model.Ih
    rw [hd] at key ⊢
    simp only at key
    field_simp at key
    linarith
  refine ⟨hIh, fun z => ?_, fun y hy => ?_⟩
  · unfold Model.H
    rw [hIh]
    show z * (th b * z) - (th b * z) ^ 2 / (2 * th b) = th b * z ^ 2 / 2
    field_simp; ring
  · have hy0 : 0 < -y := lt_of_lt_of_le (exp_pos _) (by linarith)
    have hmem : -log (-y) ∈ Iic C₀ := by
      rw [mem_Iic, neg_le]
      have : exp (-C₀) ≤ -y := by linarith
      calc -C₀ = log (exp (-C₀)) := (log_exp _).symm
        _ ≤ log (-y) := log_le_log (exp_pos _) this
    have hex : ∃ a : Iic M.C₀, (fun η : Iic M.C₀ => M.f b t η) a = y := by
      refine ⟨⟨-log (-y), hmem⟩, ?_⟩
      show -exp (-(-log (-y))) = y
      rw [neg_neg, exp_log hy0]; ring
    have key := Function.invFun_eq hex
    unfold Model.If
    set w := (@Function.invFun (Iic M.C₀) ℝ ⟨⟨M.C₀, mem_Iic.mpr le_rfl⟩⟩ (fun η => M.f b t η) y)
      with hw
    have key' : -exp (-(w : ℝ)) = y := key
    have hexp : exp (-(w : ℝ)) = -y := by linarith
    have := congrArg log hexp
    rw [log_exp] at this
    linarith

end Q76c
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q76d

section Stoch
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma prog_det (𝓕 : Filtration ℝ≥0 mΩ) (g : ℝ → ℝ) (hg : Measurable g) :
    IsStronglyProgressive 𝓕 (fun s (_ : Ω) => g s) := by
  intro i
  exact ((hg.comp (measurable_coe_nnreal_real.comp measurable_subtype_coe)).comp
    measurable_fst).stronglyMeasurable

/-- The zero simple integrand on `[0, T]`. -/
noncomputable def zeroSI (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) :
    SimpleIntegrand 𝓕 P T where
  r := 1
  t := ![0, T]
  mono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  start := by simp
  finish := by simp
  ξ := fun _ _ => 0
  meas := fun _ => stronglyMeasurable_const
  sq := fun _ => by simp

lemma isItoIntegral_zero (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (W : ℝ≥0 → Ω → ℝ) : IsItoIntegral 𝓕 P T W (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨⟨isStronglyProgressive_const 𝓕 (0:ℝ), by simp⟩, stronglyAdapted_const 𝓕 (0:ℝ),
    fun _ => zeroSI 𝓕 P T, ?_, ?_⟩
  · simp [SimpleIntegrand.eval, zeroSI]
  · intro u _
    simp [SimpleIntegrand.integral, zeroSI]

lemma startAt_zero (t : ℝ≥0) : startAt t (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) = fun _ _ => 0 := by
  funext s ω; simp [startAt]

end Stoch

/-- Example 7.6: the deterministic contract `η = C₀ 1_{[0,1/2)} + (C₀ − ln 3) 1_{[1/2,1]}`, `Z = 0` is
admissible for the agent `θ₀` at `(0, x₀)`, and the agent quits at `τ = 1/2`. -/
theorem admissible (C₀ Λ₀ Λ₁ : ℝ) (ρ : ℝ → ℝ) (θ₀ θ₁ : ℝ) (h0 : 0 < θ₀) (h1 : 0 < θ₁)
    (hC : 0 < C₀) (n : ℝ) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) :
    let x0 := -2 * exp (-C₀)
    let th : Bool → ℝ := fun b => if b then θ₁ else θ₀
    let R : Bool → ℝ → ℝ := fun b t =>
      if b then (if t < 1 / 2 then x0 - n * t else 2 * (x0 - n / 2) * (1 - t))
      else (if t < 1 / 2 then x0 + 3 * exp (-C₀) * t else -exp (-C₀) * (1 - t))
    let M : Model Bool :=
      { T := 1, C₀ := C₀, Λ₀ := Λ₀, Λ₁ := Λ₁, ρ := ρ,
        f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
        c := fun _ _ => exp (-C₀), cP := fun _ => 0 }
    let η : ℝ≥0 → Ω → ℝ := fun s _ => if (s : ℝ) < 1 / 2 then C₀ else C₀ - log 3
    M.InAWith S false 0 x0 η (fun _ _ => 0) (fun _ _ => 0) ∧
      ∀ ω, M.hitTime false 0 x0 η (fun _ _ => 0) (fun _ _ => 0) ω = (1 / 2 : ℝ≥0) := by
  intro x0 th R M η
  set ηR : ℝ → ℝ := fun r => if r < 1 / 2 then C₀ else C₀ - log 3 with hηR
  have hcf := Q76c.closed_forms C₀ Λ₀ Λ₁ ρ θ₀ θ₁ h0 h1 R (fun _ _ => exp (-C₀)) (fun _ => 0)
  have hH0 : ∀ r, M.H false r 0 = 0 := fun r => by
    have := (hcf false r).2.1 0
    rw [this]; ring
  have hlog3 : 0 < log 3 := log_pos (by norm_num)
  have hηm : Measurable ηR := Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hdrift : ∀ ω (r : ℝ), 0 ≤ r →
      M.drift false η (fun _ _ => 0) ω r = -exp (-(ηR r)) := by
    intro ω r hr
    unfold Model.drift
    rw [hH0, add_zero]
    show -exp (-(if ((r.toNNReal : ℝ≥0) : ℝ) < 1 / 2 then C₀ else C₀ - log 3)) = _
    rw [Real.coe_toNNReal r hr]
  have hfwd : ∀ ω (s : ℝ≥0), M.fwd false 0 x0 η (fun _ _ => 0) (fun _ _ => 0) s ω =
      x0 - ∫ r in (0:ℝ)..s, -exp (-(ηR r)) := by
    intro ω s
    unfold Model.fwd
    rw [sub_self, add_zero, intervalIntegral.integral_of_le (NNReal.coe_nonneg s), ← integral_Icc_eq_integral_Ioc]
    congr 1
    simp only [NNReal.coe_zero]
    exact setIntegral_congr_fun measurableSet_Icc fun r hr => hdrift ω r hr.1
  have hpaths := Ex76.paths C₀ hC 1 le_rfl
  obtain ⟨-, hp2, hp3, hp4, -⟩ := hpaths
  have hLund : ∀ s : ℝ, M.Lund false s =
      (if s < 1 / 2 then x0 + 3 * exp (-C₀) * s else -exp (-C₀) * (1 - s)) - exp (-C₀) := fun s => rfl
  have hT : ((M.T : ℝ≥0) : ℝ) = 1 := by simp [M]
  refine ⟨⟨?_, ?_, ?_, Eventually.of_forall fun ω => ⟨?_, ?_⟩⟩, fun ω => ?_⟩
  · -- `η ∈ 𝒜^P_0`
    refine ⟨prog_det _ ηR hηm, |C₀| + log 3, fun s _ _ ω => ?_⟩
    show -(|C₀| + log 3) ≤ ηR s ∧ ηR s ≤ C₀
    have := neg_abs_le C₀
    by_cases hs : (s : ℝ) < 1 / 2
    · simp only [hηR, if_pos hs]; constructor <;> linarith
    · simp only [hηR, if_neg hs]; constructor <;> linarith
  · -- `Z = 0 ∈ 𝒜^A_0`
    refine ⟨isStronglyProgressive_const _ (0:ℝ), 0, ?_⟩
    intro s _ _ A _
    simp
  · refine ⟨?_, Eventually.of_forall fun ω => continuousOn_const⟩
    rw [startAt_zero]
    exact isItoIntegral_zero _ _ _ _
  · -- integrable drift
    rw [hT]
    have hm : Measurable (fun r => -exp (-(ηR r))) := (Real.measurable_exp.comp hηm.neg).neg
    have hint : IntegrableOn (fun r => -exp (-(ηR r))) (Icc ((0:ℝ≥0):ℝ) 1) := by
      refine Measure.integrableOn_of_bounded (M := exp (-(C₀ - log 3))) (by simp)
        hm.aestronglyMeasurable (ae_of_all _ fun r => ?_)
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos (exp_pos _)]
      apply exp_le_exp.2
      by_cases hr : r < 1 / 2
      · simp only [hηR, if_pos hr]; linarith
      · simp only [hηR, if_neg hr]; rfl
    refine hint.congr_fun (fun r hr => (hdrift ω r (by simpa using hr.1)).symm) measurableSet_Icc
  · -- terminal condition
    rw [hfwd, hT]
    exact hp4
  · -- quitting time
    have hu : ∀ s : ℝ≥0, s ≤ 1 →
        M.fwd false 0 x0 η (fun _ _ => 0) (fun _ _ => 0) s ω - M.Lund false s =
          (x0 - ∫ r in (0:ℝ)..s, -exp (-(ηR r))) -
            ((if (s : ℝ) < 1 / 2 then x0 + 3 * exp (-C₀) * s else -exp (-C₀) * (1 - s)) -
              exp (-C₀)) := fun s _ => by rw [hfwd, hLund]
    have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    have hhalf1 : (1 / 2 : ℝ≥0) ≤ M.T := by
      rw [← NNReal.coe_le_coe, hhalf, hT]; norm_num
    unfold Model.hitTime
    apply le_antisymm
    · refine hittingBtwn_le_of_mem zero_le hhalf1 ?_
      rw [mem_Iic, hu _ (by rw [← NNReal.coe_le_coe, hhalf]; norm_num), hhalf]
      have := hp3
      linarith
    · rw [hittingBtwn_def]
      simp only
      split_ifs with hex
      · refine le_csInf ?_ fun b hb => ?_
        · obtain ⟨j, hj, hjs⟩ := hex
          exact ⟨j, hj, hjs⟩
        · by_contra hlt
          push Not at hlt
          have hb1 : (b : ℝ) < 1 / 2 := by
            rw [← hhalf]; exact_mod_cast hlt
          have hbT : b ≤ 1 := by
            have := hb.1.2
            rw [← NNReal.coe_le_coe, hT] at this
            exact_mod_cast this
          have hmem := hb.2
          simp only [Set.mem_ofPred_eq, mem_Iic] at hmem
          rw [hu b hbT] at hmem
          have := hp2 b ⟨b.2, hb1⟩
          linarith
      · exact hhalf1

end Q76d
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution (C₀ Λ₀ Λ₁ : ℝ) (ρ : ℝ → ℝ) (θ₀ θ₁ : ℝ) (h0 : 0 < θ₀) (h1 : 0 < θ₁)
    (hC : 0 < C₀) (n : ℝ) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) :
    let x0 := -2 * exp (-C₀)
    let th : Bool → ℝ := fun b => if b then θ₁ else θ₀
    let R : Bool → ℝ → ℝ := fun b t =>
      if b then (if t < 1 / 2 then x0 - n * t else 2 * (x0 - n / 2) * (1 - t))
      else (if t < 1 / 2 then x0 + 3 * exp (-C₀) * t else -exp (-C₀) * (1 - t))
    let M : Model Bool :=
      { T := 1, C₀ := C₀, Λ₀ := Λ₀, Λ₁ := Λ₁, ρ := ρ,
        f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
        c := fun _ _ => exp (-C₀), cP := fun _ => 0 }
    let η : ℝ≥0 → Ω → ℝ := fun s _ => if (s : ℝ) < 1 / 2 then C₀ else C₀ - log 3
    M.InAWith S false 0 x0 η (fun _ _ => 0) (fun _ _ => 0) ∧
      ∀ ω, M.hitTime false 0 x0 η (fun _ _ => 0) (fun _ _ => 0) ω = (1 / 2 : ℝ≥0) :=
  DynPrincipalAgent.HJB.Q76d.admissible C₀ Λ₀ Λ₁ ρ θ₀ θ₁ h0 h1 hC n S
