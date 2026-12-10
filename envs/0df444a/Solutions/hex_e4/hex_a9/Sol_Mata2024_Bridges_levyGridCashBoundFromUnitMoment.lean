-- Prove2me | solution 1 for Mata2024.Bridges.levyGridCashBoundFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:57:21.465419+00:00
-- url     : https://prove2.me/submissions/bc37109c-b856-48c6-ba7c-8fc79fa1e563

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_fe.hex_11.Thm_Noba2021_Bridges_levyIncrementIndependentOfPast
import Theorems.hex_f7.hex_2c.Thm_Mata2024_Bridges_levyIncrementGridMeanFromUnitMoment
import Theorems.hex_49.hex_a9.Thm_Mata2024_Bridges_levyLevelIntegrableFromUnitMoment
import Theorems.hex_d8.hex_04.Thm_Mata2024_Bridges_levySmallTimeMixedMomentFromUnitMoment
import Theorems.hex_a7.hex_a8.Thm_Noba2021_Bridges_cashGridBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) (a x : ℝ) (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d : ℝ≥0, d ≤ 1 → ∃ L R : ℕ → Ω → ℝ,
      (∀ i, Measurable (L i) ∧ Measurable (R i)) ∧
      (∀ ω, Monotone (fun i => L i ω) ∧ Monotone (fun i => R i ω)) ∧
      (∀ i ω, 0 ≤ L i ω ∧ 0 ≤ R i ω ∧
        x + M.X ((i:ℝ≥0)*d) ω-L i ω+R i ω ∈ Icc 0 a) ∧
      ∀ (i T : ℕ), (i:ℝ≥0)*d = T →
        (∫⁻ ω, ENNReal.ofReal (L i ω+R i ω) ∂P) ≤
          ENNReal.ofReal (|x|+a/4+B*(T:ℝ)) := by
  obtain ⟨C,hC,hCb⟩ := Mata2024.Bridges.levySmallTimeMixedMomentFromUnitMoment M hM
  obtain ⟨hlaw,hmean⟩ := Mata2024.Bridges.levyIncrementGridMeanFromUnitMoment M hM
  let k := max 1 (2*a)
  have hk : 0 ≤ k := zero_le_one.trans (le_max_left _ _)
  let m₁ := ∫ ω, M.X 1 ω ∂P
  let B := |m₁|+k*C.toReal/a
  refine ⟨B,add_nonneg (abs_nonneg _) (div_nonneg (mul_nonneg hk ENNReal.toReal_nonneg) ha.le),?_⟩
  intro d hd
  let ι (i : ℕ) : ℝ≥0 := (i:ℝ≥0)*d
  let G : Filtration ℕ mΩ := ⟨fun i => F (ι i),fun _ _ h => F.mono
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) d.coe_nonneg),fun i => F.le (ι i)⟩
  let Y (i : ℕ) (ω : Ω) := x+M.X (ι i) ω
  let m := ∫ ω, M.X d ω ∂P
  let K := k*((d:ℝ)*C.toReal)
  have hι (i : ℕ) : ι (i+1) = ι i+d := by simp [ι,Nat.cast_succ,add_mul]
  have hY : Adapted G Y := fun i => measurable_const.add (M.adapted (ι i))
  have hiY (i : ℕ) : Integrable (Y i) P :=
    (integrable_const x).add (Mata2024.Bridges.levyLevelIntegrableFromUnitMoment M hM (ι i))
  have h₀ (ω : Ω) : Y 0 ω = x := by simp [Y,ι,M.levy.start_zero]
  let Z (i : ℕ) (ω : Ω) := Y (i+1) ω-Y i ω
  have he (i : ℕ) : Z i = (fun ω => M.X (ι i+d) ω-M.X (ι i) ω) := by
    funext ω
    dsimp [Z,Y]
    rw [hι i]
    ring
  have hind (i : ℕ) (g : Ω → ℝ) (hg : Measurable[G i] g) : IndepFun g (Z i) P := by
    rw [he i]
    exact Noba2021.Bridges.levyIncrementIndependentOfPast M (ι i) d g hg
  have hz (i : ℕ) : P.map (Z i) = P.map (M.X d) := by rw [he i]; exact hlaw (ι i) d
  have hmZ (i : ℕ) : Measurable (Z i) :=
    (((hY (i+1)).mono (G.le _) le_rfl).sub ((hY i).mono (G.le i) le_rfl))
  have hmX : Measurable (M.X d) := (M.adapted d).mono (F.le d) le_rfl
  have hmi (i : ℕ) : (∫ ω, Z i ω ∂P) = m := by
    have H := congrArg (fun μ : Measure ℝ => ∫ z, z ∂μ) (hz i)
    rw [integral_map (hmZ i).aemeasurable (f := fun z : ℝ => z) measurable_id.aestronglyMeasurable,
      integral_map hmX.aemeasurable (f := fun z : ℝ => z) measurable_id.aestronglyMeasurable] at H
    exact H
  have hKi (i : ℕ) : (∫ ω, min ((Z i ω)^2) (2*a*|Z i ω|) ∂P) ≤ K := by
    let j (z : ℝ) := min (z^2) (2*a*|z|)
    have hj : Continuous j := by unfold j; fun_prop
    have H := congrArg (fun μ : Measure ℝ => ∫ z, j z ∂μ) (hz i)
    rw [integral_map (hmZ i).aemeasurable hj.measurable.aestronglyMeasurable,
      integral_map hmX.aemeasurable hj.measurable.aestronglyMeasurable] at H
    change (∫ ω, j (Z i ω) ∂P) ≤ _
    rw [H]
    let f (z : ℝ) := min (z^2) |z|
    have hp (z : ℝ) : j z ≤ k*f z := by
      unfold f
      rw [mul_min_of_nonneg _ _ hk]
      apply le_min
      · exact (min_le_left _ _).trans (by have h := le_max_left 1 (2*a); nlinarith [sq_nonneg z])
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    have hjI : Integrable (fun ω => j (M.X d ω)) P := by
      refine ((Mata2024.Bridges.levyLevelIntegrableFromUnitMoment M hM d).abs.const_mul (2*a)).mono'
        (hj.measurable.comp hmX).aestronglyMeasurable ?_
      refine Eventually.of_forall (fun ω => ?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ j (M.X d ω) from le_min (sq_nonneg _) (by positivity))]
      exact min_le_right _ _
    have hfI : Integrable (fun ω => f (M.X d ω)) P := by
      have hf : Continuous f := by unfold f; fun_prop
      refine (Mata2024.Bridges.levyLevelIntegrableFromUnitMoment M hM d).abs.mono'
        (hf.measurable.comp hmX).aestronglyMeasurable ?_
      refine Eventually.of_forall (fun ω => ?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f (M.X d ω) from le_min (sq_nonneg _) (abs_nonneg _))]
      exact min_le_right _ _
    have htob := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hC.ne) (hCb d hd)
    have hreal : (∫ ω, f (M.X d ω) ∂P) ≤ (d:ℝ)*C.toReal := by
      have ho : ENNReal.ofReal (∫ ω, f (M.X d ω) ∂P) = ∫⁻ ω, ENNReal.ofReal (f (M.X d ω)) ∂P :=
        ofReal_integral_eq_lintegral_ofReal hfI (Eventually.of_forall (fun ω => le_min (sq_nonneg _) (abs_nonneg _)))
      have hp0 : 0 ≤ ∫ ω, f (M.X d ω) ∂P := integral_nonneg (fun _ => le_min (sq_nonneg _) (abs_nonneg _))
      change (∫⁻ ω, ENNReal.ofReal (f (M.X d ω)) ∂P).toReal ≤ _ at htob
      rwa [← ho,ENNReal.toReal_ofReal hp0,ENNReal.toReal_mul,ENNReal.coe_toReal] at htob
    refine (integral_mono hjI (hfI.const_mul k) (fun ω => hp _)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hreal hk
  obtain ⟨L,R,hL,hR,hmono,hband,hB⟩ := Noba2021.Bridges.cashGridBound P G Y hY hiY
    a x m K ha h₀ hind hmi hKi
  refine ⟨L,R,fun i => ⟨(hL i).mono (G.le i) le_rfl,(hR i).mono (G.le i) le_rfl⟩,hmono,hband,?_⟩
  intro i T hT
  refine (hB i).trans (ENNReal.ofReal_le_ofReal ?_)
  have heq : (T:ℝ) = (i:ℝ)*(d:ℝ) := by exact_mod_cast hT.symm
  have hE : (i:ℝ)*m = (T:ℝ)*m₁ := by
    rw [← hmean d i,hT]
    simpa only [mul_one] using hmean 1 T
  have hMabs : (i:ℝ)*|m| = (T:ℝ)*|m₁| := by
    simpa only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) T)] using congrArg abs hE
  have H : (i:ℝ)*(a*|m|+K)/a = B*(T:ℝ) := by
    dsimp [K,B]
    rw [mul_add,mul_comm (i:ℝ) (a*|m|),mul_assoc, mul_comm |m| (i:ℝ),hMabs]
    have hh : (i:ℝ)*(k*((d:ℝ)*C.toReal)) = (T:ℝ)*(k*C.toReal) := by
      rw [heq]
      ring
    rw [hh]
    field_simp [ha.ne'] <;> ring
  rw [H]
