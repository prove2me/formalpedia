-- Prove2me | solution 1 for UnstructuredDemand.case1_bias_corrected_limit_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:58:39.234176+00:00
-- url     : https://prove2.me/submissions/b32a6b4d-4687-443e-bec7-93dbf7682579

import Mathlib
import Definitions.hex_bb.hex_7c.Def_UnstructuredDemand_Case1Lin
import Theorems.hex_56.hex_02.Thm_UnstructuredDemand_C1_case1_expansion_explicit
import Theorems.hex_22.hex_4e.Thm_UnstructuredDemand_C1_market_charFun
import Theorems.hex_be.hex_5e.Thm_UnstructuredDemand_C1_micro_charFun
import Theorems.hex_4f.hex_3b.Thm_UnstructuredDemand_S_exists_std_gaussian
import Theorems.hex_31.hex_79.Thm_UnstructuredDemand_S_stable_of_charFun
import Theorems.hex_dd.hex_f8.Thm_UnstructuredDemand_S_stable_slutsky

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.longLine false

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped ENNReal
namespace UnstructuredDemand.C1M
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
lemma norm_cexp_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I)‖ ≤ |a - b| := by
  have h : Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I) =
      Complex.exp ((b : ℂ) * I) * (Complex.exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)
lemma norm_cexp_ofReal_mul_I (a : ℝ) : ‖Complex.exp ((a : ℂ) * I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I a
/-- Dominated convergence to zero with a constant bound. -/
lemma tendsto_integral_zero_of_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : ℕ → Ω → ℂ) (hH : ∀ n, AEStronglyMeasurable (H n) μ) (C : ℝ)
    (hb : ∀ n w, ‖H n w‖ ≤ C) (hlim : ∀ w, Tendsto (fun n => H n w) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, H n w ∂μ) atTop (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence (fun _ => C) hH (integrable_const C)
    (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall hlim)
  simpa using this
/-- Factorization of an integral of a function of two independent random elements. -/
lemma integral_indep_factor (μ : Measure Ω) [IsProbabilityMeasure μ] {γ β : Type*}
    [MeasurableSpace γ] [MeasurableSpace β]
    (V : Ω → γ) (W : Ω → β) (hV : Measurable V) (hW : Measurable W) (hind : IndepFun V W μ)
    (F : γ → β → ℂ) (hF : Measurable (Function.uncurry F)) (C : ℝ) (hFb : ∀ a b, ‖F a b‖ ≤ C) :
    ∫ w, F (V w) (W w) ∂μ = ∫ w, (∫ w', F (V w) (W w') ∂μ) ∂μ := by
  have hmap := hind.map_prod_eq_prod_map_map hV.aemeasurable hW.aemeasurable
  have hG : StronglyMeasurable (fun a => ∫ b, Function.uncurry F (a, b) ∂(μ.map W)) :=
    hF.stronglyMeasurable.integral_prod_right'
  calc ∫ w, F (V w) (W w) ∂μ
      = ∫ p, Function.uncurry F p ∂(μ.map (fun w => (V w, W w))) := by
        rw [integral_map (by fun_prop) hF.aestronglyMeasurable]; rfl
    _ = ∫ p, Function.uncurry F p ∂((μ.map V).prod (μ.map W)) := by rw [hmap]
    _ = ∫ a, ∫ b, Function.uncurry F (a, b) ∂(μ.map W) ∂(μ.map V) := by
        refine integral_prod _ ?_
        exact Integrable.of_bound hF.aestronglyMeasurable C
          (Eventually.of_forall fun p => hFb p.1 p.2)
    _ = ∫ w, ∫ b, Function.uncurry F (V w, b) ∂(μ.map W) ∂μ := by
        rw [integral_map hV.aemeasurable hG.aestronglyMeasurable]
    _ = ∫ w, (∫ w', F (V w) (W w') ∂μ) ∂μ := by
        congr 1; funext w
        rw [integral_map hW.aemeasurable]
        · rfl
        · exact (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
/-- The i.i.d. CLT in characteristic-function form, with `n - τ` summands scaled by `√n`. -/
lemma clt_shift (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ)
    (hY : ∀ s, Measurable (Y s)) (hind : iIndepFun Y μ)
    (hid : ∀ s, IdentDistrib (Y s) (Y 0) μ μ) (h2 : MemLp (Y 0) 2 μ)
    (h0 : μ[Y 0] = 0) (τ : ℕ) (t : ℝ) :
    Tendsto (fun n : ℕ => ∫ w, Complex.exp
        (((t * ((Real.sqrt n)⁻¹ * ∑ s ∈ Finset.range (n - τ), Y s w)) : ℝ) * I) ∂μ)
      atTop (𝓝 ((Real.exp (-(t ^ 2 * Var[Y 0; μ]) / 2) : ℝ) : ℂ)) := by
  set φ := charFun (μ.map (Y 0)) with hφ
  have key : ∀ (n m : ℕ), ∫ w, Complex.exp
      (((t * ((Real.sqrt n)⁻¹ * ∑ s ∈ Finset.range m, Y s w)) : ℝ) * I) ∂μ =
      φ ((Real.sqrt n)⁻¹ * t) ^ m := by
    intro n m
    have hS : AEMeasurable (fun w => ∑ s ∈ Finset.range m, Y s w) μ :=
      (Finset.measurable_sum _ fun s _ => hY s).aemeasurable
    have e1 : ∫ w, Complex.exp
        (((t * ((Real.sqrt n)⁻¹ * ∑ s ∈ Finset.range m, Y s w)) : ℝ) * I) ∂μ =
        charFun (μ.map (fun w => ∑ s ∈ Finset.range m, Y s w)) ((Real.sqrt n)⁻¹ * t) := by
      rw [charFun_apply_real, integral_map hS (by fun_prop)]
      congr 1; funext w; congr 1; push_cast; ring
    rw [e1, (hind.restrict _).charFun_map_fun_finsetSum_eq_prod (fun i _ => (hY i).aemeasurable)]
    rw [Finset.prod_congr rfl (fun s _ => by rw [(hid s).map_eq]), Finset.prod_const,
      Finset.card_range, Pi.pow_apply]
  have hv : 0 ≤ Var[Y 0; μ] := variance_nonneg _ _
  have hclt : Tendsto (fun n : ℕ => φ ((Real.sqrt n)⁻¹ * t) ^ n) atTop
      (𝓝 ((Real.exp (-(t ^ 2 * Var[Y 0; μ]) / 2) : ℝ) : ℂ)) := by
    have hT := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := μ)
      (P' := gaussianReal 0 Var[Y 0; μ].toNNReal) (Y := id) HasLaw.id h2 hind hid
    have h := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hT.tendsto) t
    simp only [ProbabilityMeasure.coe_mk, h0, mul_zero, sub_zero, Measure.map_id,
      charFun_gaussianReal] at h
    have e2 : ∀ n : ℕ, charFun (μ.map (fun ω => (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, Y k ω)) t
        = φ ((Real.sqrt n)⁻¹ * t) ^ n := fun n => charFun_inv_sqrt_mul_sum hind hid
    simp only [e2] at h
    convert h using 2
    rw [Real.coe_toNNReal _ hv]
    push_cast; ring_nf
  have hu : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ * t) atTop (𝓝 0) := by
    rw [← zero_mul t]
    exact .mul_const t (tendsto_inv_atTop_zero.comp <| Real.tendsto_sqrt_atTop.comp <|
      tendsto_natCast_atTop_atTop)
  have hφ1 : Tendsto (fun n : ℕ => φ ((Real.sqrt n)⁻¹ * t)) atTop (𝓝 1) := by
    have hc0 := ((continuous_charFun (μ := μ.map (Y 0))).tendsto 0).comp hu
    have : IsProbabilityMeasure (μ.map (Y 0)) := Measure.isProbabilityMeasure_map (hY 0).aemeasurable
    rw [charFun_zero, probReal_univ] at hc0
    rw [hφ]; exact hc0
  have hdiff : Tendsto (fun n : ℕ => φ ((Real.sqrt n)⁻¹ * t) ^ (n - τ) -
      φ ((Real.sqrt n)⁻¹ * t) ^ n) atTop (𝓝 0) := by
    have hτ : Tendsto (fun n : ℕ => 1 - φ ((Real.sqrt n)⁻¹ * t) ^ τ) atTop (𝓝 0) := by
      have := (hφ1.pow τ)
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub this
    rw [tendsto_zero_iff_norm_tendsto_zero] at hτ ⊢
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hτ
    filter_upwards [eventually_ge_atTop τ] with n hn
    have hle : ‖φ ((Real.sqrt n)⁻¹ * t)‖ ≤ 1 := by
      have : IsProbabilityMeasure (μ.map (Y 0)) :=
        Measure.isProbabilityMeasure_map (hY 0).aemeasurable
      exact norm_charFun_le_one _
    have : φ ((Real.sqrt n)⁻¹ * t) ^ (n - τ) - φ ((Real.sqrt n)⁻¹ * t) ^ n =
        φ ((Real.sqrt n)⁻¹ * t) ^ (n - τ) * (1 - φ ((Real.sqrt n)⁻¹ * t) ^ τ) := by
      have hp : φ ((Real.sqrt n)⁻¹ * t) ^ n =
          φ ((Real.sqrt n)⁻¹ * t) ^ (n - τ) * φ ((Real.sqrt n)⁻¹ * t) ^ τ := by
        rw [← pow_add, Nat.sub_add_cancel hn]
      rw [hp]; ring
    rw [this, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hle)
  have := hdiff.add hclt
  simp only [sub_add_cancel, zero_add] at this
  exact this.congr (fun n => (key n (n - τ)).symm)
end UnstructuredDemand.C1M
open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped ENNReal
namespace UnstructuredDemand.C1M
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dz dMarket : ℕ}
/-- The centred market summand at frozen weights `c`. -/
noncomputable def xi (kf : (Fin dMarket → ℝ) → ℝ) (mf : (Fin dMarket → ℝ) → Fin dz → ℝ)
    (κ0 : ℝ) (c : Fin dz → ℝ) (y : Fin dMarket → ℝ) : ℝ :=
  kf y - κ0 - ∑ j, c j * mf y j
lemma measurable_xi (kf : (Fin dMarket → ℝ) → ℝ) (mf : (Fin dMarket → ℝ) → Fin dz → ℝ)
    (hkf : Measurable kf) (hmf : Measurable mf) (κ0 : ℝ) :
    Measurable (fun p : (Fin dz → ℝ) × (Fin dMarket → ℝ) => xi kf mf κ0 p.1 p.2) := by
  unfold xi
  have h1 : ∀ j : Fin dz, Measurable (fun p : (Fin dz → ℝ) × (Fin dMarket → ℝ) => p.1 j * mf p.2 j) :=
    fun j => ((measurable_pi_apply j).comp measurable_fst).mul
      ((measurable_pi_apply j).comp (hmf.comp measurable_snd))
  exact ((hkf.comp measurable_snd).sub_const κ0).sub (Finset.measurable_sum _ fun j _ => h1 j)
/-- Mean and variance of the frozen summand. -/
lemma xi_moments (μ : Measure Ω) [IsProbabilityMeasure μ]
    (kf : (Fin dMarket → ℝ) → ℝ) (mf : (Fin dMarket → ℝ) → Fin dz → ℝ)
    (hkf : Measurable kf) (hmf : Measurable mf) (X0 : Ω → Fin dMarket → ℝ) (hX0 : Measurable X0)
    (hk2 : MemLp (fun w => kf (X0 w)) 2 μ) (hm2 : ∀ j, MemLp (fun w => mf (X0 w) j) 2 μ)
    (hm0 : ∀ j, ∫ w, mf (X0 w) j ∂μ = 0) (c : Fin dz → ℝ) :
    MemLp (fun w => xi kf mf (∫ w, kf (X0 w) ∂μ) c (X0 w)) 2 μ ∧
    ∫ w, xi kf mf (∫ w, kf (X0 w) ∂μ) c (X0 w) ∂μ = 0 ∧
    Var[fun w => xi kf mf (∫ w, kf (X0 w) ∂μ) c (X0 w); μ] =
      Var[fun w => kf (X0 w); μ] + ∑ j, c j * ∑ l, (∫ w, mf (X0 w) j * mf (X0 w) l ∂μ) * c l
        - 2 * ∑ j, c j * ∫ w, kf (X0 w) * mf (X0 w) j ∂μ := by
  set κ0 := ∫ w, kf (X0 w) ∂μ with hκ
  set a : Ω → ℝ := fun w => kf (X0 w) - κ0 with ha
  set b : Fin dz → Ω → ℝ := fun j w => mf (X0 w) j with hb
  have ha2 : MemLp a 2 μ := hk2.sub (memLp_const κ0)
  have hxi_eq : (fun w => xi kf mf κ0 c (X0 w)) = fun w => a w - ∑ j, c j * b j w := by
    funext w; simp [xi, ha, hb]
  have hmem : MemLp (fun w => xi kf mf κ0 c (X0 w)) 2 μ := by
    rw [hxi_eq]
    exact ha2.sub (memLp_finsetSum _ fun j _ => (hm2 j).const_mul (c j))
  have hint1 : ∀ j, Integrable (b j) μ := fun j => (hm2 j).integrable one_le_two
  have hk1 : Integrable (fun w => kf (X0 w)) μ := hk2.integrable one_le_two
  have hmean : ∫ w, xi kf mf κ0 c (X0 w) ∂μ = 0 := by
    rw [hxi_eq, integral_sub (ha2.integrable one_le_two)
      (integrable_finsetSum _ fun j _ => (hint1 j).const_mul (c j)),
      integral_finsetSum _ fun j _ => (hint1 j).const_mul (c j)]
    simp only [integral_const_mul, ha, hb, hm0, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [integral_sub hk1 (integrable_const κ0)]
    simp [hκ]
  refine ⟨hmem, hmean, ?_⟩
  have hab : ∀ j, Integrable (fun w => a w * b j w) μ := fun j => ha2.integrable_mul (hm2 j)
  have hbb : ∀ j l, Integrable (fun w => b j w * b l w) μ := fun j l =>
    (hm2 j).integrable_mul (hm2 l)
  have hpt : ∀ w, (a w - ∑ j, c j * b j w) ^ 2 =
      a w ^ 2 - 2 * ∑ j, c j * (a w * b j w) + ∑ j, c j * ∑ l, (b j w * b l w) * c l := by
    intro w
    have e1 : 2 * a w * ∑ j, c j * b j w = 2 * ∑ j, c j * (a w * b j w) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : (∑ j, c j * b j w) ^ 2 = ∑ j, c j * ∑ l, (b j w * b l w) * c l := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [sub_sq, e1, e2]
  rw [variance_eq_integral hmem.aestronglyMeasurable.aemeasurable, hmean]
  simp only [sub_zero]
  have hxw : ∀ w, xi kf mf κ0 c (X0 w) = a w - ∑ j, c j * b j w := fun w => congrFun hxi_eq w
  simp only [hxw, hpt]
  have iA : Integrable (fun w => 2 * ∑ j, c j * (a w * b j w)) μ :=
    (integrable_finsetSum _ fun j _ => (hab j).const_mul (c j)).const_mul 2
  have iB : Integrable (fun w => ∑ j, c j * ∑ l, (b j w * b l w) * c l) μ :=
    integrable_finsetSum _ fun j _ =>
      (integrable_finsetSum _ fun l _ => (hbb j l).mul_const (c l)).const_mul (c j)
  have iS : Integrable (fun w => a w ^ 2 - 2 * ∑ j, c j * (a w * b j w)) μ :=
    ha2.integrable_sq.sub iA
  rw [integral_add iS iB, integral_sub ha2.integrable_sq iA,
    integral_const_mul, integral_finsetSum _ fun j _ => (hab j).const_mul (c j),
    integral_finsetSum _ fun j _ =>
      (integrable_finsetSum _ fun l _ => (hbb j l).mul_const (c l)).const_mul (c j)]
  have hvar : Var[fun w => kf (X0 w); μ] = ∫ w, a w ^ 2 ∂μ := by
    have hm : AEMeasurable (fun w => kf (X0 w)) μ := (hkf.comp hX0).aemeasurable
    rw [variance_eq_integral hm]
  have hK : ∀ j, ∫ w, a w * b j w ∂μ = ∫ w, kf (X0 w) * mf (X0 w) j ∂μ := by
    intro j
    have : (fun w => a w * b j w) = fun w => kf (X0 w) * mf (X0 w) j - κ0 * mf (X0 w) j := by
      funext w; simp [ha, hb]; ring
    have i1 : Integrable (fun w => kf (X0 w) * mf (X0 w) j) μ := hk2.integrable_mul (hm2 j)
    have i2 : Integrable (fun w => κ0 * mf (X0 w) j) μ := (hm2 j).integrable one_le_two |>.const_mul κ0
    rw [this, integral_sub i1 i2, integral_const_mul, hm0 j, mul_zero, sub_zero]
  rw [hvar]
  have e3 : ∑ j, ∫ w, c j * (a w * b j w) ∂μ = ∑ j, c j * ∫ w, kf (X0 w) * mf (X0 w) j ∂μ :=
    Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, hK]
  have e4 : ∑ j, ∫ w, c j * ∑ l, b j w * b l w * c l ∂μ =
      ∑ j, c j * ∑ l, (∫ w, mf (X0 w) j * mf (X0 w) l ∂μ) * c l := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun l _ => (hbb j l).mul_const (c l)]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [integral_mul_const]
  rw [e3, e4]; ring
end UnstructuredDemand.C1M
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.P2
lemma quadForm_smul_vec {k : ℕ} (A : Mat k k) (c : ℝ) (x : Vec k) :
    quadForm A (c • x) = c ^ 2 * quadForm A x := by
  unfold quadForm
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
/-- A positive bottom Rayleigh quotient gives positive definiteness. -/
lemma quad_pos_of_minEigenvalue {k : ℕ} (A : Mat k k) (ε : ℝ) (hε : 0 < ε)
    (h : ε ≤ minEigenvalue A) (x : Vec k) (hx : x ≠ 0) : 0 < quadForm A x := by
  have hbdd : BddBelow {r : ℝ | ∃ x : Vec k, ‖x‖ = 1 ∧ r = quadForm A x} := by
    by_contra hb
    have := Real.sInf_of_not_bddBelow hb
    unfold minEigenvalue at h
    rw [this] at h; linarith
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hmem : quadForm A (‖x‖⁻¹ • x) ∈ {r : ℝ | ∃ x : Vec k, ‖x‖ = 1 ∧ r = quadForm A x} :=
    ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne'], rfl⟩
  have h1 := csInf_le hbdd hmem
  unfold minEigenvalue at h
  rw [quadForm_smul_vec] at h1
  have h2 : 0 < (‖x‖⁻¹) ^ 2 * quadForm A x := lt_of_lt_of_le hε (h.trans h1)
  have h3 : 0 < (‖x‖⁻¹) ^ 2 := by positivity
  exact pos_of_mul_pos_right h2 h3.le
lemma quad_nonneg_of_pos {k : ℕ} (A : Mat k k) (hpos : ∀ x : Vec k, x ≠ 0 → 0 < quadForm A x)
    (x : Vec k) : 0 ≤ quadForm A x := by
  by_cases hx : x = 0
  · simp [hx, quadForm]
  · exact (hpos x hx).le
end UnstructuredDemand.P2
namespace UnstructuredDemand.C1
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
lemma memLp_two_of_env (μ : Measure Ω) [IsProbabilityMeasure μ] (f D : Ω → ℝ)
    (hf : AEStronglyMeasurable f μ) (hD : Integrable (fun w => Real.rpow |D w| 4) μ)
    (hb : ∀ᵐ w ∂μ, |f w| ≤ D w) : MemLp f 2 μ := by
  have hm : AEStronglyMeasurable (fun w => |D w|) μ := by
    have h1 := hD.aestronglyMeasurable
    have hc : Continuous (fun t : ℝ => Real.rpow t (4 : ℝ)⁻¹) :=
      Real.continuous_rpow_const (by norm_num)
    refine (hc.comp_aestronglyMeasurable h1).congr (Eventually.of_forall fun w => ?_)
    exact Real.rpow_rpow_inv (abs_nonneg _) (by norm_num)
  have h4 : MemLp (fun w => |D w|) (ENNReal.ofReal 4) μ := by
    rw [← integrable_norm_rpow_iff hm (by simp) ENNReal.ofReal_ne_top]
    refine hD.congr (Eventually.of_forall fun w => ?_)
    simp [abs_abs]
  have hf4 : MemLp f (ENNReal.ofReal 4) μ := by
    refine h4.of_le hf ?_
    filter_upwards [hb] with w hw
    simp only [Real.norm_eq_abs, abs_abs]
    exact hw.trans (le_abs_self _)
  refine hf4.mono_exponent ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
end UnstructuredDemand.C1
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.C1
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
lemma nondeg_q (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hY : Measurable Y)
    (hL2 : MemLp Y 2 μ) (h0 : ∫ w, Y w ∂μ = 0) (hpos : 0 < ∫ w, Y w ^ 2 ∂μ) :
    0 < μ {w | Y w ≤ 0} ∧ μ {w | Y w ≤ 0} < 1 := by
  constructor
  · rw [pos_iff_ne_zero]
    intro h
    have hp : ∀ᵐ w ∂μ, 0 < Y w := by
      rw [ae_iff]; simpa [not_lt] using h
    have : 0 < ∫ w, Y w ∂μ := by
      rw [integral_pos_iff_support_of_nonneg_ae (hp.mono fun w hw => hw.le)
        (hL2.integrable (by norm_num))]
      have hsupp : Function.support Y =ᵐ[μ] (Set.univ : Set Ω) := by
        filter_upwards [hp] with w hw
        show (w ∈ Function.support Y) = (w ∈ Set.univ)
        simp [Function.mem_support, hw.ne']
      rw [measure_congr hsupp]; simp
    linarith
  · refine lt_of_le_of_ne prob_le_one fun h => ?_
    have hle : ∀ᵐ w ∂μ, Y w ≤ 0 := by
      have hm : MeasurableSet {w | Y w ≤ 0} := measurableSet_le hY measurable_const
      have : μ {w | Y w ≤ 0}ᶜ = 0 := by rw [prob_compl_eq_zero_iff hm]; exact h
      rw [ae_iff]; rw [Set.compl_ofPred] at this; simpa [not_le] using this
    have hz : (fun w => -Y w) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hle.mono fun w hw => by simpa using hw)
        (hL2.integrable (by norm_num)).neg).1 (by
          show ∫ w, -Y w ∂μ = 0
          rw [integral_neg, h0, neg_zero])
    have : ∫ w, Y w ^ 2 ∂μ = 0 := by
      rw [integral_eq_zero_of_ae]
      filter_upwards [hz] with w hw
      simp only [Pi.zero_apply, neg_eq_zero] at hw
      simp [hw]
    linarith
/-- Setup facts for the market variables. -/
lemma market_setup (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA1 : Case1Assumption1 E μ) :
    ∃ (kf : (Fin dMarket → ℝ) → ℝ) (mf : (Fin dMarket → ℝ) → Fin dz → ℝ),
      Measurable kf ∧ Measurable mf ∧
      (∀ i w, E.marketK i E.γ0 w = kf (E.marketState i w)) ∧
      (∀ i w, E.aggregateMoment i E.γ0 w = mf (E.marketState i w)) ∧
      MemLp (fun w => kf (E.marketState 0 w)) 2 μ ∧
      (∀ j, MemLp (fun w => mf (E.marketState 0 w) j) 2 μ) ∧
      (∀ j, ∫ w, mf (E.marketState 0 w) j ∂μ = 0) := by
  obtain ⟨-, -, -, -, hγΓ, -, -, ⟨hXm, hXind, hXid, kFun, mFun, hfm, hrep⟩, hmean,
    -, -, -, -, -, -, -, ⟨N, -, hγN, -, ⟨Dk, hDk⟩, ⟨Dm, hDm⟩, -⟩, -⟩ := hA1
  set X := E.marketState with hXdef
  set kf : (Fin dMarket → ℝ) → ℝ := kFun E.γ0 with hkfdef
  set mf : (Fin dMarket → ℝ) → Fin dz → ℝ := mFun E.γ0 with hmfdef
  have hkf : Measurable kf := (hfm E.γ0 hγΓ).1
  have hmf : Measurable mf := (hfm E.γ0 hγΓ).2
  have hk : ∀ i w, E.marketK i E.γ0 w = kf (X i w) := fun i w => (hrep i E.γ0 w).1
  have hm : ∀ i w, E.aggregateMoment i E.γ0 w = mf (X i w) := fun i w => (hrep i E.γ0 w).2
  refine ⟨kf, mf, hkf, hmf, hk, hm, ?_, ?_, ?_⟩
  · refine UnstructuredDemand.C1.memLp_two_of_env μ _ (Dk 0)
      (hkf.comp (hXm 0)).aestronglyMeasurable (hDk 0).1 ?_
    filter_upwards [(hDk 0).2] with w hw
    have h := (hw.2.2 E.γ0 hγN).1
    simp only [pi_norm_const, Real.norm_eq_abs] at h
    rw [← hk 0 w]; exact h
  · intro j
    refine UnstructuredDemand.C1.memLp_two_of_env μ _ (Dm 0)
      ((measurable_pi_apply j).comp (hmf.comp (hXm 0))).aestronglyMeasurable (hDm 0).1 ?_
    filter_upwards [(hDm 0).2] with w hw
    have h := (hw.2.2 E.γ0 hγN).1
    rw [← hm 0 w]
    exact (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (E.aggregateMoment 0 E.γ0 w) j :
      |E.aggregateMoment 0 E.γ0 w j| ≤ ‖E.aggregateMoment 0 E.γ0 w‖).trans h
  · intro j
    have := congrFun hmean j
    simp only [case1AggregateMean, Pi.zero_apply] at this
    simpa [hm] using this
lemma marketVar_nonneg (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA1 : Case1Assumption1 E μ) (c0 : Vec dz) :
    0 ≤ marketVar E μ c0 := by
  obtain ⟨kf, mf, hkf, hmf, hk, hm, hk2, hm2, hm0⟩ := market_setup E μ hA1
  have hXm : Measurable (E.marketState 0) := hA1.2.2.2.2.2.2.2.1.1 0
  have hmean : case1AggregateMean E μ = 0 := hA1.2.2.2.2.2.2.2.2.1
  have eV : marketVar E μ c0 = Var[fun w' => UnstructuredDemand.C1M.xi kf mf
      (∫ w, kf (E.marketState 0 w) ∂μ) c0 (E.marketState 0 w'); μ] := by
    rw [(UnstructuredDemand.C1M.xi_moments μ kf mf hkf hmf (E.marketState 0) hXm hk2 hm2 hm0
      c0).2.2]
    have hmean' : ∀ j, case1AggregateMean E μ j = 0 := fun j => congrFun hmean j
    have hvk : E.marketK 0 E.γ0 = fun w => kf (E.marketState 0 w) := funext fun w => hk 0 w
    unfold marketVar quadForm
    simp only [dotProduct, Matrix.mulVec, case1V, case1K, hmean', sub_zero, hvk, hm]
  rw [eV]; exact variance_nonneg _ _
/-- A standard Gaussian built from the non-microdata markets, independent of `ℳ`. -/
lemma exists_gauss_indep (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA1 : Case1Assumption1 E μ) :
    ∃ G : Ω → ℝ, Measurable G ∧ μ.map G = gaussianReal 0 1 ∧
      Indep E.conditioning (MeasurableSpace.comap G inferInstance) μ := by
  obtain ⟨kf, mf, hkf, hmf, hk, hm, hk2, hm2, hm0⟩ := market_setup E μ hA1
  obtain ⟨-, hdz, -, -, -, -, -, ⟨hXm, hXind, hXid, -⟩, hmean,
    -, -, -, hIndep, -, -, -, -, -, -, hVpd, -⟩ := hA1
  set X := E.marketState with hXdef
  set j0 : Fin dz := ⟨0, hdz⟩
  have hfm : Measurable (fun x : Fin dMarket → ℝ => mf x j0) := (measurable_pi_apply j0).comp hmf
  set Y : ℕ → Ω → ℝ := fun k w => mf (X (τ + k) w) j0 with hY
  have hYm : ∀ k, Measurable (Y k) := fun k => hfm.comp (hXm _)
  have hYind : iIndepFun Y μ := by
    have h1 : iIndepFun (fun k => X (τ + k)) μ :=
      hXind.precomp (fun a b h => by simpa using h)
    exact h1.comp (fun _ => fun x => mf x j0) (fun _ => hfm)
  have hXτ : ∀ k, IdentDistrib (X (τ + k)) (X 0) μ μ := fun k => (hXid (τ + k)).symm
  have hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ := fun k =>
    ((hXτ k).trans (hXτ 0).symm).comp hfm
  have hY0 : IdentDistrib (Y 0) (fun w => mf (X 0 w) j0) μ μ := (hXτ 0).comp hfm
  have hL2 : MemLp (Y 0) 2 μ := hY0.symm.memLp_snd (hm2 j0)
  have h0 : ∫ w, Y 0 w ∂μ = 0 := by rw [hY0.integral_eq]; exact hm0 j0
  have hsq : ∫ w, Y 0 w ^ 2 ∂μ = case1V E μ j0 j0 := by
    have := (hY0.comp (measurable_id.pow_const 2)).integral_eq
    simp only [Function.comp_def, id] at this
    rw [this]
    have hmean' : case1AggregateMean E μ j0 = 0 := congrFun hmean j0
    simp only [case1V, hmean', sub_zero, hm, sq]
  have hpos : 0 < ∫ w, Y 0 w ^ 2 ∂μ := by
    rw [hsq]
    have := hVpd.2 (Pi.single j0 1) (by simp)
    simpa [quadForm, Matrix.mulVec, dotProduct, Pi.single_apply] using this
  obtain ⟨hq0, hq1⟩ := nondeg_q μ (Y 0) (hYm 0) hL2 h0 hpos
  obtain ⟨G, hGm', hGlaw⟩ := UnstructuredDemand.S.exists_std_gaussian μ Y hYm hYind hYid 0 hq0 hq1
  have hYle : (⨆ k, MeasurableSpace.comap (Y k) inferInstance) ≤
      ⨆ s : ℕ, MeasurableSpace.comap (E.marketState (τ + s)) inferInstance := by
    refine iSup_le fun k => le_trans ?_ (le_iSup _ k)
    exact (hfm.comp (comap_measurable (E.marketState (τ + k)))).comap_le
  have hGm : Measurable G := hGm'.mono (iSup_le fun k => (hYm k).comap_le) le_rfl
  refine ⟨G, hGm, hGlaw, ?_⟩
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hIndep le_sup_left)
    (hGm'.comap_le.trans hYle)
section meas
variable (E : Case1Experiment Ω dγ dz dm dMarket τ)
lemma meas_microLin (hA1m : ∀ t i, Measurable (E.microObs t i))
    (hmod : ∀ t, Measurable[E.conditioning] (E.microModel t E.γ0))
    (d : Ω → Fin τ → Vec dm) (hd : ∀ t, Measurable[E.conditioning] (fun w ↦ d w t)) (n : ℕ) :
    Measurable[E.conditioning ⊔
      ⨆ p : Fin τ × ℕ, MeasurableSpace.comap (E.microObs p.1 p.2) inferInstance]
      (microLin E d n) := by
  set 𝒢 : MeasurableSpace Ω := E.conditioning ⊔
      ⨆ p : Fin τ × ℕ, MeasurableSpace.comap (E.microObs p.1 p.2) inferInstance
  have h1 : ∀ t (i : ℕ), Measurable[𝒢] (E.microObs t i) := fun t i =>
    (comap_measurable (E.microObs t i)).mono
      ((le_iSup (fun p : Fin τ × ℕ => MeasurableSpace.comap (E.microObs p.1 p.2) inferInstance)
        (t, i)).trans le_sup_right) le_rfl
  have h2 : ∀ t, Measurable[𝒢] (E.microModel t E.γ0) := fun t => (hmod t).mono le_sup_left le_rfl
  have h3 : ∀ t, Measurable[𝒢] (fun w ↦ d w t) := fun t => (hd t).mono le_sup_left le_rfl
  have hbar : ∀ t, Measurable[𝒢] (fun w => microBar E n t w) := by
    intro t
    unfold microBar vecMean
    have := (Finset.measurable_sum (f := fun (i : Fin (E.microN t n)) w => E.microObs t i w)
      Finset.univ fun i _ => h1 t i).const_smul (((E.microN t n : ℕ) : ℝ)⁻¹)
    exact this
  have hterm : ∀ t, Measurable[𝒢] (fun w => dotProduct (d w t) (microBar E n t w - E.microModel t E.γ0 w)) := by
    intro t
    unfold dotProduct
    refine Finset.measurable_sum _ fun j _ => ?_
    exact ((measurable_pi_apply j).comp (h3 t)).mul
      ((measurable_pi_apply j).comp ((hbar t).sub (h2 t)))
  unfold microLin
  exact (Finset.measurable_sum _ fun t _ => hterm t).const_mul _
end meas
/-- Assembly of Proposition 1 from the micro conditional CLT. -/
theorem g1_assembled (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA1 : Case1Assumption1 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (inversePowerRate (1 / 4)))
    (hmicroCF : ∀ (d : Ω → Fin τ → Vec dm), (∀ t, Measurable[E.conditioning] (fun w ↦ d w t)) →
      ∀ (Φ : Ω → ℂ), Measurable[E.conditioning] Φ → (∀ w, ‖Φ w‖ ≤ 1) → ∀ t : ℝ,
      Tendsto (fun n => ∫ w, Φ w * Complex.exp (((t * microLin E d n w : ℝ) : ℂ) * Complex.I) ∂μ)
        atTop (𝓝 (∫ w, Φ w * ((Real.exp (-(t ^ 2 * microVar E d w) / 2) : ℝ) : ℂ) ∂μ))) :
    ∃ Z v : Ω → ℝ,
      StableInDistribution_v2 μ E.conditioning
        (fun n w ↦ Real.sqrt n * (case1BiasCorrected E n w - case1Kappa0 E μ)) Z ∧
      IsZeroMeanMixedGaussian_v2 μ E.conditioning Z v ∧
      v =ᵐ[μ] case1Variance E μ := by
  obtain ⟨c, d, ⟨hc, hd, -⟩, hexp, hvar⟩ := case1_expansion_explicit E μ hA1 hγ
  obtain ⟨G, hGm, hGlaw, hGind⟩ := exists_gauss_indep E μ hA1
  obtain ⟨kf, mf, hkf, hmf, hk, hm, -, -, -⟩ := market_setup E μ hA1
  have hA1' := hA1
  obtain ⟨-, -, -, -, hγΓ, -, -, ⟨hXm, -⟩, -, ⟨dχ, χ, hχ, hcond⟩, hmicro, -, -, hmod, hcov,
    -, -, -, -, -, ε, hε, hεae, hr⟩ := hA1'
  have hℳle : E.conditioning ≤ mΩ := by
    rw [hcond]
    exact iSup_le fun t => (hχ.comp (hXm t)).comap_le
  set cv := case1ClassVariance E μ c d with hcvdef
  have hcv : ∀ w, cv w = marketVar E μ (c w) + microVar E d w := fun w => rfl
  have hcm : ∀ i, Measurable[E.conditioning] (fun w => c w i) := fun i => (measurable_pi_apply i).comp hc
  have hmVm : Measurable[E.conditioning] (fun w => marketVar E μ (c w)) := by
    unfold marketVar quadForm dotProduct Matrix.mulVec dotProduct
    refine (measurable_const.add (Finset.measurable_sum _ fun i _ => (hcm i).mul
      (Finset.measurable_sum _ fun j _ => measurable_const.mul (hcm j)))).sub
      (measurable_const.mul (Finset.measurable_sum _ fun i _ => (hcm i).mul measurable_const))
  have hμVm : Measurable[E.conditioning] (microVar E d) := by
    unfold microVar quadForm dotProduct Matrix.mulVec dotProduct
    refine Finset.measurable_sum _ fun t _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp (hd t)).mul ?_
    exact Finset.measurable_sum _ fun j _ => (hcov t i j).mul ((measurable_pi_apply j).comp (hd t))
  have hcvm : Measurable[E.conditioning] cv := by
    have : cv = fun w => marketVar E μ (c w) + microVar E d w := funext hcv
    rw [this]; exact hmVm.add hμVm
  have hmV0 : ∀ w, 0 ≤ marketVar E μ (c w) := fun w => marketVar_nonneg E μ hA1 (c w)
  have hμV0 : ∀ᵐ w ∂μ, 0 ≤ microVar E d w := by
    filter_upwards [hεae] with w hw
    unfold microVar
    refine Finset.sum_nonneg fun t _ => mul_nonneg (hr t).1.le ?_
    exact UnstructuredDemand.P2.quad_nonneg_of_pos _
      (fun x hx => UnstructuredDemand.P2.quad_pos_of_minEigenvalue _ ε hε (hw.1 t) x hx) _
  set v : Ω → ℝ := fun w => max (cv w) 0 with hvdef
  have hvm : Measurable[E.conditioning] v := hcvm.max measurable_const
  have hv0 : ∀ w, 0 ≤ v w := fun w => le_max_right _ _
  have hvcv : v =ᵐ[μ] cv := by
    filter_upwards [hμV0] with w hw
    simp only [hvdef]
    exact max_eq_left (by rw [hcv]; linarith [hmV0 w])
  set M : ℕ → Ω → ℝ := fun n w => marketLin E μ c n w with hMdef
  set U : ℕ → Ω → ℝ := fun n w => microLin E d n w with hUdef
  set Xn : ℕ → Ω → ℝ := fun n w => M n w + U n w with hXndef
  have hUm : ∀ n, Measurable[E.conditioning ⊔
      ⨆ p : Fin τ × ℕ, MeasurableSpace.comap (E.microObs p.1 p.2) inferInstance] (U n) :=
    fun n => meas_microLin E hmicro (fun t => hmod t E.γ0 hγΓ) d hd n
  have h𝒢le : E.conditioning ⊔
      ⨆ p : Fin τ × ℕ, MeasurableSpace.comap (E.microObs p.1 p.2) inferInstance ≤ mΩ :=
    sup_le hℳle (iSup_le fun p => (hmicro p.1 p.2).comap_le)
  have hMm : ∀ n, Measurable (M n) := by
    intro n
    have hcm' : ∀ i, Measurable (fun w => c w i) := fun i => (hcm i).mono hℳle le_rfl
    simp only [hMdef]
    unfold marketLin scalarMean dotProduct
    refine measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_))
    simp only [hk, hm]
    exact ((hkf.comp (hXm _)).sub_const _).sub (Finset.measurable_sum _ fun j _ =>
      (hcm' j).mul ((measurable_pi_apply j).comp (hmf.comp (hXm _))))
  have hXmeas : ∀ n, AEMeasurable (Xn n) μ := fun n =>
    ((hMm n).add ((hUm n).mono h𝒢le le_rfl)).aemeasurable
  have hcf : ∀ A : Set Ω, MeasurableSet[E.conditioning] A → ∀ t : ℝ,
      Tendsto (fun n => ∫ w in A, Complex.exp (((t * Xn n w : ℝ) : ℂ) * Complex.I) ∂μ) atTop
        (𝓝 (∫ w in A, ((Real.exp (-(v w * t ^ 2) / 2) : ℝ) : ℂ) ∂μ)) := by
    intro A hA t
    have hAm : MeasurableSet A := hℳle _ hA
    set Ψ : ℕ → Ω → ℂ := fun n => A.indicator
      (fun w => Complex.exp (((t * U n w : ℝ) : ℂ) * Complex.I)) with hΨdef
    have hΨm : ∀ n, Measurable[E.conditioning ⊔
        ⨆ p : Fin τ × ℕ, MeasurableSpace.comap (E.microObs p.1 p.2) inferInstance] (Ψ n) := by
      intro n
      refine Measurable.indicator ?_ (le_sup_left (a := E.conditioning) _ hA)
      exact ((Complex.measurable_ofReal.comp ((hUm n).const_mul t)).mul_const _).cexp
    have hΨb : ∀ n w, ‖Ψ n w‖ ≤ 1 := by
      intro n w
      simp only [hΨdef, Set.indicator]
      split_ifs
      · rw [Complex.norm_exp_ofReal_mul_I]
      · simp
    have hMk := market_charFun E μ hA1 c hc t Ψ hΨm hΨb
    set Φ : Ω → ℂ := A.indicator
      (fun w => ((Real.exp (-(t ^ 2 * marketVar E μ (c w)) / 2) : ℝ) : ℂ)) with hΦdef
    have hΦm : Measurable[E.conditioning] Φ := by
      refine Measurable.indicator ?_ hA
      exact Complex.measurable_ofReal.comp ((hmVm.const_mul (t ^ 2)).neg.div_const 2).exp
    have hΦb : ∀ w, ‖Φ w‖ ≤ 1 := by
      intro w
      simp only [hΦdef, Set.indicator]
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        have := hmV0 w
        have : 0 ≤ t ^ 2 * marketVar E μ (c w) := mul_nonneg (sq_nonneg t) this
        linarith
      · simp
    have hMi := hmicroCF d hd Φ hΦm hΦb t
    have e1 : ∀ n, ∫ w in A, Complex.exp (((t * Xn n w : ℝ) : ℂ) * Complex.I) ∂μ =
        ∫ w, Ψ n w * Complex.exp (((t * marketLin E μ c n w : ℝ) : ℂ) * Complex.I) ∂μ := by
      intro n
      rw [← integral_indicator hAm]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ A
      · simp only [hΨdef, Set.indicator_of_mem hw, ← Complex.exp_add]
        congr 1
        simp only [hXndef, hMdef, hUdef]
        push_cast; ring
      · simp [hΨdef, Set.indicator_of_notMem hw]
    have e2 : ∀ n, ∫ w, Ψ n w * ((Real.exp (-(t ^ 2 * marketVar E μ (c w)) / 2) : ℝ) : ℂ) ∂μ =
        ∫ w, Φ w * Complex.exp (((t * microLin E d n w : ℝ) : ℂ) * Complex.I) ∂μ := by
      intro n
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ A
      · simp only [hΨdef, hΦdef, Set.indicator_of_mem hw, hUdef]
        ring
      · simp [hΨdef, hΦdef, Set.indicator_of_notMem hw]
    have e3 : ∫ w, Φ w * ((Real.exp (-(t ^ 2 * microVar E d w) / 2) : ℝ) : ℂ) ∂μ =
        ∫ w in A, ((Real.exp (-(v w * t ^ 2) / 2) : ℝ) : ℂ) ∂μ := by
      rw [← integral_indicator hAm]
      refine integral_congr_ae ?_
      filter_upwards [hvcv] with w hw
      by_cases hwA : w ∈ A
      · simp only [hΦdef, Set.indicator_of_mem hwA]
        rw [hw, hcv, ← Complex.ofReal_mul, ← Real.exp_add]
        congr 2
        ring
      · simp [hΦdef, Set.indicator_of_notMem hwA]
    have hsum := hMk.add hMi
    rw [zero_add] at hsum
    rw [← e3]
    exact hsum.congr fun n => by rw [e1, e2]; ring
  obtain ⟨hst, hmix⟩ := UnstructuredDemand.S.stable_of_charFun μ G hGm hGlaw Xn hXmeas E.conditioning hℳle
    hGind v hvm hv0 hcf
  have hexp' : StochLittleO μ (fun n w => Real.sqrt n * (case1BiasCorrected E n w -
      case1Kappa0 E μ) - Xn n w) (fun _ => 1) := by
    unfold HasCase1LinearExpansion at hexp
    convert hexp using 1
    funext n w
    simp only [hXndef, hMdef, hUdef, marketLin, microLin]
    ring
  exact ⟨_, v, UnstructuredDemand.S.stable_slutsky μ Xn _ _ hexp' E.conditioning hst, hmix, hvcv.trans hvar⟩
theorem g1_final (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA1 : Case1Assumption1 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (inversePowerRate (1 / 4))) :
    ∃ Z v : Ω → ℝ,
      StableInDistribution_v2 μ E.conditioning
        (fun n w ↦ Real.sqrt n * (case1BiasCorrected E n w - case1Kappa0 E μ)) Z ∧
      IsZeroMeanMixedGaussian_v2 μ E.conditioning Z v ∧
      v =ᵐ[μ] case1Variance E μ :=
  g1_assembled E μ hA1 hγ (fun d hd Φ hΦ hΦb t => micro_charFun E μ hA1 d hd Φ hΦ hΦb t)
end UnstructuredDemand.C1

open UnstructuredDemand

open Filter MeasureTheory
open scoped Topology


theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (dγ dz dm dMarket τ : ℕ)
    (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hA1 : Case1Assumption1 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0)
      (inversePowerRate (1 / 4))) :
    ∃ Z v : Ω → ℝ,
      StableInDistribution_v2 μ E.conditioning
        (fun n w ↦ Real.sqrt n * (case1BiasCorrected E n w - case1Kappa0 E μ)) Z ∧
      IsZeroMeanMixedGaussian_v2 μ E.conditioning Z v ∧
      v =ᵐ[μ] case1Variance E μ := by
  exact UnstructuredDemand.C1.g1_final E μ hA1 hγ


