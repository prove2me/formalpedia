-- Prove2me | solution 1 for WangRenyiEntropy.Noninteger.relative_mse
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:53:02.904677+00:00
-- url     : https://prove2.me/submissions/430e684b-b073-4e21-a5ec-f7cee2247eb5

import Theorems.hex_02.hex_c8.Thm_WangRenyiEntropy_Noninteger_coordinate_bias_variance
import Theorems.hex_12.hex_ac.Thm_WangRenyiEntropy_Noninteger_power_sum_ratio
open MeasureTheory ProbabilityTheory
open WangRenyiEntropy.Noninteger
namespace RMSEAux
lemma one_le_C (α c : ℝ) (hc : ApproximationConstant α c) : 1 ≤ estimatorConstant α c := by
  unfold estimatorConstant
  have h1 : (1 : ℝ) ≤ (256 * (taylorDegree α : ℝ)) ^ (32 * taylorDegree α) := by
    apply one_le_pow₀
    have : (1 : ℝ) ≤ taylorDegree α := by
      unfold taylorDegree; exact_mod_cast (by omega : 1 ≤ Nat.ceil (4 * α) + 3)
    linarith
  nlinarith [hc.1]
lemma J_ge (α : ℝ) : 4 * α + 3 ≤ (taylorDegree α : ℝ) := by
  unfold taylorDegree
  push_cast
  linarith [Nat.le_ceil (4 * α)]
lemma L_pow_le (α : ℝ) (hα : 0 < α) (d : ℕ) (hd : 1 ≤ d) :
    (logScale d) ^ (4 * α) ≤
      (2 * (taylorDegree α : ℝ)) ^ (taylorDegree α) * (d:ℝ) ^ (3 / 4 : ℝ) := by
  set J : ℝ := (taylorDegree α : ℝ) with hJ
  have hJge := J_ge α
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  set t := Real.log d with ht
  have ht0 : 0 ≤ t := Real.log_nonneg (by exact_mod_cast hd)
  have hL : logScale d = 1 + t := by
    unfold logScale
    rw [Real.log_mul (Real.exp_pos 1).ne' hdpos.ne', Real.log_exp]
  have hJpos : 0 < J := by linarith
  have h1 : 1 + t ≤ 2 * J * Real.exp (t / (2 * J)) := by
    have := Real.add_one_le_exp (t / (2 * J))
    have h2 : 2 * J * (t / (2 * J) + 1) = t + 2 * J := by field_simp
    nlinarith
  have hpos : 0 < 1 + t := by linarith
  rw [hL]
  calc (1 + t) ^ (4 * α) ≤ (2 * J * Real.exp (t / (2 * J))) ^ (4 * α) :=
        Real.rpow_le_rpow hpos.le h1 (by linarith)
    _ = (2 * J) ^ (4 * α) * Real.exp (t / (2 * J) * (4 * α)) := by
        rw [Real.mul_rpow (by linarith) (Real.exp_pos _).le]
        congr 1
        rw [← Real.exp_mul]
    _ ≤ (2 * J) ^ (taylorDegree α) * (d:ℝ) ^ (3 / 4 : ℝ) := by
        apply mul_le_mul
        · rw [← Real.rpow_natCast]
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          rw [← hJ]; linarith
        · rw [Real.rpow_def_of_pos hdpos, ← ht]
          apply Real.exp_le_exp.mpr
          have : t / (2 * J) * (4 * α) = t * (4 * α / (2 * J)) := by ring
          rw [this]
          have hfrac : 4 * α / (2 * J) ≤ 3 / 4 := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
          nlinarith
        · exact (Real.exp_pos _).le
        · positivity
lemma L_sq_le (α c : ℝ) (hα : 0 < α) (hc : ApproximationConstant α c) (d : ℕ) (hd : 1 ≤ d) :
    ((logScale d) ^ (2 * α)) ^ 2 ≤
      ((estimatorConstant α c) ^ 2 - 1) * (d:ℝ) ^ (3 / 4 : ℝ) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hL0 : 0 ≤ logScale d := by
    unfold logScale
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have heq : ((logScale d) ^ (2 * α)) ^ 2 = (logScale d) ^ (4 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num; ring_nf
  rw [heq]
  refine le_trans (L_pow_le α hα d hd) (mul_le_mul_of_nonneg_right ?_ (by positivity))
  set J := taylorDegree α
  have hJ1 : 1 ≤ J := by unfold J taylorDegree; omega
  have hc1 := hc.1
  have hbase : (1 : ℝ) ≤ 256 * (J : ℝ) := by
    have : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    linarith
  have hP : (2 * (J : ℝ)) ^ J * 2 ≤ (256 * (J : ℝ)) ^ (32 * J) := by
    have h1 : (2 * (J : ℝ)) ^ J ≤ (256 * (J : ℝ)) ^ J :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) J
    have h2 : (256 * (J : ℝ)) ^ J * (256 * J) ≤ (256 * (J : ℝ)) ^ (32 * J) := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hbase (by omega)
    have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    have h3 : (256 * (J : ℝ)) ^ J * 2 ≤ (256 * (J : ℝ)) ^ J * (256 * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have hC : (256 * (J : ℝ)) ^ (32 * J) ≤ estimatorConstant α c := by
    unfold estimatorConstant
    have : (1 : ℝ) ≤ (256 * (J : ℝ)) ^ (32 * J) := one_le_pow₀ hbase
    nlinarith
  have hC1 := one_le_C α c hc
  have : (1 : ℝ) ≤ (2 * (J : ℝ)) ^ J := one_le_pow₀ (by
    have : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    linarith)
  nlinarith
lemma d_sq_le (α : ℝ) (hα0 : 0 < α) (hα1 : α ≠ 1) (d : ℕ) (hd : 1 ≤ d) (p : Law d) :
    (d : ℝ) ^ 2 ≤ (d : ℝ) ^ (max 2 (2 * α)) * (powerSum α p) ^ 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hp0 := p.property.1
  have hp1 := p.property.2
  have hF0 : 0 ≤ powerSum α p :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hp0 i) _
  rcases lt_or_gt_of_ne hα1 with h | h
  · have hF : 1 ≤ powerSum α p := by
      unfold powerSum
      rw [← hp1]
      apply Finset.sum_le_sum
      intro i _
      have hle1 : p.val i ≤ 1 := by
        rw [← hp1]
        exact Finset.single_le_sum (fun j _ => hp0 j) (Finset.mem_univ i)
      have := Real.rpow_le_rpow_of_exponent_ge' (hp0 i) hle1 hα0.le h.le
      simpa using this
    have h2 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ (max 2 (2 * α)) := by
      rw [show ((d : ℝ) ^ 2) = (d : ℝ) ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast]]
      exact Real.rpow_le_rpow_of_exponent_le hd1 (by push_cast; exact le_max_left _ _)
    have : 1 ≤ (powerSum α p) ^ 2 := by nlinarith
    nlinarith [Real.rpow_nonneg hdpos.le (max 2 (2 * α))]
  · 
    have hJ := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin d))
      (fun _ => (1 : ℝ) / d) p.val (fun _ _ => by positivity)
      (by simp [Finset.card_univ]; field_simp) (fun i _ => hp0 i) h.le
    rw [← Finset.mul_sum, hp1, ← Finset.mul_sum, mul_one] at hJ
    have hF : (d : ℝ) ^ (1 - α) ≤ powerSum α p := by
      have e1 : ((1 : ℝ) / d) ^ α = (d : ℝ) ^ (-α) := by
        rw [one_div, Real.inv_rpow hdpos.le, Real.rpow_neg hdpos.le]
      rw [e1] at hJ
      have : (d : ℝ) ^ (1 - α) = d * (d : ℝ) ^ (-α) := by
        rw [sub_eq_add_neg, Real.rpow_add hdpos, Real.rpow_one]
      rw [this]
      unfold powerSum
      have := mul_le_mul_of_nonneg_left hJ hdpos.le
      calc (d : ℝ) * (d : ℝ) ^ (-α) ≤ d * (1 / d * ∑ i, p.val i ^ α) := this
        _ = ∑ i, Real.rpow (p.val i) α := by field_simp; rfl
    have hFsq : (d : ℝ) ^ (2 - 2 * α) ≤ (powerSum α p) ^ 2 := by
      have : (d : ℝ) ^ (2 - 2 * α) = ((d : ℝ) ^ (1 - α)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hdpos.le]; norm_num; ring_nf
      rw [this]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hdpos.le _) hF 2
    have hmax : (d : ℝ) ^ (2 * α) ≤ (d : ℝ) ^ (max 2 (2 * α)) :=
      Real.rpow_le_rpow_of_exponent_le hd1 (le_max_right _ _)
    have : (d : ℝ) ^ 2 = (d : ℝ) ^ (2 * α) * (d : ℝ) ^ (2 - 2 * α) := by
      rw [← Real.rpow_add hdpos]; norm_num
    rw [this]
    exact mul_le_mul hmax hFsq (Real.rpow_nonneg hdpos.le _) (Real.rpow_nonneg hdpos.le _)
end RMSEAux
open RMSEAux
theorem solution (α c : ℝ) (hα : NonintegerOrder α)
    (hc : ApproximationConstant α c) (d : ℕ) (hd : 1 ≤ d)
    (Q : Polynomial ℝ) (hQ : IsBestApproximation α (approximationDegree d) Q)
    (n : ℝ) (hn : 0 < n) (p : Law d) :
    let μ := twoBatchLaw n p
    let R := fun xy => ((powerEstimate α n d Q xy - powerSum α p) / powerSum α p) ^ 2
    Integrable R μ ∧
    (∫ xy, R xy ∂μ) ≤ (estimatorConstant α c) ^ 4 *
      (Real.rpow d (max 2 (2 * α)) / Real.rpow (n * logScale d) (2 * α) +
        if 1 / 2 < α then Real.rpow d |1 - 1 / α| / n else 0) := by
  intro μ R
  have hα0 := hα.1
  have hα1 : α ≠ 1 := by simpa using hα.2 1
  set g := coordinateEstimate α n d Q with hg
  set F := powerSum α p with hFdef
  set C := estimatorConstant α c with hCdef
  set L := logScale d with hLdef
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hp0 := p.property.1
  have hFpos : 0 < F := by
    have := d_sq_le α hα0 hα1 d hd p
    rw [← hFdef] at this
    rcases (sq_nonneg F).lt_or_eq with h | h
    · rcases lt_or_gt_of_ne (show F ≠ 0 by intro h0; rw [h0] at h; simp at h) with h' | h'
      · exfalso
        have : 0 ≤ F := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hp0 i) _
        linarith
      · exact h'
    · rw [← h] at this; nlinarith
  let μi : Fin d → Measure ℕ := fun i => poissonMeasure (Real.toNNReal (n * p.val i))
  let ν : Measure (Fin d → ℕ × ℕ) := Measure.pi (fun i => (μi i).prod (μi i))
  have hE := measurePreserving_arrowProdEquivProdArrow ℕ ℕ (Fin d) μi μi
  have hμ : μ = (Measure.pi μi).prod (Measure.pi μi) := rfl
  have hcoord : ∀ i, coordinateLaw n (p.val i) = (μi i).prod (μi i) := fun i => rfl
  have hcbv := fun i => coordinate_bias_variance α c hα hc d hd Q hQ n (p.val i) hn (hp0 i)
  have hgm : Measurable g := Measurable.of_discrete
  have hmem : ∀ i, MemLp g 2 ((μi i).prod (μi i)) := by
    intro i
    obtain ⟨h1, h2, -, -⟩ := hcbv i
    rw [hcoord] at h1 h2
    exact (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).2 h2
  set S : (Fin d → ℕ × ℕ) → ℝ := fun ω => ∑ i, g (ω i) with hS
  have hSfun : S = ∑ i, fun ω : Fin d → ℕ × ℕ => g (ω i) := by
    funext ω; simp [hS, Finset.sum_apply]
  have hmemi : ∀ i, MemLp (fun ω : Fin d → ℕ × ℕ => g (ω i)) 2 ν := fun i =>
    (hmem i).comp_measurePreserving (measurePreserving_eval _ i)
  have hSmem : MemLp S 2 ν := by
    rw [hSfun]; exact memLp_finsetSum' _ (fun i _ => hmemi i)
  have hvar : variance S ν = ∑ i, variance g ((μi i).prod (μi i)) := by
    rw [hSfun]; exact variance_sum_pi (X := fun _ => g) hmem
  have hint_i : ∀ i, ∫ ω, g (ω i) ∂ν = ∫ x, g x ∂((μi i).prod (μi i)) := by
    intro i
    have hm := measurePreserving_eval (fun i => (μi i).prod (μi i)) i
    rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hgm.aestronglyMeasurable]
  have hES : ∫ ω, S ω ∂ν = ∑ i, ∫ x, g x ∂((μi i).prod (μi i)) := by
    rw [hS, integral_finsetSum _ (fun i _ => (hmemi i).integrable one_le_two)]
    exact Finset.sum_congr rfl fun i _ => hint_i i
  have hSF : MemLp (fun ω => S ω - F) 2 ν := hSmem.sub (memLp_const F)
  have hsq : ∫ ω, (S ω - F) ^ 2 ∂ν = variance S ν + (∫ ω, S ω ∂ν - F) ^ 2 := by
    have h1 := variance_eq_sub hSF
    have h2 : variance (fun ω => S ω - F) ν = variance S ν :=
      variance_sub_const hSmem.aestronglyMeasurable F
    have h3 : ∫ ω, (S ω - F) ∂ν = ∫ ω, S ω ∂ν - F := by
      rw [integral_sub (hSmem.integrable one_le_two) (integrable_const F)]; simp
    rw [h2, h3] at h1
    simp only [Pi.pow_apply] at h1
    linarith
  have hpe : ∀ ω, powerEstimate α n d Q (MeasurableEquiv.arrowProdEquivProdArrow ℕ ℕ (Fin d) ω)
      = S ω := by
    intro ω; rfl
  have hRint : Integrable (fun ω => (S ω - F) ^ 2) ν := hSF.integrable_sq
  have hRcomp : (R ∘ (MeasurableEquiv.arrowProdEquivProdArrow ℕ ℕ (Fin d))) =
      fun ω => (S ω - F) ^ 2 / F ^ 2 := by
    funext ω; simp only [Function.comp, R]; rw [hpe, div_pow]
  have hintR : Integrable R μ := by
    rw [hμ, ← hE.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _), hRcomp]
    exact hRint.div_const _
  refine ⟨hintR, ?_⟩
  have hIR : ∫ xy, R xy ∂μ = (variance S ν + (∫ ω, S ω ∂ν - F) ^ 2) / F ^ 2 := by
    rw [hμ, ← hE.integral_comp', ← hsq, ← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by
      simp only [R]; rw [hpe, div_pow])
  rw [hIR]
  have hC1 : 1 ≤ C := one_le_C α c hc
  have hL1 : 1 ≤ L := by
    rw [hLdef]; unfold logScale
    rw [Real.log_mul (Real.exp_pos 1).ne' hdpos.ne', Real.log_exp]
    linarith [Real.log_nonneg hd1]
  have hnL : 0 < n * L := by positivity
  simp only [Real.rpow_eq_pow] at hcbv ⊢
  set X := (n * L) ^ (2 * α) with hX
  have hXpos : 0 < X := Real.rpow_pos_of_pos hnL _
  set m : Fin d → ℝ := fun i => ∫ x, g x ∂((μi i).prod (μi i)) with hm
  have hbias : (∫ ω, S ω ∂ν - F) ^ 2 ≤ (d : ℝ) ^ 2 * C ^ 2 / X := by
    rw [hES]
    have e1 : ∑ i, ∫ x, g x ∂((μi i).prod (μi i)) - F = ∑ i, (m i - (p.val i) ^ α) := by
      rw [Finset.sum_sub_distrib]; rfl
    have hb : |∑ i, (m i - (p.val i) ^ α)| ≤ d * (C * (n * L) ^ (-α)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |m i - (p.val i) ^ α| ≤ ∑ _i : Fin d, C * (n * L) ^ (-α) := by
            apply Finset.sum_le_sum; intro i _
            have := (hcbv i).2.2.1
            rw [hcoord] at this
            exact this
        _ = d * (C * (n * L) ^ (-α)) := by simp
    have e2 : (d * (C * (n * L) ^ (-α))) ^ 2 = (d : ℝ) ^ 2 * C ^ 2 / X := by
      rw [Real.rpow_neg hnL.le, hX]
      have : ((n * L) ^ α) ^ 2 = (n * L) ^ (2 * α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnL.le]; norm_num; ring_nf
      have hpos : 0 < (n * L) ^ α := Real.rpow_pos_of_pos hnL _
      field_simp
      rw [this]
    rw [e1]
    calc _ = |∑ i, (m i - (p.val i) ^ α)| ^ 2 := (sq_abs _).symm
      _ ≤ (d * (C * (n * L) ^ (-α))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = _ := e2
  have hvarb : variance S ν ≤ d * (C ^ 2 * (L ^ (2 * α) * (d : ℝ) ^ (1 / 4 : ℝ) / n ^ (2 * α))) +
      C ^ 2 * (if 1 / 2 < α then powerSum (2 * α - 1) p / n else 0) := by
    rw [hvar]
    have hvi : ∀ i, variance g ((μi i).prod (μi i)) ≤ C ^ 2 * (L ^ (2 * α) * (d : ℝ) ^ (1 / 4 : ℝ) /
        n ^ (2 * α) + if 1 / 2 < α then (p.val i) ^ (2 * α - 1) / n else 0) := by
      intro i
      have := (hcbv i).2.2.2
      rw [hcoord] at this
      rw [variance_eq_integral hgm.aemeasurable]
      exact this
    refine (Finset.sum_le_sum fun i _ => hvi i).trans (le_of_eq ?_)
    split_ifs with h
    · rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
      unfold powerSum; simp only [Real.rpow_eq_pow]; ring
    · simp
  have hLsq := L_sq_le α c hα0 hc d hd
  have hd2 := d_sq_le α hα0 hα1 d hd p
  rw [← hFdef] at hd2
  have hXeq : X = n ^ (2 * α) * L ^ (2 * α) := by
    rw [hX, Real.mul_rpow hn.le (by linarith)]
  have hN2 : 0 < n ^ (2 * α) := Real.rpow_pos_of_pos hn _
  have hLn : 0 < L ^ (2 * α) := Real.rpow_pos_of_pos (by linarith) _
  have hd14 : 0 < (d : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hdpos _
  have hd34 : (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (3 / 4 : ℝ) = d := by
    rw [← Real.rpow_add hdpos]; norm_num
  have hV1 : d * (C ^ 2 * (L ^ (2 * α) * (d : ℝ) ^ (1 / 4 : ℝ) / n ^ (2 * α))) ≤
      C ^ 2 * (C ^ 2 - 1) * (d : ℝ) ^ 2 / X := by
    rw [hXeq, le_div_iff₀ (by positivity)]
    have : d * (C ^ 2 * (L ^ (2 * α) * (d : ℝ) ^ (1 / 4 : ℝ) / n ^ (2 * α))) *
        (n ^ (2 * α) * L ^ (2 * α)) = C ^ 2 * d * (d : ℝ) ^ (1 / 4 : ℝ) * (L ^ (2 * α)) ^ 2 := by
      field_simp
    rw [this]
    calc C ^ 2 * d * (d : ℝ) ^ (1 / 4 : ℝ) * (L ^ (2 * α)) ^ 2
        ≤ C ^ 2 * d * (d : ℝ) ^ (1 / 4 : ℝ) * ((C ^ 2 - 1) * (d : ℝ) ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hLsq (by positivity)
      _ = C ^ 2 * (C ^ 2 - 1) * (d : ℝ) ^ 2 := by
          rw [show C ^ 2 * d * (d : ℝ) ^ (1 / 4 : ℝ) * ((C ^ 2 - 1) * (d : ℝ) ^ (3 / 4 : ℝ)) =
            C ^ 2 * (C ^ 2 - 1) * d * ((d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (3 / 4 : ℝ)) by ring, hd34]
          ring
  have hFsq : 0 < F ^ 2 := by positivity
  have hpart1 : ((d : ℝ) ^ 2 * C ^ 2 / X + C ^ 2 * (C ^ 2 - 1) * (d : ℝ) ^ 2 / X) / F ^ 2 ≤
      C ^ 4 * ((d : ℝ) ^ (max 2 (2 * α)) / X) := by
    rw [div_le_iff₀ hFsq]
    have e : (d : ℝ) ^ 2 * C ^ 2 / X + C ^ 2 * (C ^ 2 - 1) * (d : ℝ) ^ 2 / X =
        C ^ 4 * ((d : ℝ) ^ 2 / X) := by ring
    rw [e, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hd2 hXpos.le
  have hpart2 : C ^ 2 * (if 1 / 2 < α then powerSum (2 * α - 1) p / n else 0) / F ^ 2 ≤
      C ^ 4 * (if 1 / 2 < α then (d : ℝ) ^ |1 - 1 / α| / n else 0) := by
    split_ifs with h
    · have hr := power_sum_ratio α h hα1 d hd p
      simp only [Real.rpow_eq_pow] at hr
      rw [← hFdef] at hr
      have hF2 : 0 ≤ powerSum (2 * α - 1) p :=
        Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hp0 i) _
      have hC24 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ hC1 (by norm_num)
      calc C ^ 2 * (powerSum (2 * α - 1) p / n) / F ^ 2
          = C ^ 2 * (powerSum (2 * α - 1) p / F ^ 2) / n := by ring
        _ ≤ C ^ 4 * ((d : ℝ) ^ |1 - 1 / α|) / n := by
          apply div_le_div_of_nonneg_right _ hn.le
          exact mul_le_mul hC24 hr (div_nonneg hF2 hFsq.le) (by positivity)
        _ = _ := by ring
    · simp
  calc (variance S ν + (∫ ω, S ω ∂ν - F) ^ 2) / F ^ 2
      ≤ ((d : ℝ) ^ 2 * C ^ 2 / X + C ^ 2 * (C ^ 2 - 1) * (d : ℝ) ^ 2 / X) / F ^ 2 +
        C ^ 2 * (if 1 / 2 < α then powerSum (2 * α - 1) p / n else 0) / F ^ 2 := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hFsq.le
        linarith
    _ ≤ C ^ 4 * ((d : ℝ) ^ (max 2 (2 * α)) / X) +
        C ^ 4 * (if 1 / 2 < α then (d : ℝ) ^ |1 - 1 / α| / n else 0) := add_le_add hpart1 hpart2
    _ = _ := by ring
