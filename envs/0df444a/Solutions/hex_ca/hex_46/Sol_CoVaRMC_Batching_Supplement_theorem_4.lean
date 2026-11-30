-- Prove2me | solution 1 for CoVaRMC.Batching.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:43:57.144659+00:00
-- url     : https://prove2.me/submissions/d10be12e-238c-4d2b-9ebb-81452e27723f

import Mathlib
import Definitions.hex_16.hex_8c.Def_CoVaRMC_Batching_Setting
import Definitions.hex_36.hex_0a.Def_CoVaRMC_Batching_Supplement_Model

open MeasureTheory ProbabilityTheory Filter Topology

open CoVaRMC
open CoVaRMC.Batching
open CoVaRMC.Batching.Supplement
set_option maxHeartbeats 0

/-- Theorem 4, p. 16: if `γ_{1d} > 0`, `E[|g* - x|^{-1/2}] < ∞`, the pair `(X, Y)` has a joint density
and `E[q₁ + q₂] > 0`, then for every `y` the limit `Pr{Y ≤ y | X = x}` of (3) exists and equals
`E[I{Y₁ ≤ y} q₁ + I{Y₂ ≤ y} q₂] / E[q₁ + q₂]`, expectations over `(Z_1, …, Z_{d-1})`. -/
theorem solution {d' : ℕ} (M : DeltaGamma d') (hγ : 0 < M.γ1d) (x : ℝ)
    (hdens : lawXY M ≪ volume)
    (hfin : ∫⁻ w, (ENNReal.ofReal |M.gStar w - x|) ^ (-(1 / 2 : ℝ)) ∂(stdW d') < ⊤)
    (hpos : 0 < EQ M x) :
    ∀ y : ℝ, Tendsto (fun ε => condRatio M y x ε) (𝓝[>] 0) (𝓝 (EQy M y x / EQ M x)) := by
      (
      intro y
      classical
      have hφle : ∀ t, gaussianPDFReal 0 1 t ≤ 1 := by
        intro t
        rw [gaussianPDFReal_def]
        have h1 : (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ ≤ 1 := by
          apply inv_le_one_of_one_le₀
          rw [show (((1 : NNReal) : ℝ)) = 1 from rfl, mul_one]
          rw [show (1:ℝ) = √1 by simp]
          exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
        have h2 : Real.exp (-(t - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : (0:ℝ) ≤ (t - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) := by positivity
          rw [neg_div]; linarith
        calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
          _ = 1 := by norm_num
      have hq1 : ∀ w x, 0 ≤ M.q1 w x := by
        intro w x
        unfold DeltaGamma.q1 DeltaGamma.lam
        split_ifs
        · exact div_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.sqrt_nonneg _)
        · exact le_rfl
      have hq2 : ∀ w x, 0 ≤ M.q2 w x := by
        intro w x
        unfold DeltaGamma.q2 DeltaGamma.lam
        split_ifs
        · exact div_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.sqrt_nonneg _)
        · exact le_rfl
      have hstdW : IsProbabilityMeasure (stdW d') := by unfold stdW; infer_instance
      have key : ∀ (w : Fin d' → ℝ) (A B : Set ℝ), MeasurableSet A → MeasurableSet B →
          gaussianReal 0 1 {z | M.X w z ∈ A ∧ M.Y w z ∈ B} =
            (∫⁻ x in A, ENNReal.ofReal (if M.Y1 w x ∈ B then M.q1 w x else 0)) +
            ∫⁻ x in A, ENNReal.ofReal (if M.Y2 w x ∈ B then M.q2 w x else 0) := by
        intro w A B hA hB
        set m : ℝ := -M.δ1d / (2 * M.γ1d) with hm
        have hXc : Continuous (fun z => M.X w z) := by unfold DeltaGamma.X; fun_prop
        have hYc : Continuous (fun z => M.Y w z) := by unfold DeltaGamma.Y; fun_prop
        have hSm : MeasurableSet {z | M.X w z ∈ A ∧ M.Y w z ∈ B} :=
          (hXc.measurable hA).inter (hYc.measurable hB)
        set S := {z | M.X w z ∈ A ∧ M.Y w z ∈ B} with hSdef
        have h2γ : 0 < 2 * M.γ1d := by positivity
        have hpos2 : ∀ z, m < z → 0 < M.δ1d + 2 * M.γ1d * z := by
          intro z hz; rw [hm, div_lt_iff₀ h2γ] at hz; linarith
        have hneg1 : ∀ z, z < m → M.δ1d + 2 * M.γ1d * z < 0 := by
          intro z hz; rw [hm, lt_div_iff₀ h2γ] at hz; linarith
        have hlamX : ∀ z, M.lam w (M.X w z) = |M.δ1d + 2 * M.γ1d * z| := by
          intro z; unfold DeltaGamma.lam DeltaGamma.X
          rw [← Real.sqrt_sq_eq_abs]; congr 1; ring
        have hgX : ∀ z, z ≠ m → M.gStar w < M.X w z := by
          intro z hz; unfold DeltaGamma.gStar DeltaGamma.X
          have hne : M.δ1d + 2 * M.γ1d * z ≠ 0 := by
            intro h; apply hz; rw [hm]; field_simp; linarith
          have e : M.xi1 w + M.δ1d * z + M.γ1d * z ^ 2 - (M.xi1 w - M.δ1d ^ 2 / (4 * M.γ1d))
              = (M.δ1d + 2 * M.γ1d * z) ^ 2 / (4 * M.γ1d) := by field_simp; ring
          have : 0 < (M.δ1d + 2 * M.γ1d * z) ^ 2 / (4 * M.γ1d) := by positivity
          linarith
        have hr2X : ∀ z, m < z → M.r2 w (M.X w z) = z := by
          intro z hz; unfold DeltaGamma.r2; rw [hlamX, abs_of_pos (hpos2 z hz)]; field_simp; ring
        have hr1X : ∀ z, z < m → M.r1 w (M.X w z) = z := by
          intro z hz; unfold DeltaGamma.r1; rw [hlamX, abs_of_neg (hneg1 z hz)]; field_simp; ring
        -- roots of g(z) = x for x > g*
        have hroot : ∀ x, M.gStar w < x → 0 < M.lam w x ∧
            M.X w (M.r1 w x) = x ∧ M.X w (M.r2 w x) = x := by
          intro x hx
          unfold DeltaGamma.gStar at hx
          have hD : 0 < M.δ1d ^ 2 + 4 * M.γ1d * (x - M.xi1 w) := by
            have : M.δ1d ^ 2 / (4 * M.γ1d) * (4 * M.γ1d) = M.δ1d ^ 2 := by field_simp
            nlinarith
          have hs : 0 < M.lam w x := by unfold DeltaGamma.lam; exact Real.sqrt_pos.2 hD
          have hs2 : M.lam w x ^ 2 = M.δ1d ^ 2 + 4 * M.γ1d * (x - M.xi1 w) := by
            unfold DeltaGamma.lam; exact Real.sq_sqrt hD.le
          refine ⟨hs, ?_, ?_⟩
          · unfold DeltaGamma.X DeltaGamma.r1
            have e : M.xi1 w + M.δ1d * ((-M.δ1d - M.lam w x) / (2 * M.γ1d)) +
                M.γ1d * ((-M.δ1d - M.lam w x) / (2 * M.γ1d)) ^ 2
                = M.xi1 w + (M.lam w x ^ 2 - M.δ1d ^ 2) / (4 * M.γ1d) := by field_simp; ring
            rw [e, hs2]; field_simp; ring
          · unfold DeltaGamma.X DeltaGamma.r2
            have e : M.xi1 w + M.δ1d * ((-M.δ1d + M.lam w x) / (2 * M.γ1d)) +
                M.γ1d * ((-M.δ1d + M.lam w x) / (2 * M.γ1d)) ^ 2
                = M.xi1 w + (M.lam w x ^ 2 - M.δ1d ^ 2) / (4 * M.γ1d) := by field_simp; ring
            rw [e, hs2]; field_simp; ring
        have himg2 : (fun z => M.X w z) '' Set.Ioi m = Set.Ioi (M.gStar w) := by
          ext x; constructor
          · rintro ⟨z, hz, rfl⟩; exact hgX z (ne_of_gt hz)
          · intro hx
            obtain ⟨hs, -, h2⟩ := hroot x hx
            refine ⟨M.r2 w x, ?_, h2⟩
            show m < M.r2 w x
            unfold DeltaGamma.r2; rw [hm]
            exact div_lt_div_of_pos_right (by linarith) h2γ
        have himg1 : (fun z => M.X w z) '' Set.Iio m = Set.Ioi (M.gStar w) := by
          ext x; constructor
          · rintro ⟨z, hz, rfl⟩; exact hgX z (ne_of_lt hz)
          · intro hx
            obtain ⟨hs, h1, -⟩ := hroot x hx
            refine ⟨M.r1 w x, ?_, h1⟩
            show M.r1 w x < m
            unfold DeltaGamma.r1; rw [hm]
            exact div_lt_div_of_pos_right (by linarith) h2γ
        have hd : ∀ z, HasDerivAt (fun z => M.X w z) (M.δ1d + 2 * M.γ1d * z) z := by
          intro z
          have h1 := ((hasDerivAt_id z).const_mul M.δ1d).const_add (M.xi1 w)
          have h2 := (hasDerivAt_pow 2 z).const_mul M.γ1d
          have h := h1.add h2
          have e1 : ((fun x => M.xi1 w + M.δ1d * id x) + fun y => M.γ1d * y ^ 2) = fun z => M.X w z := by
            funext t; simp [DeltaGamma.X]
          rw [e1] at h
          exact h.congr_deriv (by push_cast; ring)
        have hinj2 : Set.InjOn (fun z => M.X w z) (Set.Ioi m) := by
          intro a ha b hb hab
          rw [← hr2X a ha, ← hr2X b hb]; simp only at hab; rw [hab]
        have hinj1 : Set.InjOn (fun z => M.X w z) (Set.Iio m) := by
          intro a ha b hb hab
          rw [← hr1X a ha, ← hr1X b hb]; simp only at hab; rw [hab]
        have hq1m : Measurable (fun x => M.q1 w x) := by
          unfold DeltaGamma.q1 DeltaGamma.r1 DeltaGamma.lam DeltaGamma.gStar
          exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
            (((measurable_gaussianPDFReal 0 1).comp (by fun_prop)).div (by fun_prop)) measurable_const
        have hq2m : Measurable (fun x => M.q2 w x) := by
          unfold DeltaGamma.q2 DeltaGamma.r2 DeltaGamma.lam DeltaGamma.gStar
          exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
            (((measurable_gaussianPDFReal 0 1).comp (by fun_prop)).div (by fun_prop)) measurable_const
        have hY1m : Measurable (fun x => M.Y1 w x) := by
          unfold DeltaGamma.Y1 DeltaGamma.r1 DeltaGamma.lam; fun_prop
        have hY2m : Measurable (fun x => M.Y2 w x) := by
          unfold DeltaGamma.Y2 DeltaGamma.r2 DeltaGamma.lam; fun_prop
        -- branch 2
        have hb2 : ∫⁻ x in A, ENNReal.ofReal (if M.Y2 w x ∈ B then M.q2 w x else 0)
            = ∫⁻ z in Set.Ioi m, S.indicator (gaussianPDF 0 1) z := by
          rw [← lintegral_indicator hA]
          rw [← setLIntegral_eq_of_support_subset (s := Set.Ioi (M.gStar w))]
          · rw [← himg2, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
              (fun z _ => (hd z).hasDerivWithinAt) hinj2]
            refine setLIntegral_congr_fun measurableSet_Ioi (fun z hz => ?_)
            have hz' : m < z := hz
            have hq : M.q2 w (M.X w z) = gaussianPDFReal 0 1 z / |M.δ1d + 2 * M.γ1d * z| := by
              unfold DeltaGamma.q2; rw [if_pos (hgX z (ne_of_gt hz')), hr2X z hz', hlamX]
            have hY : M.Y2 w (M.X w z) = M.Y w z := by
              unfold DeltaGamma.Y2 DeltaGamma.Y; rw [hr2X z hz']
            have hc : 0 < |M.δ1d + 2 * M.γ1d * z| := abs_pos.2 (hpos2 z hz').ne'
            by_cases hXA : M.X w z ∈ A <;> by_cases hYB : M.Y w z ∈ B <;>
              simp [Set.indicator, hSdef, hXA, hYB, hq, hY, gaussianPDF]
            rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_div_cancel₀ _ hc.ne']
          · intro x hx
            by_contra hx'
            apply hx
            have : ¬ M.gStar w < x := hx'
            simp [Set.indicator, DeltaGamma.q2, this]
        have hb1 : ∫⁻ x in A, ENNReal.ofReal (if M.Y1 w x ∈ B then M.q1 w x else 0)
            = ∫⁻ z in Set.Iio m, S.indicator (gaussianPDF 0 1) z := by
          rw [← lintegral_indicator hA]
          rw [← setLIntegral_eq_of_support_subset (s := Set.Ioi (M.gStar w))]
          · rw [← himg1, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Iio
              (fun z _ => (hd z).hasDerivWithinAt) hinj1]
            refine setLIntegral_congr_fun measurableSet_Iio (fun z hz => ?_)
            have hz' : z < m := hz
            have hq : M.q1 w (M.X w z) = gaussianPDFReal 0 1 z / |M.δ1d + 2 * M.γ1d * z| := by
              unfold DeltaGamma.q1; rw [if_pos (hgX z (ne_of_lt hz')), hr1X z hz', hlamX]
            have hY : M.Y1 w (M.X w z) = M.Y w z := by
              unfold DeltaGamma.Y1 DeltaGamma.Y; rw [hr1X z hz']
            have hc : 0 < |M.δ1d + 2 * M.γ1d * z| := abs_pos.2 (hneg1 z hz').ne
            by_cases hXA : M.X w z ∈ A <;> by_cases hYB : M.Y w z ∈ B <;>
              simp [Set.indicator, hSdef, hXA, hYB, hq, hY, gaussianPDF]
            rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_div_cancel₀ _ hc.ne']
          · intro x hx
            by_contra hx'
            apply hx
            have : ¬ M.gStar w < x := hx'
            simp [Set.indicator, DeltaGamma.q1, this]
        rw [hb1, hb2, gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ hSm,
          ← lintegral_indicator hSm]
        conv_lhs => rw [← restrict_compl_singleton (μ := (volume : Measure ℝ)) m,
          ← Set.Iio_union_Ioi]
        exact lintegral_union measurableSet_Ioi (Set.disjoint_left.2 (fun a (h1 : a < m) (h2 : m < a) => lt_asymm h1 h2))
      -- KEY_X / KEY_Y: slice measures as integrals of Q over the window
      have KEYX : ∀ w (ε : ℝ), 0 < ε → gaussianReal 0 1 {z | |M.X w z - x| ≤ ε} =
          ∫⁻ t in Set.Icc (x - ε) (x + ε), ENNReal.ofReal (M.Qx t w) := by
        intro w ε hε
        have hset : {z | |M.X w z - x| ≤ ε} = {z | M.X w z ∈ Set.Icc (x - ε) (x + ε) ∧ M.Y w z ∈ (Set.univ : Set ℝ)} := by
          ext z; simp only [Set.mem_setOf_eq, Set.mem_Icc, Set.mem_univ, and_true, abs_sub_le_iff]
          constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
        rw [hset, key w _ _ measurableSet_Icc MeasurableSet.univ]
        rw [← lintegral_add_left]
        · refine lintegral_congr (fun t => ?_)
          simp only [Set.mem_univ, if_true]
          rw [← ENNReal.ofReal_add (hq1 w t) (hq2 w t)]
          rfl
        · have h2 : Measurable (fun t => M.q1 w t) := by
            unfold DeltaGamma.q1 DeltaGamma.r1 DeltaGamma.lam DeltaGamma.gStar
            exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
              (((measurable_gaussianPDFReal 0 1).comp (by fun_prop)).div (by fun_prop)) measurable_const
          simp only [Set.mem_univ, if_true]
          exact ENNReal.measurable_ofReal.comp h2
      have KEYY : ∀ w (ε : ℝ), 0 < ε → gaussianReal 0 1 {z | M.Y w z ≤ y ∧ |M.X w z - x| ≤ ε} =
          ∫⁻ t in Set.Icc (x - ε) (x + ε), ENNReal.ofReal (M.Qy y t w) := by
        intro w ε hε
        have hset : {z | M.Y w z ≤ y ∧ |M.X w z - x| ≤ ε} = {z | M.X w z ∈ Set.Icc (x - ε) (x + ε) ∧ M.Y w z ∈ Set.Iic y} := by
          ext z; simp only [Set.mem_setOf_eq, Set.mem_Icc, Set.mem_Iic, abs_sub_le_iff]
          constructor
          · rintro ⟨h0, h⟩; exact ⟨⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩, h0⟩
          · rintro ⟨h, h0⟩; exact ⟨h0, by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
        rw [hset, key w _ _ measurableSet_Icc measurableSet_Iic]
        have h1 : Measurable (fun t => M.Y1 w t) := by
          unfold DeltaGamma.Y1 DeltaGamma.r1 DeltaGamma.lam; fun_prop
        have h2 : Measurable (fun t => M.q1 w t) := by
          unfold DeltaGamma.q1 DeltaGamma.r1 DeltaGamma.lam DeltaGamma.gStar
          exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
            (((measurable_gaussianPDFReal 0 1).comp (by fun_prop)).div (by fun_prop)) measurable_const
        have hm : Measurable (fun t => ENNReal.ofReal (if M.Y1 w t ≤ y then M.q1 w t else 0)) :=
          ENNReal.measurable_ofReal.comp (Measurable.ite (h1 measurableSet_Iic) h2 measurable_const)
        rw [eq_comm]
        calc (∫⁻ t in Set.Icc (x - ε) (x + ε), ENNReal.ofReal (M.Qy y t w))
            = ∫⁻ t in Set.Icc (x - ε) (x + ε), (ENNReal.ofReal (if M.Y1 w t ≤ y then M.q1 w t else 0)
                + ENNReal.ofReal (if M.Y2 w t ≤ y then M.q2 w t else 0)) := by
              refine lintegral_congr (fun t => ?_)
              rw [← ENNReal.ofReal_add (by split_ifs <;> simp [hq1]) (by split_ifs <;> simp [hq2])]
              rfl
          _ = _ := by
              rw [lintegral_add_left hm]
              congr 1
      -- AVG: window averages of a function continuous at x
      have AVG : ∀ f : ℝ → ℝ, (∀ t, 0 ≤ f t) → ContinuousAt f x →
          Tendsto (fun ε => (∫⁻ t in Set.Icc (x - ε) (x + ε), ENNReal.ofReal (f t)).toReal / (2 * ε))
            (𝓝[>] 0) (𝓝 (f x)) := by
        intro f hf0 hfc
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro η hη
        obtain ⟨δ0, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hfc (η / 2) (by positivity)
        refine ⟨δ0, hδ0, fun ε hε hεd => ?_⟩
        have hε0 : 0 < ε := hε
        have hεlt : ε < δ0 := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hεd; exact hεd
        have hb : ∀ t ∈ Set.Icc (x - ε) (x + ε), |f t - f x| < η / 2 := fun t ht => by
          have := hδ (x := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
          rwa [Real.dist_eq] at this
        have hvol : (volume (Set.Icc (x - ε) (x + ε))) = ENNReal.ofReal (2 * ε) := by
          rw [Real.volume_Icc]; congr 1; ring
        have hup : (∫⁻ t in Set.Icc (x - ε) (x + ε), ENNReal.ofReal (f t)) ≤
            ENNReal.ofReal ((f x + η / 2) * (2 * ε)) := by
          calc (∫⁻ t in Set.Icc (x - ε) (x + ε), ENNReal.ofReal (f t))
              ≤ ∫⁻ t in Set.Icc (x - ε) (x + ε), ENNReal.ofReal (f x + η / 2) := by
                refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).mpr
                  (Filter.Eventually.of_forall fun t ht => ?_))
                have := hb t ht
                exact ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp this).2])
            _ = ENNReal.ofReal ((f x + η / 2) * (2 * ε)) := by
                rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul (by linarith [hf0 x])]
        have hlo : ENNReal.ofReal ((f x - η / 2) * (2 * ε)) ≤
            (∫⁻ t in Set.Icc (x - ε) (x + ε), ENNReal.ofReal (f t)) := by
          by_cases hL : 0 ≤ f x - η / 2
          · calc ENNReal.ofReal ((f x - η / 2) * (2 * ε))
                = ∫⁻ t in Set.Icc (x - ε) (x + ε), ENNReal.ofReal (f x - η / 2) := by
                  rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul hL]
              _ ≤ _ := by
                  refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).mpr
                    (Filter.Eventually.of_forall fun t ht => ?_))
                  have := hb t ht
                  exact ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp this).1])
          · rw [ENNReal.ofReal_of_nonpos (by nlinarith)]; exact zero_le
        have hne : (∫⁻ t in Set.Icc (x - ε) (x + ε), ENNReal.ofReal (f t)) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
        have h1 := ENNReal.toReal_le_of_le_ofReal (by nlinarith [hf0 x]) hup
        have h2 := (ENNReal.ofReal_le_iff_le_toReal hne).mp hlo
        have h2ε : 0 < 2 * ε := by positivity
        rw [Real.dist_eq, abs_lt]
        constructor
        · rw [lt_sub_iff_add_lt, lt_div_iff₀ h2ε]; nlinarith
        · rw [sub_lt_iff_lt_add, div_lt_iff₀ h2ε]; nlinarith
      have CONTX : ∀ w, M.gStar w ≠ x → ContinuousAt (fun t => M.Qx t w) x := by
        have hφ : Continuous (gaussianPDFReal 0 1) := by
          rw [gaussianPDFReal_def]; fun_prop
        have hY1c : ∀ w, Continuous (fun t => M.Y1 w t) := by
          intro w; unfold DeltaGamma.Y1 DeltaGamma.r1 DeltaGamma.lam; fun_prop
        have hY2c : ∀ w, Continuous (fun t => M.Y2 w t) := by
          intro w; unfold DeltaGamma.Y2 DeltaGamma.r2 DeltaGamma.lam; fun_prop
        have QC : ∀ w, M.gStar w ≠ x →
            ContinuousAt (fun t => M.q1 w t) x ∧ ContinuousAt (fun t => M.q2 w t) x ∧
            (x < M.gStar w → (∀ᶠ t in 𝓝 x, M.q1 w t = 0) ∧ (∀ᶠ t in 𝓝 x, M.q2 w t = 0)) := by
          intro w hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hev : ∀ᶠ t in 𝓝 x, M.gStar w < t := eventually_gt_nhds hlt
            have hpos : 0 < M.δ1d ^ 2 + 4 * M.γ1d * (x - M.xi1 w) := by
              have h4 : 0 < 4 * M.γ1d := by linarith only [hγ]
              have h1 := mul_lt_mul_of_pos_left hlt h4
              have h2 : 4 * M.γ1d * (M.δ1d ^ 2 / (4 * M.γ1d)) = M.δ1d ^ 2 :=
                mul_div_cancel₀ _ h4.ne'
              unfold DeltaGamma.gStar at h1
              rw [mul_sub, h2] at h1
              linarith only [h1]
            have hlamc : Continuous (fun t => M.lam w t) := by
              unfold DeltaGamma.lam; fun_prop
            have hlam0 : M.lam w x ≠ 0 := by
              unfold DeltaGamma.lam; exact (Real.sqrt_pos.mpr hpos).ne'
            have hr1 : Continuous (fun t => M.r1 w t) := by
              unfold DeltaGamma.r1; exact (continuous_const.sub hlamc).div_const _
            have hr2 : Continuous (fun t => M.r2 w t) := by
              unfold DeltaGamma.r2; exact (continuous_const.add hlamc).div_const _
            refine ⟨?_, ?_, fun h => absurd h (not_lt.mpr hlt.le)⟩
            · refine (((hφ.comp hr1).continuousAt).div hlamc.continuousAt hlam0).congr ?_
              filter_upwards [hev] with t ht
              simp only [DeltaGamma.q1, if_pos ht, Function.comp, Pi.div_apply]
            · refine (((hφ.comp hr2).continuousAt).div hlamc.continuousAt hlam0).congr ?_
              filter_upwards [hev] with t ht
              simp only [DeltaGamma.q2, if_pos ht, Function.comp, Pi.div_apply]
          · have hev : ∀ᶠ t in 𝓝 x, t < M.gStar w := eventually_lt_nhds hgt
            have e1 : ∀ᶠ t in 𝓝 x, M.q1 w t = 0 := by
              filter_upwards [hev] with t ht
              simp only [DeltaGamma.q1, if_neg (not_lt.mpr ht.le)]
            have e2 : ∀ᶠ t in 𝓝 x, M.q2 w t = 0 := by
              filter_upwards [hev] with t ht
              simp only [DeltaGamma.q2, if_neg (not_lt.mpr ht.le)]
            refine ⟨?_, ?_, fun _ => ⟨e1, e2⟩⟩
            · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
              filter_upwards [e1] with t ht using ht.symm
            · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
              filter_upwards [e2] with t ht using ht.symm
        intro w hne
        obtain ⟨h1, h2, -⟩ := QC w hne
        exact h1.add h2
      have CONTY : ∀ w, M.gStar w ≠ x → (M.gStar w < x → M.Y1 w x ≠ y ∧ M.Y2 w x ≠ y) →
          ContinuousAt (fun t => M.Qy y t w) x := by
        have hφ : Continuous (gaussianPDFReal 0 1) := by
          rw [gaussianPDFReal_def]; fun_prop
        have hY1c : ∀ w, Continuous (fun t => M.Y1 w t) := by
          intro w; unfold DeltaGamma.Y1 DeltaGamma.r1 DeltaGamma.lam; fun_prop
        have hY2c : ∀ w, Continuous (fun t => M.Y2 w t) := by
          intro w; unfold DeltaGamma.Y2 DeltaGamma.r2 DeltaGamma.lam; fun_prop
        have QC : ∀ w, M.gStar w ≠ x →
            ContinuousAt (fun t => M.q1 w t) x ∧ ContinuousAt (fun t => M.q2 w t) x ∧
            (x < M.gStar w → (∀ᶠ t in 𝓝 x, M.q1 w t = 0) ∧ (∀ᶠ t in 𝓝 x, M.q2 w t = 0)) := by
          intro w hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hev : ∀ᶠ t in 𝓝 x, M.gStar w < t := eventually_gt_nhds hlt
            have hpos : 0 < M.δ1d ^ 2 + 4 * M.γ1d * (x - M.xi1 w) := by
              have h4 : 0 < 4 * M.γ1d := by linarith only [hγ]
              have h1 := mul_lt_mul_of_pos_left hlt h4
              have h2 : 4 * M.γ1d * (M.δ1d ^ 2 / (4 * M.γ1d)) = M.δ1d ^ 2 :=
                mul_div_cancel₀ _ h4.ne'
              unfold DeltaGamma.gStar at h1
              rw [mul_sub, h2] at h1
              linarith only [h1]
            have hlamc : Continuous (fun t => M.lam w t) := by
              unfold DeltaGamma.lam; fun_prop
            have hlam0 : M.lam w x ≠ 0 := by
              unfold DeltaGamma.lam; exact (Real.sqrt_pos.mpr hpos).ne'
            have hr1 : Continuous (fun t => M.r1 w t) := by
              unfold DeltaGamma.r1; exact (continuous_const.sub hlamc).div_const _
            have hr2 : Continuous (fun t => M.r2 w t) := by
              unfold DeltaGamma.r2; exact (continuous_const.add hlamc).div_const _
            refine ⟨?_, ?_, fun h => absurd h (not_lt.mpr hlt.le)⟩
            · refine (((hφ.comp hr1).continuousAt).div hlamc.continuousAt hlam0).congr ?_
              filter_upwards [hev] with t ht
              simp only [DeltaGamma.q1, if_pos ht, Function.comp, Pi.div_apply]
            · refine (((hφ.comp hr2).continuousAt).div hlamc.continuousAt hlam0).congr ?_
              filter_upwards [hev] with t ht
              simp only [DeltaGamma.q2, if_pos ht, Function.comp, Pi.div_apply]
          · have hev : ∀ᶠ t in 𝓝 x, t < M.gStar w := eventually_lt_nhds hgt
            have e1 : ∀ᶠ t in 𝓝 x, M.q1 w t = 0 := by
              filter_upwards [hev] with t ht
              simp only [DeltaGamma.q1, if_neg (not_lt.mpr ht.le)]
            have e2 : ∀ᶠ t in 𝓝 x, M.q2 w t = 0 := by
              filter_upwards [hev] with t ht
              simp only [DeltaGamma.q2, if_neg (not_lt.mpr ht.le)]
            refine ⟨?_, ?_, fun _ => ⟨e1, e2⟩⟩
            · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
              filter_upwards [e1] with t ht using ht.symm
            · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
              filter_upwards [e2] with t ht using ht.symm
        intro w hne hY
        obtain ⟨h1, h2, h3⟩ := QC w hne
        -- generic: if-term continuous
        have gen : ∀ (Yf qf : ℝ → ℝ), ContinuousAt Yf x → ContinuousAt qf x →
            (x < M.gStar w → ∀ᶠ t in 𝓝 x, qf t = 0) → (M.gStar w < x → Yf x ≠ y) →
            ContinuousAt (fun t => if Yf t ≤ y then qf t else 0) x := by
          intro Yf qf hYc hqc hz hYne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rcases lt_or_gt_of_ne (hYne hlt) with hl | hg
            · refine hqc.congr ?_
              filter_upwards [hYc.eventually (eventually_lt_nhds hl)] with t ht
              rw [if_pos ht.le]
            · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
              filter_upwards [hYc.eventually (eventually_gt_nhds hg)] with t ht
              rw [if_neg (not_le.mpr ht)]
          · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
            filter_upwards [hz hgt] with t ht
            split_ifs <;> simp [ht]
        have g1 := gen (fun t => M.Y1 w t) (fun t => M.q1 w t) (hY1c w).continuousAt h1
          (fun h => (h3 h).1) (fun h => (hY h).1)
        have g2 := gen (fun t => M.Y2 w t) (fun t => M.q2 w t) (hY2c w).continuousAt h2
          (fun h => (h3 h).2) (fun h => (hY h).2)
        exact g1.add g2
      have DOM : ∃ C > 0, ∀ w, M.gStar w ≠ x → ∀ ε > 0,
          (gaussianReal 0 1 {z | |M.X w z - x| ≤ ε}).toReal / (2 * ε) ≤
            C * |M.gStar w - x| ^ (-(1 / 2 : ℝ)) := by
        refine ⟨4 / Real.sqrt M.γ1d, by have := Real.sqrt_pos.mpr hγ; positivity, ?_⟩
        intro w hw ε hε
        have hG : 0 < Real.sqrt M.γ1d := Real.sqrt_pos.mpr hγ
        have hGsq : Real.sqrt M.γ1d ^ 2 = M.γ1d := Real.sq_sqrt hγ.le
        have hA0 : 0 < |M.gStar w - x| := abs_pos.mpr (sub_ne_zero.mpr hw)
        have hA : 0 < Real.sqrt |M.gStar w - x| := Real.sqrt_pos.mpr hA0
        have hAsq : Real.sqrt |M.gStar w - x| ^ 2 = |M.gStar w - x| := Real.sq_sqrt hA0.le
        have hrpow : |M.gStar w - x| ^ (-(1 / 2 : ℝ)) = (Real.sqrt |M.gStar w - x|)⁻¹ := by
          rw [Real.rpow_neg hA0.le, Real.sqrt_eq_rpow]
        rw [hrpow]
        set G := Real.sqrt M.γ1d with hGdef
        set A := Real.sqrt |M.gStar w - x| with hAdef
        have hGA : 0 < G * A := mul_pos hG hA
        have hRHS : 4 / G * A⁻¹ = 4 / (G * A) := by field_simp
        rw [hRHS]
        have hε2 : 0 < 2 * ε := by positivity
        have hwin : ∀ B : ℝ, 0 ≤ B → (∀ t ∈ Set.Icc (x - ε) (x + ε), M.Qx t w ≤ B) →
            (gaussianReal 0 1 {z | |M.X w z - x| ≤ ε}).toReal / (2 * ε) ≤ B := by
          intro B hB hQ
          rw [KEYX w ε hε]
          have h1 : ∫⁻ t in Set.Icc (x - ε) (x + ε), ENNReal.ofReal (M.Qx t w) ≤
              ∫⁻ t in Set.Icc (x - ε) (x + ε), ENNReal.ofReal B :=
            setLIntegral_mono measurable_const (fun t ht => ENNReal.ofReal_le_ofReal (hQ t ht))
          have hw2 : x + ε - (x - ε) = 2 * ε := by ring
          rw [setLIntegral_const, Real.volume_Icc, hw2, ← ENNReal.ofReal_mul hB] at h1
          have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
          rw [ENNReal.toReal_ofReal (by positivity)] at h2
          rw [div_le_iff₀ hε2]; linarith
        have hgs : ∀ t, M.δ1d ^ 2 + 4 * M.γ1d * (t - M.xi1 w) = 4 * M.γ1d * (t - M.gStar w) := by
          intro t; unfold DeltaGamma.gStar; field_simp; ring
        rcases lt_or_ge |M.gStar w - x| (2 * ε) with hsmall | hbig
        · -- regime (iii)
          have hgv : ∀ S : Set ℝ, MeasurableSet S → gaussianReal 0 1 S ≤ volume S := by
            intro S hS
            rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ hS]
            calc ∫⁻ t in S, gaussianPDF 0 1 t ∂volume ≤ ∫⁻ t in S, 1 ∂volume :=
                  setLIntegral_mono measurable_const (fun t _ => by
                    rw [gaussianPDF]; exact ENNReal.ofReal_le_one.mpr (hφle t))
              _ = volume S := by simp
          obtain ⟨s, hs0, hs2⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = 3 * ε / M.γ1d :=
            ⟨Real.sqrt (3 * ε / M.γ1d), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
          have hsub : {z | |M.X w z - x| ≤ ε} ⊆
              Set.Icc (-M.δ1d / (2 * M.γ1d) - s) (-M.δ1d / (2 * M.γ1d) + s) := by
            intro z hz
            simp only [Set.mem_setOf_eq] at hz
            have hX : M.X w z - x = M.γ1d * (z - -M.δ1d / (2 * M.γ1d)) ^ 2 + (M.gStar w - x) := by
              unfold DeltaGamma.X DeltaGamma.gStar; field_simp; ring
            have h1 : M.γ1d * (z - -M.δ1d / (2 * M.γ1d)) ^ 2 ≤ 3 * ε := by
              have := (abs_le.mp hz).2; have := (abs_lt.mp hsmall).1; linarith
            have h2 : (z - -M.δ1d / (2 * M.γ1d)) ^ 2 ≤ s ^ 2 := by
              rw [hs2, le_div_iff₀ hγ]; linarith
            constructor <;> nlinarith
          have hm : gaussianReal 0 1 {z | |M.X w z - x| ≤ ε} ≤ ENNReal.ofReal (2 * s) := by
            calc gaussianReal 0 1 {z | |M.X w z - x| ≤ ε}
                ≤ gaussianReal 0 1 (Set.Icc (-M.δ1d / (2 * M.γ1d) - s) (-M.δ1d / (2 * M.γ1d) + s)) :=
                  measure_mono hsub
              _ ≤ volume (Set.Icc (-M.δ1d / (2 * M.γ1d) - s) (-M.δ1d / (2 * M.γ1d) + s)) :=
                  hgv _ measurableSet_Icc
              _ = ENNReal.ofReal (2 * s) := by rw [Real.volume_Icc]; congr 1; ring
          have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
          rw [ENNReal.toReal_ofReal (by positivity)] at h2
          have hp : (s * G * A) ^ 2 = 3 * ε * |M.gStar w - x| := by
            have : (s * G * A) ^ 2 = s ^ 2 * G ^ 2 * A ^ 2 := by ring
            rw [this, hs2, hGsq, hAsq]; field_simp
          have hp0 : 0 ≤ s * G * A := by positivity
          have hp4 : s * G * A ≤ 4 * ε := by nlinarith
          rw [div_le_iff₀ hε2]
          have : 4 / (G * A) * (2 * ε) = 8 * ε / (G * A) := by ring
          rw [this, le_div_iff₀ hGA]
          nlinarith
        · rcases lt_or_gt_of_ne hw with hlt | hgt
          · -- regime (i)
            have hax : |M.gStar w - x| = x - M.gStar w := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
            refine le_trans (hwin (2 / (G * A)) (by positivity) ?_) ?_
            · intro t ht
              have htg : M.gStar w < t := by rw [hax] at hbig; linarith [ht.1]
              have hlam : G * A ≤ M.lam w t := by
                unfold DeltaGamma.lam
                rw [hgs t]
                apply Real.le_sqrt_of_sq_le
                have : (G * A) ^ 2 = M.γ1d * (x - M.gStar w) := by
                  rw [mul_pow, hGsq, hAsq, hax]
                rw [this]; rw [hax] at hbig
                nlinarith [ht.1]
              have hlam0 : 0 < M.lam w t := lt_of_lt_of_le hGA hlam
              have hb : ∀ r, gaussianPDFReal 0 1 r / M.lam w t ≤ 1 / (G * A) := by
                intro r
                calc gaussianPDFReal 0 1 r / M.lam w t ≤ 1 / M.lam w t :=
                      div_le_div_of_nonneg_right (hφle r) hlam0.le
                  _ ≤ 1 / (G * A) := one_div_le_one_div_of_le hGA hlam
              unfold DeltaGamma.Qx DeltaGamma.q1 DeltaGamma.q2
              rw [if_pos htg, if_pos htg]
              have := hb (M.r1 w t); have := hb (M.r2 w t)
              have : 2 / (G * A) = 1 / (G * A) + 1 / (G * A) := by ring
              linarith
            · apply div_le_div_of_nonneg_right (by norm_num) hGA.le
          · -- regime (ii)
            have hax : |M.gStar w - x| = M.gStar w - x := abs_of_pos (by linarith)
            refine le_trans (hwin 0 le_rfl ?_) (by positivity)
            intro t ht
            have htg : ¬ M.gStar w < t := by rw [hax] at hbig; linarith [ht.2]
            unfold DeltaGamma.Qx DeltaGamma.q1 DeltaGamma.q2
            rw [if_neg htg, if_neg htg]; norm_num
      have NULL1 : stdW d' {w | M.gStar w = x} = 0 := by
        have hgm : Measurable M.gStar := by unfold DeltaGamma.gStar DeltaGamma.xi1; fun_prop
        have hSm : MeasurableSet {w | M.gStar w = x} := measurableSet_eq_fun hgm measurable_const
        by_contra hne
        have hle : ∫⁻ w in {w | M.gStar w = x}, (⊤ : ENNReal) ∂(stdW d') ≤
            ∫⁻ w, (ENNReal.ofReal |M.gStar w - x|) ^ (-(1 / 2 : ℝ)) ∂(stdW d') := by
          calc _ = ∫⁻ w in {w | M.gStar w = x}, (ENNReal.ofReal |M.gStar w - x|) ^ (-(1 / 2 : ℝ)) ∂(stdW d') := by
                refine setLIntegral_congr_fun hSm (fun w hw => ?_)
                simp only [Set.mem_setOf_eq] at hw
                rw [hw, sub_self, abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by norm_num)]
            _ ≤ _ := setLIntegral_le_lintegral _ _
        rw [setLIntegral_const, ENNReal.top_mul hne] at hle
        exact absurd (lt_of_le_of_lt hle hfin) (lt_irrefl _)
      have NULL2 : stdW d' {w | M.gStar w < x ∧ (M.Y1 w x = y ∨ M.Y2 w x = y)} = 0 := by
        obtain ⟨k, hk⟩ : ∃ k : ℝ, k = M.γ2d / M.γ1d := ⟨_, rfl⟩
        obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (M.δ2d * M.γ1d - M.γ2d * M.δ1d) / (2 * M.γ1d ^ 2) := ⟨_, rfl⟩
        obtain ⟨P, hP⟩ : ∃ P : (Fin d' → ℝ) → ℝ,
            P = fun w => M.eta w + k * (x - M.xi1 w) - K * M.δ1d - y := ⟨_, rfl⟩
        obtain ⟨S, hS⟩ : ∃ S : (Fin d' → ℝ) → ℝ,
            S = fun w => M.δ1d ^ 2 + 4 * M.γ1d * (x - M.xi1 w) := ⟨_, rfl⟩
        obtain ⟨a, ha⟩ : ∃ a : Fin d' → ℝ, a = fun j => M.δ2 j - k * M.δ1 j := ⟨_, rfl⟩
        obtain ⟨b, hb⟩ : ∃ b : Fin d' → ℝ, b = fun j => M.γ2 j - k * M.γ1 j := ⟨_, rfl⟩
        have ALG : ∀ w, M.gStar w < x → (M.Y1 w x = y ∨ M.Y2 w x = y) → P w ^ 2 = K ^ 2 * S w := by
          intro w hw hY
          have hγ0 : M.γ1d ≠ 0 := hγ.ne'
          have hSpos : 0 < S w := by
            have h4 : 0 < 4 * M.γ1d := by linarith
            have h3 : M.gStar w < x := hw
            unfold DeltaGamma.gStar at h3
            have h5 : M.δ1d ^ 2 / (4 * M.γ1d) * (4 * M.γ1d) = M.δ1d ^ 2 := div_mul_cancel₀ _ h4.ne'
            rw [hS]
            nlinarith
          have hlam : M.lam w x = Real.sqrt (S w) := by rw [hS]; rfl
          have hL : M.lam w x ^ 2 = S w := by rw [hlam, Real.sq_sqrt hSpos.le]
          have hL' : M.lam w x ^ 2 = M.δ1d ^ 2 + 4 * M.γ1d * (x - M.xi1 w) := by rw [hL, hS]
          have e1 : M.Y1 w x - y = P w - K * M.lam w x := by
            rw [hP, hK, hk]; unfold DeltaGamma.Y1 DeltaGamma.r1
            field_simp
            linear_combination (M.γ2d) * hL'
          have e2 : M.Y2 w x - y = P w + K * M.lam w x := by
            rw [hP, hK, hk]; unfold DeltaGamma.Y2 DeltaGamma.r2
            field_simp
            linear_combination (M.γ2d) * hL'
          rcases hY with h | h
          · have : P w = K * M.lam w x := by linarith
            rw [this, mul_pow, hL]
          · have : P w = -(K * M.lam w x) := by linarith
            rw [this, neg_sq, mul_pow, hL]
        have IDENT : ∀ w z, (M.Y w z - y - k * (M.X w z - x) - P w) ^ 2 =
            4 * M.γ1d * K ^ 2 * (M.X w z - x) + K ^ 2 * S w := by
          intro w z
          have hγ0 : M.γ1d ≠ 0 := hγ.ne'
          have hlin : M.Y w z - y - k * (M.X w z - x) - P w = K * (2 * M.γ1d * z + M.δ1d) := by
            rw [hP, hk, hK]; unfold DeltaGamma.X DeltaGamma.Y
            field_simp
            ring
          rw [hlin, hS]; unfold DeltaGamma.X
          ring
        have PEXP : ∀ w, P w = P 0 + ∑ j, (a j * w j + b j * w j ^ 2) := by
          intro w
          have h1 : ∑ j, (a j * w j + b j * w j ^ 2) = ∑ j, (M.δ2 j * w j + M.γ2 j * w j ^ 2) -
              k * ∑ j, (M.δ1 j * w j + M.γ1 j * w j ^ 2) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [ha, hb]; ring
          rw [h1, hP]; simp only [DeltaGamma.eta, DeltaGamma.xi1, Pi.zero_apply]; simp; ring
        have SEXP : ∀ w, S w = S 0 - 4 * M.γ1d * ∑ j, (M.δ1 j * w j + M.γ1 j * w j ^ 2) := by
          intro w
          rw [hS]; simp only [DeltaGamma.xi1, Pi.zero_apply]; simp; ring
        have PUPD : ∀ w j t, P (Function.update w j t) =
            (P w - a j * w j - b j * w j ^ 2) + a j * t + b j * t ^ 2 := by
          intro w j t
          have key : ∀ (g : Fin d' → ℝ → ℝ), ∑ i, g i (Function.update w j t i) =
              ∑ i, g i (w i) + (g j t - g j (w j)) := by
            intro g
            have : ∀ i, g i (Function.update w j t i) =
                g i (w i) + if i = j then g j t - g j (w j) else 0 := by
              intro i; by_cases h : i = j
              · subst h; simp
              · simp [h]
            rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp
          have h2 := key (fun i s => a i * s + b i * s ^ 2)
          rw [PEXP (Function.update w j t), PEXP w, h2]
          ring
        have SUPD : ∀ w j t, S (Function.update w j t) =
            (S w + 4 * M.γ1d * (M.δ1 j * w j + M.γ1 j * w j ^ 2)) + (-4 * M.γ1d * M.δ1 j) * t +
              (-4 * M.γ1d * M.γ1 j) * t ^ 2 := by
          intro w j t
          have key : ∀ (g : Fin d' → ℝ → ℝ), ∑ i, g i (Function.update w j t i) =
              ∑ i, g i (w i) + (g j t - g j (w j)) := by
            intro g
            have : ∀ i, g i (Function.update w j t i) =
                g i (w i) + if i = j then g j t - g j (w j) else 0 := by
              intro i; by_cases h : i = j
              · subst h; simp
              · simp [h]
            rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp
          have h2 := key (fun i s => M.δ1 i * s + M.γ1 i * s ^ 2)
          rw [SEXP (Function.update w j t), SEXP w, h2]
          ring
        have GS : ∀ w, M.gStar w - x = - S w / (4 * M.γ1d) := by
          intro w
          have hγ0 : M.γ1d ≠ 0 := hγ.ne'
          rw [hS]; unfold DeltaGamma.gStar
          field_simp
          ring
        have CURVE : ∀ c1 c2 c3 c4 : ℝ,
            volume {q : ℝ × ℝ | (q.2 - c1 * q.1 - c2) ^ 2 = c3 * q.1 + c4} = 0 := by
          intro c1 c2 c3 c4
          have hm : MeasurableSet {q : ℝ × ℝ | (q.2 - c1 * q.1 - c2) ^ 2 = c3 * q.1 + c4} :=
            measurableSet_eq_fun (by fun_prop) (by fun_prop)
          rw [Measure.volume_eq_prod, Measure.prod_apply hm]
          refine (lintegral_congr (fun a => ?_)).trans lintegral_zero
          refine measure_mono_null (t := {c1 * a + c2 + √(c3 * a + c4), c1 * a + c2 - √(c3 * a + c4)})
            ?_ ((Set.toFinite _).measure_zero _)
          intro b hb
          simp only [Set.mem_preimage, Set.mem_setOf_eq] at hb
          have h0 : 0 ≤ c3 * a + c4 := by rw [← hb]; positivity
          have hs := Real.sq_sqrt h0
          have : (b - c1 * a - c2 - √(c3 * a + c4)) * (b - c1 * a - c2 + √(c3 * a + c4)) = 0 := by
            linear_combination hb - hs
          rcases mul_eq_zero.mp this with h | h
          · left; linarith
          · right; simp only [Set.mem_singleton_iff]; linarith
        have FUB : ∀ F : (Fin d' → ℝ) → ENNReal, Measurable F → ∀ j, ∫⁻ w, F w ∂(stdW d') =
            ∫⁻ w, (∫⁻ t, F (Function.update w j t) ∂(gaussianReal 0 1)) ∂(stdW d') := by
          intro F hF j
          have hU : Measurable (fun p : (Fin d' → ℝ) × ℝ => F (Function.update p.1 j p.2)) :=
            hF.comp measurable_update'
          have hG : Measurable (fun w : Fin d' → ℝ => ∫⁻ t, F (Function.update w j t) ∂(gaussianReal 0 1)) :=
            hU.lintegral_prod_right'
          have hGinv : (fun w : Fin d' → ℝ => ∫⁻ t, (∫⁻ s, F (Function.update (Function.update w j t) j s)
              ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1)) =
              fun w => ∫⁻ t, F (Function.update w j t) ∂(gaussianReal 0 1) := by
            ext w; simp [Function.update_idem]
          unfold stdW
          rw [lintegral_eq_lmarginal_univ (0 : Fin d' → ℝ), lintegral_eq_lmarginal_univ (0 : Fin d' → ℝ),
            lmarginal_erase' _ hF (Finset.mem_univ j), lmarginal_erase' _ hG (Finset.mem_univ j)]
          simp only [Function.update_idem, lintegral_const, measure_univ, mul_one]
        have LINF : ∀ a0 R c : ℝ, a0 ≠ 0 → 0 < c →
            ∫⁻ t, (ENNReal.ofReal (c * (R + a0 * t) ^ 2)) ^ (-(1 / 2 : ℝ)) ∂(gaussianReal 0 1) = ⊤ := by
          intro a0 R c ha0 hc
          obtain ⟨t0, ht0⟩ : ∃ t0 : ℝ, t0 = -R / a0 := ⟨_, rfl⟩
          have hRt : ∀ t, R + a0 * t = a0 * (t - t0) := by
            intro t; rw [ht0]; field_simp; ring
          obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(|t0| + 1) ^ 2 / 2) :=
            ⟨_, rfl⟩
          have hmpos : 0 < m := by rw [hm]; positivity
          have hpdf : ∀ t ∈ Set.Ioo t0 (t0 + 1), ENNReal.ofReal m ≤ gaussianPDF 0 1 t := by
            intro t ht
            rw [gaussianPDF_def, gaussianPDFReal_def]
            apply ENNReal.ofReal_le_ofReal
            rw [hm]
            simp only [NNReal.coe_one, sub_zero, mul_one]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            have h1 : |t| ≤ |t0| + 1 :=
              abs_le.mpr ⟨by linarith [neg_abs_le t0, ht.1], by linarith [le_abs_self t0, ht.2]⟩
            have h2 : t ^ 2 ≤ (|t0| + 1) ^ 2 := by
              rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) h1 2
            linarith
          have hfm : Measurable (fun t => (ENNReal.ofReal (c * (R + a0 * t) ^ 2)) ^ (-(1 / 2 : ℝ))) := by
            fun_prop
          have hinf : ∫⁻ t in Set.Ioo t0 (t0 + 1), ENNReal.ofReal ((t - t0)⁻¹) = ⊤ := by
            have hni : ¬ IntegrableOn (fun t => (t - t0)⁻¹) (Set.Ioo t0 (t0 + 1)) := by
              intro h
              have h2 : IntervalIntegrable (fun t => (t - t0)⁻¹) volume t0 (t0 + 1) := by
                rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]; exact h
              rw [intervalIntegrable_sub_inv_iff] at h2
              rcases h2 with h2 | h2
              · linarith
              · exact h2 Set.left_mem_uIcc
            by_contra hne
            apply hni
            refine ⟨(by fun_prop : Measurable (fun t : ℝ => (t - t0)⁻¹)).aestronglyMeasurable, ?_⟩
            rw [hasFiniteIntegral_iff_ofReal]
            · exact lt_top_iff_ne_top.mpr hne
            · exact (ae_restrict_iff' measurableSet_Ioo).mpr
                (Eventually.of_forall fun t ht => inv_nonneg.mpr (by linarith [ht.1]))
          rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
            lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hfm]
          refine eq_top_iff.mpr ?_
          have hk : 0 < m / (Real.sqrt c * |a0|) := by
            have := Real.sqrt_pos.mpr hc; have := abs_pos.mpr ha0; positivity
          calc (⊤ : ENNReal) = ENNReal.ofReal (m / (Real.sqrt c * |a0|)) *
                ∫⁻ t in Set.Ioo t0 (t0 + 1), ENNReal.ofReal ((t - t0)⁻¹) := by
                rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hk).ne']
            _ = ∫⁻ t in Set.Ioo t0 (t0 + 1), ENNReal.ofReal (m / (Real.sqrt c * |a0|)) *
                ENNReal.ofReal ((t - t0)⁻¹) := (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
            _ ≤ ∫⁻ t in Set.Ioo t0 (t0 + 1), (gaussianPDF 0 1 *
                fun t => (ENNReal.ofReal (c * (R + a0 * t) ^ 2)) ^ (-(1 / 2 : ℝ))) t := by
              refine setLIntegral_mono' measurableSet_Ioo (fun t ht => ?_)
              have hs : 0 < t - t0 := by linarith [ht.1]
              have hpos : 0 < c * (R + a0 * t) ^ 2 := by
                rw [hRt]; have := mul_ne_zero ha0 hs.ne'; positivity
              simp only [Pi.mul_apply]
              rw [ENNReal.ofReal_rpow_of_pos hpos]
              have heq : (c * (R + a0 * t) ^ 2) ^ (-(1 / 2 : ℝ)) = (Real.sqrt c * |a0| * (t - t0))⁻¹ := by
                rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul hc.le, hRt,
                  Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hs, mul_assoc]
              rw [heq, ← ENNReal.ofReal_mul hk.le]
              calc ENNReal.ofReal (m / (Real.sqrt c * |a0|) * (t - t0)⁻¹)
                  = ENNReal.ofReal m * ENNReal.ofReal ((Real.sqrt c * |a0| * (t - t0))⁻¹) := by
                    rw [← ENNReal.ofReal_mul hmpos.le]; congr 1; field_simp
                _ ≤ _ := mul_le_mul' (hpdf t ht) le_rfl
            _ ≤ _ := setLIntegral_le_lintegral _ _
        have ROOTS : ∀ R a0 b0 T c e K0 : ℝ,
            (∃ t, (R + a0 * t + b0 * t ^ 2) ^ 2 ≠ K0 ^ 2 * (T + c * t + e * t ^ 2)) →
            gaussianReal 0 1 {t | (R + a0 * t + b0 * t ^ 2) ^ 2 = K0 ^ 2 * (T + c * t + e * t ^ 2)} = 0 := by
          intro R a0 b0 T c e K0 hex
          classical
          set q : Polynomial ℝ := (Polynomial.C R + Polynomial.C a0 * Polynomial.X +
              Polynomial.C b0 * Polynomial.X ^ 2) ^ 2 - Polynomial.C (K0 ^ 2) *
              (Polynomial.C T + Polynomial.C c * Polynomial.X + Polynomial.C e * Polynomial.X ^ 2) with hq
          have hev : ∀ t, q.eval t = (R + a0 * t + b0 * t ^ 2) ^ 2 - K0 ^ 2 * (T + c * t + e * t ^ 2) := by
            intro t; simp [hq]
          have hq0 : q ≠ 0 := by
            obtain ⟨t, ht⟩ := hex
            intro h
            have := hev t
            rw [h, Polynomial.eval_zero] at this
            exact ht (by linarith)
          have hsub : {t | (R + a0 * t + b0 * t ^ 2) ^ 2 = K0 ^ 2 * (T + c * t + e * t ^ 2)} ⊆
              (q.roots.toFinset : Set ℝ) := by
            intro t ht
            simp only [Set.mem_setOf_eq] at ht
            simp only [Finset.mem_coe, Multiset.mem_toFinset]
            rw [Polynomial.mem_roots hq0, Polynomial.IsRoot, hev t, ht, sub_self]
          have hfin : (volume : Measure ℝ) (q.roots.toFinset : Set ℝ) = 0 :=
            (Finset.finite_toSet _).measure_zero _
          exact gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_mono_null hsub hfin)
        have DEG : ∀ R a0 b0 T c e K0 : ℝ,
            (∀ t, (R + a0 * t + b0 * t ^ 2) ^ 2 = K0 ^ 2 * (T + c * t + e * t ^ 2)) →
            b0 = 0 ∧ a0 ^ 2 = K0 ^ 2 * e ∧ (a0 = 0 → K0 ^ 2 * c = 0) := by
          intro R a0 b0 T c e K0 hf
          have h0 := hf 0
          have h1 := hf 1
          have h2 := hf (-1)
          have h3 := hf 2
          have h4 := hf (-2)
          have hb2 : 24 * b0 ^ 2 = 0 := by
            linear_combination h3 - 4 * h1 + 6 * h0 - 4 * h2 + h4
          have hb : b0 = 0 := by
            have : b0 ^ 2 = 0 := by linarith
            exact pow_eq_zero_iff (two_ne_zero) |>.mp this
          subst hb
          refine ⟨rfl, ?_, ?_⟩
          · linear_combination (h1 + h2 - 2 * h0) / 2
          · intro ha
            subst ha
            linear_combination (h2 - h1) / 2
        have hPm : Measurable P := by
          rw [hP]; unfold DeltaGamma.eta DeltaGamma.xi1; fun_prop
        have hSm : Measurable S := by
          rw [hS]; unfold DeltaGamma.xi1; fun_prop
        have hZm : MeasurableSet {w : Fin d' → ℝ | P w ^ 2 = K ^ 2 * S w} :=
          measurableSet_eq_fun (hPm.pow_const 2) (measurable_const.mul hSm)
        refine measure_mono_null (fun w hw => ALG w hw.1 hw.2) ?_
        show stdW d' {w | P w ^ 2 = K ^ 2 * S w} = 0
        by_cases hII : ∀ j, a j = 0 ∧ b j = 0 ∧ K ^ 2 * M.δ1 j = 0 ∧ K ^ 2 * M.γ1 j = 0
        · have hPc : ∀ w, P w = P 0 := by
            intro w; rw [PEXP w]; simp [(hII _).1, (hII _).2.1]
          have hSc : ∀ w, K ^ 2 * S w = K ^ 2 * S 0 := by
            intro w; rw [SEXP w, mul_sub, Finset.mul_sum, Finset.mul_sum]
            have : ∀ j, K ^ 2 * (4 * M.γ1d * (M.δ1 j * w j + M.γ1 j * w j ^ 2)) = 0 := by
              intro j; have h1 := (hII j).2.2.1; have h2 := (hII j).2.2.2
              linear_combination (4 * M.γ1d * w j) * h1 + (4 * M.γ1d * w j ^ 2) * h2
            simp [this]
          by_cases hE : P 0 ^ 2 = K ^ 2 * S 0
          · exfalso
            have hXYm : Measurable (fun p : (Fin d' → ℝ) × ℝ => (M.X p.1 p.2, M.Y p.1 p.2)) := by
              unfold DeltaGamma.X DeltaGamma.Y DeltaGamma.xi1 DeltaGamma.eta; fun_prop
            have hC0 := CURVE k (y - k * x + P 0) (4 * M.γ1d * K ^ 2) (K ^ 2 * S 0 - 4 * M.γ1d * K ^ 2 * x)
            have hC1 := hdens hC0
            have hCm : MeasurableSet {q : ℝ × ℝ | (q.2 - k * q.1 - (y - k * x + P 0)) ^ 2 =
                (4 * M.γ1d * K ^ 2) * q.1 + (K ^ 2 * S 0 - 4 * M.γ1d * K ^ 2 * x)} :=
              measurableSet_eq_fun (by fun_prop) (by fun_prop)
            unfold lawXY at hC1
            rw [Measure.map_apply hXYm hCm] at hC1
            have hpre : (fun p : (Fin d' → ℝ) × ℝ => (M.X p.1 p.2, M.Y p.1 p.2)) ⁻¹'
                {q : ℝ × ℝ | (q.2 - k * q.1 - (y - k * x + P 0)) ^ 2 =
                (4 * M.γ1d * K ^ 2) * q.1 + (K ^ 2 * S 0 - 4 * M.γ1d * K ^ 2 * x)} = Set.univ := by
              ext p
              simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_univ, iff_true]
              have h1 := IDENT p.1 p.2
              rw [hPc p.1, hSc p.1] at h1
              linear_combination h1
            rw [hpre] at hC1
            have : IsProbabilityMeasure (lawZ d') := by unfold lawZ; infer_instance
            simp at hC1
          · have hem : {w | P w ^ 2 = K ^ 2 * S w} = ∅ := by
              ext w
              simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
              intro h; apply hE; rw [← hPc w, ← hSc w]; exact h
            rw [hem]; exact measure_empty
        · push_neg at hII
          obtain ⟨j, hj⟩ := hII
          have hFm : Measurable (fun w => (ENNReal.ofReal |M.gStar w - x|) ^ (-(1 / 2 : ℝ))) := by
            unfold DeltaGamma.gStar DeltaGamma.xi1; fun_prop
          have hGm : Measurable (fun w => ∫⁻ t, (ENNReal.ofReal |M.gStar (Function.update w j t) - x|) ^
              (-(1 / 2 : ℝ)) ∂(gaussianReal 0 1)) := by
            have hU : Measurable (fun p : (Fin d' → ℝ) × ℝ =>
                (ENNReal.ofReal |M.gStar (Function.update p.1 j p.2) - x|) ^ (-(1 / 2 : ℝ))) :=
              hFm.comp measurable_update'
            exact hU.lintegral_prod_right'
          have hGfin : ∀ᵐ w ∂(stdW d'), (∫⁻ t, (ENNReal.ofReal |M.gStar (Function.update w j t) - x|) ^
              (-(1 / 2 : ℝ)) ∂(gaussianReal 0 1)) < ⊤ := by
            refine ae_lt_top hGm ?_
            rw [← FUB _ hFm j]; exact hfin.ne
          have SLICE : ∀ w, (∫⁻ t, (ENNReal.ofReal |M.gStar (Function.update w j t) - x|) ^
              (-(1 / 2 : ℝ)) ∂(gaussianReal 0 1)) ≠ ⊤ →
              gaussianReal 0 1 {t | P (Function.update w j t) ^ 2 = K ^ 2 * S (Function.update w j t)} = 0 := by
            intro w hw
            have hset : {t | P (Function.update w j t) ^ 2 = K ^ 2 * S (Function.update w j t)} =
                {t | ((P w - a j * w j - b j * w j ^ 2) + a j * t + b j * t ^ 2) ^ 2 = K ^ 2 *
                  ((S w + 4 * M.γ1d * (M.δ1 j * w j + M.γ1 j * w j ^ 2)) + (-4 * M.γ1d * M.δ1 j) * t +
                    (-4 * M.γ1d * M.γ1 j) * t ^ 2)} := by
              ext t; simp only [Set.mem_setOf_eq, PUPD, SUPD]
            rw [hset]
            by_cases hex : ∃ t, ((P w - a j * w j - b j * w j ^ 2) + a j * t + b j * t ^ 2) ^ 2 ≠ K ^ 2 *
                  ((S w + 4 * M.γ1d * (M.δ1 j * w j + M.γ1 j * w j ^ 2)) + (-4 * M.γ1d * M.δ1 j) * t +
                    (-4 * M.γ1d * M.γ1 j) * t ^ 2)
            · exact ROOTS _ _ _ _ _ _ _ hex
            · push_neg at hex
              exfalso
              obtain ⟨hb0, ha2, ha0⟩ := DEG _ _ _ _ _ _ _ hex
              have h4 : (-4 * M.γ1d) ≠ 0 := by linarith
              have haj : a j ≠ 0 := by
                intro h0
                have h1 := ha0 h0
                have h2 : (-4 * M.γ1d) * (K ^ 2 * M.γ1 j) = 0 := by
                  rw [h0] at ha2; linear_combination -ha2
                have h3 : (-4 * M.γ1d) * (K ^ 2 * M.δ1 j) = 0 := by
                  linear_combination h1
                exact hj h0 hb0 ((mul_eq_zero.mp h3).resolve_left h4) ((mul_eq_zero.mp h2).resolve_left h4)
              have hK : K ≠ 0 := by
                intro hK0; apply haj; rw [hK0] at ha2
                have : a j ^ 2 = 0 := by rw [ha2]; ring
                exact pow_eq_zero_iff (two_ne_zero) |>.mp this
              have hK2 : 0 < K ^ 2 := by positivity
              apply hw
              rw [← LINF (a j) (P w - a j * w j - b j * w j ^ 2) (1 / (4 * M.γ1d * K ^ 2)) haj (by positivity)]
              refine lintegral_congr fun t => ?_
              congr 2
              have ht := hex t
              rw [hb0] at ht ⊢
              rw [GS, SUPD]
              have hSnn : 0 ≤ (S w + 4 * M.γ1d * (M.δ1 j * w j + M.γ1 j * w j ^ 2)) + (-4 * M.γ1d * M.δ1 j) * t +
                    (-4 * M.γ1d * M.γ1 j) * t ^ 2 := by
                by_contra hneg
                push_neg at hneg
                have : K ^ 2 * ((S w + 4 * M.γ1d * (M.δ1 j * w j + M.γ1 j * w j ^ 2)) + (-4 * M.γ1d * M.δ1 j) * t +
                    (-4 * M.γ1d * M.γ1 j) * t ^ 2) < 0 := mul_neg_of_pos_of_neg hK2 hneg
                nlinarith [sq_nonneg (P w - a j * w j - 0 * w j ^ 2 + a j * t + 0 * t ^ 2)]
              rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg hSnn (by linarith))]
              field_simp
              linear_combination -ht
          have hZ := FUB (Set.indicator {w | P w ^ 2 = K ^ 2 * S w} 1) (measurable_one.indicator hZm) j
          rw [lintegral_indicator_one hZm] at hZ
          rw [hZ]
          have hslm : ∀ w : Fin d' → ℝ, Measurable (fun t : ℝ => Function.update w j t) := fun w =>
            measurable_update w
          refine (lintegral_congr_ae ?_).trans lintegral_zero
          filter_upwards [hGfin] with w hw
          rw [show (fun t => Set.indicator {w | P w ^ 2 = K ^ 2 * S w} 1 (Function.update w j t)) =
              Set.indicator {t | P (Function.update w j t) ^ 2 = K ^ 2 * S (Function.update w j t)} 1 from by
            ext t; simp [Set.indicator]]
          have hm' : MeasurableSet {t | P (Function.update w j t) ^ 2 = K ^ 2 * S (Function.update w j t)} :=
            hZm.preimage (hslm w)
          rw [lintegral_indicator_one hm']
          exact SLICE w hw.ne
      -- assembly
      have hNum : ∀ ε, (lawZ d' {p | M.Y p.1 p.2 ≤ y ∧ |M.X p.1 p.2 - x| ≤ ε}).toReal =
          ∫ w, (gaussianReal 0 1 {z | M.Y w z ≤ y ∧ |M.X w z - x| ≤ ε}).toReal ∂(stdW d') := by
        intro ε
        have hXm : Measurable (fun p : (Fin d' → ℝ) × ℝ => M.X p.1 p.2) := by
          unfold DeltaGamma.X DeltaGamma.xi1; fun_prop
        have hYm : Measurable (fun p : (Fin d' → ℝ) × ℝ => M.Y p.1 p.2) := by
          unfold DeltaGamma.Y DeltaGamma.eta; fun_prop
        have hm : MeasurableSet {p : (Fin d' → ℝ) × ℝ | M.Y p.1 p.2 ≤ y ∧ |M.X p.1 p.2 - x| ≤ ε} :=
          (measurableSet_le hYm measurable_const).inter
            (measurableSet_le ((hXm.sub_const x).abs) measurable_const)
        unfold lawZ
        rw [Measure.prod_apply hm, ← integral_toReal (measurable_measure_prodMk_left hm).aemeasurable
          (Filter.Eventually.of_forall (fun w => measure_lt_top _ _))]
        rfl
      have hDen : ∀ ε, (lawZ d' {p | |M.X p.1 p.2 - x| ≤ ε}).toReal =
          ∫ w, (gaussianReal 0 1 {z | |M.X w z - x| ≤ ε}).toReal ∂(stdW d') := by
        intro ε
        have hXm : Measurable (fun p : (Fin d' → ℝ) × ℝ => M.X p.1 p.2) := by
          unfold DeltaGamma.X DeltaGamma.xi1; fun_prop
        have hm : MeasurableSet {p : (Fin d' → ℝ) × ℝ | |M.X p.1 p.2 - x| ≤ ε} :=
          measurableSet_le ((hXm.sub_const x).abs) measurable_const
        unfold lawZ
        rw [Measure.prod_apply hm, ← integral_toReal (measurable_measure_prodMk_left hm).aemeasurable
          (Filter.Eventually.of_forall (fun w => measure_lt_top _ _))]
        rfl
      have LIMN : Tendsto (fun ε => (∫ w, (gaussianReal 0 1 {z | M.Y w z ≤ y ∧ |M.X w z - x| ≤ ε}).toReal ∂(stdW d')) / (2 * ε))
          (𝓝[>] 0) (𝓝 (EQy M y x)) := by
        obtain ⟨C, hC, hdom⟩ := DOM
        have hXm : Measurable (fun p : (Fin d' → ℝ) × ℝ => M.X p.1 p.2) := by
          unfold DeltaGamma.X DeltaGamma.xi1; fun_prop
        have hYm : Measurable (fun p : (Fin d' → ℝ) × ℝ => M.Y p.1 p.2) := by
          unfold DeltaGamma.Y DeltaGamma.eta; fun_prop
        have hgm : Measurable M.gStar := by unfold DeltaGamma.gStar DeltaGamma.xi1; fun_prop
        have hae1 : ∀ᵐ w ∂(stdW d'), M.gStar w ≠ x := by
          rw [ae_iff]; simp only [ne_eq, not_not]; exact NULL1
        have hae2 : ∀ᵐ w ∂(stdW d'), ¬ (M.gStar w < x ∧ (M.Y1 w x = y ∨ M.Y2 w x = y)) := by
          rw [ae_iff]; simp only [not_not]; exact NULL2
        have hbint : Integrable (fun w => C * |M.gStar w - x| ^ (-(1 / 2 : ℝ))) (stdW d') := by
          refine ⟨(Measurable.aestronglyMeasurable (by fun_prop)), ?_⟩
          rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun w => by positivity))]
          have : ∫⁻ w, ENNReal.ofReal (C * |M.gStar w - x| ^ (-(1 / 2 : ℝ))) ∂(stdW d') =
              ENNReal.ofReal C * ∫⁻ w, (ENNReal.ofReal |M.gStar w - x|) ^ (-(1 / 2 : ℝ)) ∂(stdW d') := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr_ae ?_
            filter_upwards [hae1] with w hw
            rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_rpow_of_pos (abs_pos.mpr (sub_ne_zero.mpr hw))]
          rw [this]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
        have hfun : (fun ε => (∫ w, (gaussianReal 0 1 {z | M.Y w z ≤ y ∧ |M.X w z - x| ≤ ε}).toReal ∂(stdW d')) / (2 * ε))
            = fun ε => ∫ w, (gaussianReal 0 1 {z | M.Y w z ≤ y ∧ |M.X w z - x| ≤ ε}).toReal / (2 * ε) ∂(stdW d') := by
          funext ε; rw [integral_div]
        rw [hfun]
        unfold EQy
        refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hbint ?_
        · refine Filter.Eventually.of_forall (fun ε => ?_)
          have hm : MeasurableSet {p : (Fin d' → ℝ) × ℝ | M.Y p.1 p.2 ≤ y ∧ |M.X p.1 p.2 - x| ≤ ε} :=
            (measurableSet_le hYm measurable_const).inter
              (measurableSet_le ((hXm.sub_const x).abs) measurable_const)
          exact ((measurable_measure_prodMk_left hm).ennreal_toReal.div_const _).aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          filter_upwards [hae1] with w hw
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          refine le_trans ?_ (hdom w hw ε hε)
          gcongr
          · exact measure_ne_top _ _
          · exact fun hz => hz.2
        · filter_upwards [hae1, hae2] with w hw hw2
          have hQy0 : ∀ t, 0 ≤ M.Qy y t w := by
            intro t; unfold DeltaGamma.Qy
            split_ifs <;> simp [hq1 w t, hq2 w t, add_nonneg]
          have hA := AVG (fun t => M.Qy y t w) hQy0
            (CONTY w hw (fun hlt => ⟨fun h => hw2 ⟨hlt, Or.inl h⟩, fun h => hw2 ⟨hlt, Or.inr h⟩⟩))
          refine hA.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          rw [KEYY w ε hε]
      have LIMD : Tendsto (fun ε => (∫ w, (gaussianReal 0 1 {z | |M.X w z - x| ≤ ε}).toReal ∂(stdW d')) / (2 * ε))
          (𝓝[>] 0) (𝓝 (EQ M x)) := by
        obtain ⟨C, hC, hdom⟩ := DOM
        have hXm : Measurable (fun p : (Fin d' → ℝ) × ℝ => M.X p.1 p.2) := by
          unfold DeltaGamma.X DeltaGamma.xi1; fun_prop
        have hgm : Measurable M.gStar := by unfold DeltaGamma.gStar DeltaGamma.xi1; fun_prop
        have hae1 : ∀ᵐ w ∂(stdW d'), M.gStar w ≠ x := by
          rw [ae_iff]; simp only [ne_eq, not_not]; exact NULL1
        have hbint : Integrable (fun w => C * |M.gStar w - x| ^ (-(1 / 2 : ℝ))) (stdW d') := by
          refine ⟨(Measurable.aestronglyMeasurable (by fun_prop)), ?_⟩
          rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun w => by positivity))]
          have : ∫⁻ w, ENNReal.ofReal (C * |M.gStar w - x| ^ (-(1 / 2 : ℝ))) ∂(stdW d') =
              ENNReal.ofReal C * ∫⁻ w, (ENNReal.ofReal |M.gStar w - x|) ^ (-(1 / 2 : ℝ)) ∂(stdW d') := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr_ae ?_
            filter_upwards [hae1] with w hw
            rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_rpow_of_pos (abs_pos.mpr (sub_ne_zero.mpr hw))]
          rw [this]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
        have hfun : (fun ε => (∫ w, (gaussianReal 0 1 {z | |M.X w z - x| ≤ ε}).toReal ∂(stdW d')) / (2 * ε))
            = fun ε => ∫ w, (gaussianReal 0 1 {z | |M.X w z - x| ≤ ε}).toReal / (2 * ε) ∂(stdW d') := by
          funext ε; rw [integral_div]
        rw [hfun]
        unfold EQ
        refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hbint ?_
        · refine Filter.Eventually.of_forall (fun ε => ?_)
          have hm : MeasurableSet {p : (Fin d' → ℝ) × ℝ | |M.X p.1 p.2 - x| ≤ ε} :=
            measurableSet_le ((hXm.sub_const x).abs) measurable_const
          exact ((measurable_measure_prodMk_left hm).ennreal_toReal.div_const _).aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          filter_upwards [hae1] with w hw
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact hdom w hw ε hε
        · filter_upwards [hae1] with w hw
          have hA := AVG (fun t => M.Qx t w) (fun t => add_nonneg (hq1 w t) (hq2 w t)) (CONTX w hw)
          refine hA.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          rw [KEYX w ε hε]
      have hfin' := LIMN.div LIMD hpos.ne'
      refine hfin'.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [condRatio, hNum, hDen]
      have h2 : (2 * ε) ≠ 0 := by positivity
      simp only [Pi.div_apply]
      rw [div_div_div_cancel_right₀ h2])
