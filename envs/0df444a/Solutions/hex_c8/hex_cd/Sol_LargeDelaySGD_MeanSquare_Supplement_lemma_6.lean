-- Prove2me | solution 1 for LargeDelaySGD.MeanSquare.Supplement.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:24:49.934808+00:00
-- url     : https://prove2.me/submissions/c0d76759-470e-4d98-858e-8f91cb72a3ec

import Mathlib
import Definitions.hex_f5.hex_46.Def_LargeDelaySGD_MeanSquare_Model
import Definitions.hex_aa.hex_2a.Def_SolodovSvaiterVI_Alg21_projOnto
import Definitions.hex_04.hex_f0.Def_LargeDelaySGD_MeanSquare_Supplement_Constrained
import Definitions.hex_1f.hex_89.Def_StochApproxDyn_LimitSet_AsymptoticPseudotrajectory

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

open LargeDelaySGD
open LargeDelaySGD.MeanSquare
open LargeDelaySGD.MeanSquare.Supplement

theorem solution {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (hXc : IsCompact X) (hXcv : Convex ℝ X) (hXne : X.Nonempty)
    (hA1 : ConstrainedAssumption1 F μ X)
    (α : ℕ → ℝ) (s : ℕ → ℕ) (hA2 : Assumption2 α s)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : ℕ → Ω → Ξ) (hω : IIDNoise P μ ω)
    (Y₀ : EuclideanSpace ℝ (Fin d)) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hY : IsLazyDASGD F X α s ω Y₀ Y)
    (Pf : Flow ℝ≥0 (EuclideanSpace ℝ (Fin d))) (hP : IsMeanFieldFlow F μ X Pf) :
    ∀ᵐ a ∂P, StochApproxDyn.LimitSet.IsAsymptoticPseudotrajectory Pf
      (affineInterp α (fun n => Y n a)) := by
        have _instCS : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin d)) := IsBoundedSMul.continuousSMul
        have pA : (∀ y : EuclideanSpace ℝ (Fin d), proj X y ∈ X) ∧
          (∀ y z : EuclideanSpace ℝ (Fin d), ‖proj X y - proj X z‖ ≤ ‖y - z‖) ∧
          (∃ L : ℝ, 0 ≤ L ∧ ∀ y z : EuclideanSpace ℝ (Fin d),
            ‖meanGrad F μ (proj X y) - meanGrad F μ (proj X z)‖ ≤ L * ‖y - z‖) ∧
          (∃ G : ℝ, 0 ≤ G ∧ ∀ y : EuclideanSpace ℝ (Fin d), ‖meanGrad F μ (proj X y)‖ ≤ G) := by
          classical
          have hspec : ∀ y : EuclideanSpace ℝ (Fin d),
              proj X y ∈ X ∧ ∀ q ∈ X, ‖y - proj X y‖ ≤ ‖y - q‖ := by
            intro y
            have hex : ∃ p ∈ X, ∀ q ∈ X, ‖y - p‖ ≤ ‖y - q‖ := by
              obtain ⟨p, hp, hmin⟩ := hXc.exists_isMinOn hXne
                (show Continuous (fun q : EuclideanSpace ℝ (Fin d) => ‖y - q‖) by fun_prop).continuousOn
              exact ⟨p, hp, fun q hq => hmin hq⟩
            show SolodovSvaiterVI.Alg21.projOnto X y ∈ X ∧
              ∀ q ∈ X, ‖y - SolodovSvaiterVI.Alg21.projOnto X y‖ ≤ ‖y - q‖
            unfold SolodovSvaiterVI.Alg21.projOnto
            rw [dif_pos hex]
            exact Classical.choose_spec hex
          have hvi : ∀ y : EuclideanSpace ℝ (Fin d), ∀ x ∈ X,
              inner ℝ (y - proj X y) (x - proj X y) ≤ 0 := by
            intro y
            obtain ⟨hpX, hmin⟩ := hspec y
            have : Nonempty X := ⟨⟨proj X y, hpX⟩⟩
            have hbdd : BddBelow (Set.range fun w : X => ‖y - (w : EuclideanSpace ℝ (Fin d))‖) :=
              ⟨0, Set.forall_mem_range.2 fun w => norm_nonneg _⟩
            have heq : ‖y - proj X y‖ = ⨅ w : X, ‖y - (w : EuclideanSpace ℝ (Fin d))‖ := by
              apply le_antisymm
              · exact le_ciInf (fun w => hmin w w.2)
              · exact ciInf_le hbdd (⟨proj X y, hpX⟩ : X)
            exact (norm_eq_iInf_iff_real_inner_le_zero hXcv hpX).1 heq
          have hne : ∀ y z : EuclideanSpace ℝ (Fin d), ‖proj X y - proj X z‖ ≤ ‖y - z‖ := by
            intro y z
            have h1 := hvi y (proj X z) (hspec z).1
            have h2 := hvi z (proj X y) (hspec y).1
            have key : inner ℝ (y - z) (proj X y - proj X z) - ‖proj X y - proj X z‖ ^ 2
                = -(inner ℝ (y - proj X y) (proj X z - proj X y)
                    + inner ℝ (z - proj X z) (proj X y - proj X z)) := by
              rw [← real_inner_self_eq_norm_sq]
              simp only [inner_sub_left, inner_sub_right, real_inner_comm]
              ring
            have h3 : ‖proj X y - proj X z‖ ^ 2 ≤ ‖y - z‖ * ‖proj X y - proj X z‖ := by
              have := real_inner_le_norm (y - z) (proj X y - proj X z)
              linarith
            have ha := norm_nonneg (proj X y - proj X z)
            have hb := norm_nonneg (y - z)
            nlinarith
          obtain ⟨L, hL⟩ := hA1.lipschitz
          have hlip : ∀ y z : EuclideanSpace ℝ (Fin d),
              ‖meanGrad F μ (proj X y) - meanGrad F μ (proj X z)‖ ≤ (L : ℝ) * ‖y - z‖ := by
            intro y z
            calc ‖meanGrad F μ (proj X y) - meanGrad F μ (proj X z)‖
                ≤ (L : ℝ) * ‖proj X y - proj X z‖ := hL.norm_sub_le (hspec y).1 (hspec z).1
              _ ≤ (L : ℝ) * ‖y - z‖ := mul_le_mul_of_nonneg_left (hne y z) L.2
          refine ⟨fun y => (hspec y).1, hne, ⟨L, L.2, hlip⟩, ?_⟩
          obtain ⟨x0, hx0⟩ := hXne
          obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 hXc.isBounded
          have hC0 : 0 ≤ C := le_trans dist_nonneg (hC hx0 hx0)
          refine ⟨‖meanGrad F μ x0‖ + L * C, by positivity, fun y => ?_⟩
          have hp := (hspec y).1
          have h1 : ‖meanGrad F μ (proj X y) - meanGrad F μ x0‖ ≤ (L : ℝ) * ‖proj X y - x0‖ :=
            hL.norm_sub_le hp hx0
          have h2 : ‖proj X y - x0‖ ≤ C := by rw [← dist_eq_norm]; exact hC hp hx0
          have h3 := norm_le_insert' (meanGrad F μ (proj X y)) (meanGrad F μ x0)
          have h4 : (L : ℝ) * ‖proj X y - x0‖ ≤ L * C := mul_le_mul_of_nonneg_left h2 L.2
          have h5 := norm_sub_norm_le (meanGrad F μ (proj X y)) (meanGrad F μ x0)
          linarith
        obtain ⟨hproj, hprojL, ⟨L, hL0, hL⟩, ⟨G, hG0, hG⟩⟩ := pA
        have pB1 : ∀ (α : ℕ → ℝ) (s : ℕ → ℕ) (hα : ∀ n, 0 < α n) (hs : ∀ n, s n ≤ n)
            (hreg : LargeDelaySGD.MeanSquare.BoundedRegime α s),
            Summable (fun n => α n ^ 2) ∧ ¬ Summable α ∧ Tendsto s atTop atTop ∧
            Tendsto (fun n => ∑ r ∈ Finset.Ico (s n) n, α (r + 1)) atTop (𝓝 0) := by
          clear hY hω hP hA1 hA2 hXc hXcv hXne
          intro α s hα hs hreg
          obtain ⟨⟨D, hD⟩, hsq, hns⟩ := hreg
          have hα0 : Tendsto α atTop (𝓝 0) := by
            have h1 := (hsq.tendsto_atTop_zero).sqrt
            rw [Real.sqrt_zero] at h1
            refine h1.congr (fun n => ?_)
            exact Real.sqrt_sq (hα n).le
          have hsT : Tendsto s atTop atTop := by
            rw [tendsto_atTop_atTop]
            intro b
            refine ⟨b + D, fun a ha => ?_⟩
            have := hD a
            omega
          refine ⟨hsq, hns, hsT, ?_⟩
          have hg : Tendsto (fun n => ∑ k ∈ Finset.range D, α (n - D + k + 1)) atTop (𝓝 0) := by
            rw [show (0:ℝ) = ∑ k ∈ Finset.range D, (0:ℝ) by simp]
            refine tendsto_finsetSum _ (fun k _ => ?_)
            refine hα0.comp ?_
            rw [tendsto_atTop_atTop]
            intro b
            refine ⟨b + D, fun a ha => ?_⟩
            omega
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
          · exact Eventually.of_forall (fun n => Finset.sum_nonneg (fun r _ => (hα _).le))
          · filter_upwards [eventually_ge_atTop D] with n hn
            have hsub : Finset.Ico (s n) n ⊆ Finset.Ico (n - D) n := by
              intro r hr
              simp only [Finset.mem_Ico] at hr ⊢
              have := hD n
              omega
            calc ∑ r ∈ Finset.Ico (s n) n, α (r + 1)
                ≤ ∑ r ∈ Finset.Ico (n - D) n, α (r + 1) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => (hα _).le)
              _ = ∑ k ∈ Finset.range D, α (n - D + k + 1) := by
                  rw [Finset.sum_Ico_eq_sum_range]
                  rw [show n - (n - D) = D by omega]
        have pB2 : ∀ (α : ℕ → ℝ) (s : ℕ → ℕ) (hα : ∀ n, 0 < α n) (hs : ∀ n, s n ≤ n)
            (hreg : LargeDelaySGD.MeanSquare.SublinearRegime α s),
            Summable (fun n => α n ^ 2) ∧ ¬ Summable α ∧ Tendsto s atTop atTop ∧
            Tendsto (fun n => ∑ r ∈ Finset.Ico (s n) n, α (r + 1)) atTop (𝓝 0) := by
          clear hY hω hP hA1 hA2 hXc hXcv hXne
          intro α s hα hs hreg
          obtain ⟨p, hp0, hp1, ⟨K, hK⟩, c, hc, N, hN⟩ := hreg
          have hshift : ∀ n, α (n + N) = c / ((n + N : ℕ) : ℝ) := fun n => hN _ (by omega)
          have hsq : Summable (fun n => α n ^ 2) := by
            rw [← summable_nat_add_iff N]
            have h1 : Summable (fun n : ℕ => 1 / ((n + N : ℕ) : ℝ) ^ 2) :=
              (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) N).mpr
                (Real.summable_one_div_nat_pow.mpr (by norm_num))
            refine (h1.mul_left (c ^ 2)).congr (fun n => ?_)
            rw [hshift n, div_pow]
            ring
          have hns : ¬ Summable α := by
            intro h
            have h1 := (summable_nat_add_iff (f := α) N).mpr h
            have h2 : Summable (fun n : ℕ => 1 / ((n + N : ℕ) : ℝ)) := by
              refine (h1.mul_left c⁻¹).congr (fun n => ?_)
              rw [hshift n]
              field_simp
            have h3 := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) N).mp h2
            exact Real.not_summable_one_div_natCast h3
          have hsT : Tendsto s atTop atTop := by
            rw [tendsto_atTop_atTop]
            intro b
            refine ⟨⌈(b : ℝ) + |K| * ((b : ℝ) + 1) ^ p⌉₊ + 1, fun a ha => ?_⟩
            by_contra hlt
            push Not at hlt
            have h1 := hK a
            have hsa : (s a : ℝ) ≤ b := by exact_mod_cast hlt.le
            have h2 : ((s a : ℝ) + 1) ^ p ≤ ((b : ℝ) + 1) ^ p :=
              Real.rpow_le_rpow (by positivity) (by linarith) hp0.le
            have h3 : K * ((s a : ℝ) + 1) ^ p ≤ |K| * ((b : ℝ) + 1) ^ p := by
              calc K * ((s a : ℝ) + 1) ^ p ≤ |K| * ((s a : ℝ) + 1) ^ p :=
                    mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
                _ ≤ |K| * ((b : ℝ) + 1) ^ p := mul_le_mul_of_nonneg_left h2 (abs_nonneg K)
            have h4 : ((⌈(b : ℝ) + |K| * ((b : ℝ) + 1) ^ p⌉₊ + 1 : ℕ) : ℝ) ≤ a := by exact_mod_cast ha
            have h5 := Nat.le_ceil ((b : ℝ) + |K| * ((b : ℝ) + 1) ^ p)
            push_cast at h4
            linarith
          refine ⟨hsq, hns, hsT, ?_⟩
          have hg : Tendsto (fun n => K * c * ((s n : ℝ) + 1) ^ (p - 1)) atTop (𝓝 0) := by
            have h1 : Tendsto (fun n => ((s n : ℝ) + 1)) atTop atTop :=
              tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hsT)
            have h2 := (tendsto_rpow_neg_atTop (show 0 < 1 - p by linarith)).comp h1
            rw [show p - 1 = -(1 - p) by ring]
            simpa using h2.const_mul (K * c)
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
          · exact Eventually.of_forall (fun n => Finset.sum_nonneg (fun r _ => (hα _).le))
          · filter_upwards [hsT.eventually_ge_atTop N] with n hn
            have hpos : (0:ℝ) < (s n : ℝ) + 1 := by positivity
            have hterm : ∀ r ∈ Finset.Ico (s n) n, α (r + 1) ≤ c / ((s n : ℝ) + 1) := by
              intro r hr
              simp only [Finset.mem_Ico] at hr
              rw [hN (r + 1) (by omega)]
              apply div_le_div_of_nonneg_left hc.le hpos
              push_cast
              have : (s n : ℝ) ≤ r := by exact_mod_cast hr.1
              linarith
            calc ∑ r ∈ Finset.Ico (s n) n, α (r + 1)
                ≤ ∑ r ∈ Finset.Ico (s n) n, c / ((s n : ℝ) + 1) := Finset.sum_le_sum hterm
              _ = ((n : ℝ) - s n) * (c / ((s n : ℝ) + 1)) := by
                  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (hs n)]
              _ ≤ (K * ((s n : ℝ) + 1) ^ p) * (c / ((s n : ℝ) + 1)) := by
                  apply mul_le_mul_of_nonneg_right _ (by positivity)
                  linarith [hK n]
              _ = K * c * ((s n : ℝ) + 1) ^ (p - 1) := by
                  rw [Real.rpow_sub_one hpos.ne']
                  ring
        have pB3 : ∀ (α : ℕ → ℝ) (s : ℕ → ℕ) (hα : ∀ n, 0 < α n) (hs : ∀ n, s n ≤ n)
            (hreg : LargeDelaySGD.MeanSquare.LinearRegime α s),
            Summable (fun n => α n ^ 2) ∧ ¬ Summable α ∧ Tendsto s atTop atTop ∧
            Tendsto (fun n => ∑ r ∈ Finset.Ico (s n) n, α (r + 1)) atTop (𝓝 0) := by
          clear hY hω hP hA1 hA2 hXc hXcv hXne
          intro α s hα hs hreg
          obtain ⟨⟨K, hK⟩, c, hc, N, hN⟩ := hreg
          have hK0 : 0 ≤ K := by
            have h0 := hK 0
            have : s 0 = 0 := Nat.le_zero.mp (hs 0)
            rw [this] at h0
            simpa using h0
          -- monotonicity of c/(x log x)
          have hmono : ∀ m x : ℝ, 2 ≤ m → m ≤ x → c / (x * Real.log x) ≤ c / (m * Real.log m) := by
            intro m x hm hmx
            have hlm : 0 < Real.log m := Real.log_pos (by linarith)
            apply div_le_div_of_nonneg_left hc.le (by positivity)
            exact mul_le_mul hmx (Real.log_le_log (by linarith) hmx) hlm.le (by linarith)
          have hsT : Tendsto s atTop atTop := by
            rw [tendsto_atTop_atTop]
            intro b
            refine ⟨⌈(b : ℝ) + K * ((b : ℝ) + 1)⌉₊, fun a ha => ?_⟩
            by_contra hlt
            push Not at hlt
            have h1 : ((s a : ℕ) : ℝ) < b := by exact_mod_cast hlt
            have h2 : (b : ℝ) + K * ((b : ℝ) + 1) ≤ a := (Nat.ceil_le).mp ha
            have h3 := hK a
            have h4 : K * ((s a : ℝ) + 1) ≤ K * ((b : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith only [h1]) hK0
            linarith only [h1, h2, h3, h4]
          refine ⟨?_, ?_, hsT, ?_⟩
          · -- summable α^2
            have hg : Summable (fun n : ℕ => c ^ 2 * (1 / (n : ℝ) ^ 2)) :=
              (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left _
            refine Summable.of_norm_bounded_eventually_nat hg ?_
            filter_upwards [eventually_ge_atTop (max N 3)] with n hn
            have hnN : n ≥ N := le_of_max_le_left hn
            have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
            rw [hN n hnN, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have hlog : 1 ≤ Real.log n := by
              rw [Real.le_log_iff_exp_le (by linarith)]
              have := Real.exp_one_lt_d9
              linarith only [this, hn3]
            rw [div_pow, mul_pow, mul_one_div]
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            have h1 : 1 ≤ Real.log n ^ 2 := one_le_pow₀ hlog
            have h2 : (0:ℝ) ≤ (n:ℝ) ^ 2 := by positivity
            exact le_mul_of_one_le_right h2 h1
          · -- not summable
            intro hsum
            set f : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log n) with hf
            have hfs : Summable f := by
              have : Summable (fun n => c⁻¹ * α n) := hsum.mul_left _
              refine (summable_congr_atTop ?_).mp this
              filter_upwards [eventually_ge_atTop N] with n hn
              rw [hN n hn]
              show c⁻¹ * (c / ((n : ℝ) * Real.log n)) = 1 / ((n : ℝ) * Real.log n)
              rw [mul_div_assoc', inv_mul_cancel₀ hc.ne']
            have hcond := (summable_condensed_iff_of_eventually_nonneg (f := f) ?_ ?_).mpr hfs
            · have : Summable (fun k : ℕ => (Real.log 2)⁻¹ * (1 / (k : ℝ))) := by
                refine (summable_congr ?_).mp hcond
                intro k
                simp only [hf, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
                have : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
                rcases Nat.eq_zero_or_pos k with rfl | hk
                · simp
                · have : (0:ℝ) < k := by exact_mod_cast hk
                  field_simp
              have h2 : Summable (fun k : ℕ => 1 / (k : ℝ)) := by
                have := this.mul_left (Real.log 2)
                refine (summable_congr ?_).mp this
                intro k
                have : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
                exact mul_inv_cancel_left₀ this.ne' _
              exact Real.not_summable_one_div_natCast h2
            · filter_upwards [eventually_ge_atTop 1] with n hn
              have : (1 : ℝ) ≤ n := by exact_mod_cast hn
              have := Real.log_nonneg this
              simp only [Pi.zero_apply, hf]
              positivity
            · filter_upwards [eventually_ge_atTop 2] with n hn
              have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
              have := hmono n (n + 1) h2 (by linarith)
              simp only [hf]
              push_cast
              have hl1 : 0 < Real.log n := Real.log_pos (by linarith)
              have hl2 : 0 < Real.log ((n:ℝ) + 1) := Real.log_pos (by linarith)
              rw [div_le_div_iff_of_pos_left hc (by positivity) (by positivity)] at this
              rw [div_le_div_iff_of_pos_left one_pos (by positivity) (by positivity)]
              exact this
          · -- delay sum
            have hT : Tendsto (fun n => K * c * (Real.log ((s n : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
              have h1 : Tendsto (fun n => (s n : ℝ) + 1) atTop atTop :=
                tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hsT)
              have h2 := (Real.tendsto_log_atTop.comp h1).inv_tendsto_atTop
              simpa using h2.const_mul (K * c)
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT ?_ ?_
            · exact Eventually.of_forall fun n => Finset.sum_nonneg fun r _ => (hα _).le
            · filter_upwards [hsT.eventually_ge_atTop (max N 2)] with n hn
              have hsN : s n ≥ N := le_of_max_le_left hn
              have hs2 : (2 : ℝ) ≤ s n := by exact_mod_cast le_of_max_le_right hn
              set A : ℝ := (s n : ℝ) + 1 with hA
              have hlA : 0 < Real.log A := Real.log_pos (by linarith)
              have hbound : ∀ r ∈ Finset.Ico (s n) n, α (r + 1) ≤ c / (A * Real.log A) := by
                intro r hr
                rw [Finset.mem_Ico] at hr
                rw [hN (r + 1) (by omega)]
                apply hmono A _ (by linarith)
                have : (s n : ℝ) ≤ r := by exact_mod_cast hr.1
                push_cast; linarith
              calc ∑ r ∈ Finset.Ico (s n) n, α (r + 1)
                  ≤ ∑ r ∈ Finset.Ico (s n) n, c / (A * Real.log A) := Finset.sum_le_sum hbound
                _ = ((n : ℝ) - s n) * (c / (A * Real.log A)) := by
                  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (hs n)]
                _ ≤ (K * A) * (c / (A * Real.log A)) := by
                  apply mul_le_mul_of_nonneg_right _ (by positivity)
                  have := hK n
                  rw [hA]; linarith
                _ = K * c * (Real.log ((s n : ℝ) + 1))⁻¹ := by
                  rw [← hA]
                  have hA0 : 0 < A := by linarith
                  clear_value A
                  have hAi : A * A⁻¹ = 1 := mul_inv_cancel₀ hA0.ne'
                  linear_combination (K * c * (Real.log A)⁻¹) * hAi
        have pB4 : ∀ (α : ℕ → ℝ) (s : ℕ → ℕ) (hα : ∀ n, 0 < α n) (hs : ∀ n, s n ≤ n)
            (hreg : LargeDelaySGD.MeanSquare.PolynomialRegime α s),
            Summable (fun n => α n ^ 2) ∧ ¬ Summable α ∧ Tendsto s atTop atTop ∧
            Tendsto (fun n => ∑ r ∈ Finset.Ico (s n) n, α (r + 1)) atTop (𝓝 0) := by
          clear hY hω hP hA1 hA2 hXc hXcv hXne
          intro α s hα hs hreg
          obtain ⟨q, hq1, ⟨K, hK⟩, c, hc, N, hN⟩ := hreg
          set ℓ : ℝ → ℝ := fun x => Real.log (Real.log (Real.log x)) with hℓ
          have hlo : ∀ x y : ℝ, 0 < x → x ≤ y → (y - x) / y ≤ Real.log y - Real.log x := by
            intro x y hx hxy
            have hy : 0 < y := lt_of_lt_of_le hx hxy
            have := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
            rw [Real.log_div hy.ne' hx.ne', inv_div] at this
            rw [sub_div, div_self hy.ne']; exact this
          have hhi : ∀ x y : ℝ, 0 < x → 0 < y → Real.log y - Real.log x ≤ (y - x) / x := by
            intro x y hx hy
            have := Real.log_le_sub_one_of_pos (div_pos hy hx)
            rw [Real.log_div hy.ne' hx.ne'] at this
            rw [sub_div, div_self hx.ne']; linarith only [this]
          have hpos : ∀ x : ℝ, 3 ≤ x → 1 < Real.log x ∧ 0 < Real.log (Real.log x) := by
            intro x hx
            have h1 : 1 < Real.log x := by
              rw [Real.lt_log_iff_exp_lt (by linarith only [hx])]
              have := Real.exp_one_lt_d9
              linarith only [this, hx]
            exact ⟨h1, Real.log_pos h1⟩
          -- lower bound for an increment of ℓ
          have stepL : ∀ x : ℝ, 3 ≤ x →
              1 / ((x + 1) * Real.log (x + 1) * Real.log (Real.log (x + 1))) ≤ ℓ (x + 1) - ℓ x := by
            intro x hx
            obtain ⟨ha1, hA⟩ := hpos x hx
            obtain ⟨hb1, hB⟩ := hpos (x + 1) (by linarith only [hx])
            have hx0 : (0:ℝ) < x := by linarith only [hx]
            have hab : Real.log x ≤ Real.log (x + 1) :=
              Real.log_le_log hx0 (by linarith only [hx])
            have hAB : Real.log (Real.log x) ≤ Real.log (Real.log (x + 1)) :=
              Real.log_le_log (by linarith only [ha1]) hab
            have h1 := hlo x (x + 1) hx0 (by linarith only [hx])
            have h2 := hlo (Real.log x) (Real.log (x + 1)) (by linarith only [ha1]) hab
            have h3 := hlo (Real.log (Real.log x)) (Real.log (Real.log (x + 1))) hA hAB
            calc 1 / ((x + 1) * Real.log (x + 1) * Real.log (Real.log (x + 1)))
                = ((x + 1 - x) / (x + 1)) / Real.log (x + 1) / Real.log (Real.log (x + 1)) := by
                  rw [add_sub_cancel_left, div_div, div_div, mul_assoc]
              _ ≤ (Real.log (x + 1) - Real.log x) / Real.log (x + 1) / Real.log (Real.log (x + 1)) :=
                  div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1
                    (by linarith only [hb1])) hB.le
              _ ≤ (Real.log (Real.log (x + 1)) - Real.log (Real.log x)) / Real.log (Real.log (x + 1)) :=
                  div_le_div_of_nonneg_right h2 hB.le
              _ ≤ ℓ (x + 1) - ℓ x := h3
          have stepU : ∀ x : ℝ, 3 ≤ x →
              ℓ (x + 1) - ℓ x ≤ 1 / (x * Real.log x * Real.log (Real.log x)) := by
            intro x hx
            obtain ⟨ha1, hA⟩ := hpos x hx
            obtain ⟨hb1, hB⟩ := hpos (x + 1) (by linarith only [hx])
            have hx0 : (0:ℝ) < x := by linarith only [hx]
            have h1 := hhi x (x + 1) hx0 (by linarith only [hx])
            have h2 := hhi (Real.log x) (Real.log (x + 1)) (by linarith only [ha1])
              (by linarith only [hb1])
            have h3 := hhi (Real.log (Real.log x)) (Real.log (Real.log (x + 1))) hA hB
            calc ℓ (x + 1) - ℓ x
                ≤ (Real.log (Real.log (x + 1)) - Real.log (Real.log x)) / Real.log (Real.log x) := h3
              _ ≤ (Real.log (x + 1) - Real.log x) / Real.log x / Real.log (Real.log x) :=
                  div_le_div_of_nonneg_right h2 hA.le
              _ ≤ ((x + 1 - x) / x) / Real.log x / Real.log (Real.log x) :=
                  div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1
                    (by linarith only [ha1])) hA.le
              _ = 1 / (x * Real.log x * Real.log (Real.log x)) := by
                  rw [add_sub_cancel_left, div_div, div_div, mul_assoc]
          set M : ℕ := max N 3 with hM
          have hup : ∀ r : ℕ, M ≤ r → α (r + 1) ≤ c * (ℓ ((r:ℝ) + 1) - ℓ r) := by
            intro r hr
            rw [hN (r + 1) (by omega)]
            push_cast
            have h3 : (3:ℝ) ≤ r := by exact_mod_cast (le_trans (le_max_right _ _) hr)
            have := stepL r h3
            calc c / (((r:ℝ) + 1) * Real.log ((r:ℝ) + 1) * Real.log (Real.log ((r:ℝ) + 1)))
                = c * (1 / (((r:ℝ) + 1) * Real.log ((r:ℝ) + 1) * Real.log (Real.log ((r:ℝ) + 1)))) := by
                  ring
              _ ≤ _ := mul_le_mul_of_nonneg_left this hc.le
          have hlow : ∀ r : ℕ, M ≤ r → c * (ℓ ((r:ℝ) + 1) - ℓ r) ≤ α r := by
            intro r hr
            rw [hN r (by omega)]
            have h3 : (3:ℝ) ≤ r := by exact_mod_cast (le_trans (le_max_right _ _) hr)
            have := stepU r h3
            calc c * (ℓ ((r:ℝ) + 1) - ℓ r)
                ≤ c * (1 / ((r:ℝ) * Real.log r * Real.log (Real.log r))) :=
                  mul_le_mul_of_nonneg_left this hc.le
              _ = _ := by ring
          have htel : ∀ a b : ℕ, a ≤ b →
              ∑ r ∈ Finset.Ico a b, (ℓ ((r:ℝ) + 1) - ℓ r) = ℓ b - ℓ a := by
            intro a b hab
            induction b, hab using Nat.le_induction with
            | base => simp
            | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; push_cast; ring
          have hsumU : ∀ a b : ℕ, M ≤ a → a ≤ b →
              ∑ r ∈ Finset.Ico a b, α (r + 1) ≤ c * (ℓ b - ℓ a) := by
            intro a b ha hab
            rw [← htel a b hab, Finset.mul_sum]
            apply Finset.sum_le_sum
            intro r hr
            rw [Finset.mem_Ico] at hr
            exact hup r (by omega)
          have hsumL : ∀ a b : ℕ, M ≤ a → a ≤ b →
              c * (ℓ b - ℓ a) ≤ ∑ r ∈ Finset.Ico a b, α r := by
            intro a b ha hab
            rw [← htel a b hab, Finset.mul_sum]
            apply Finset.sum_le_sum
            intro r hr
            rw [Finset.mem_Ico] at hr
            exact hlow r (by omega)
          have hlogt : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
            Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
          have hL2t : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
            Real.tendsto_log_atTop.comp hlogt
          have hℓt : Tendsto (fun n : ℕ => ℓ n) atTop atTop := Real.tendsto_log_atTop.comp hL2t
          -- Part 1
          have part1 : Summable (fun n => α n ^ 2) := by
            have hg : Summable (fun n : ℕ => c ^ 2 * (1 / (n:ℝ) ^ 2)) :=
              (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _
            apply Summable.of_norm_bounded_eventually_nat hg
            filter_upwards [eventually_ge_atTop M, hL2t.eventually_ge_atTop 1] with n hn hL
            have h3 : (3:ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right _ _) hn)
            obtain ⟨h1, _⟩ := hpos n h3
            have hn0 : (0:ℝ) < n := by linarith only [h3]
            have hαn : α n ≤ c / n := by
              rw [hN n (by omega)]
              apply div_le_div_of_nonneg_left hc.le hn0
              have : (1:ℝ) ≤ Real.log n * Real.log (Real.log n) :=
                one_le_mul_of_one_le_of_one_le h1.le hL
              rw [mul_assoc]; exact le_mul_of_one_le_right hn0.le this
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            calc α n ^ 2 ≤ (c / n) ^ 2 := pow_le_pow_left₀ (hα n).le hαn 2
              _ = c ^ 2 * (1 / (n:ℝ) ^ 2) := by ring
          -- Part 2
          have part2 : ¬ Summable α := by
            intro hsum
            set T := ∑' n, α n
            obtain ⟨n, hn1, hn2⟩ :=
              ((hℓt.eventually_gt_atTop (T / c + ℓ M)).and (eventually_ge_atTop M)).exists
            have h1 := hsumL M n le_rfl hn2
            have h2 : ∑ r ∈ Finset.Ico M n, α r ≤ T :=
              hsum.sum_le_tsum _ (fun i _ => (hα i).le)
            have h3 : c * (ℓ n - ℓ M) ≤ T := h1.trans h2
            have h4 : T / c * c = T := div_mul_cancel₀ T hc.ne'
            have h5 : T / c * c < (ℓ n - ℓ M) * c :=
              mul_lt_mul_of_pos_right (by linarith only [hn1]) hc
            linarith only [h3, h4, h5]
          -- Part 3
          have hsb : ∀ n : ℕ, (n:ℝ) ≤ s n + |K| * ((s n : ℝ) + 1) ^ q := by
            intro n
            refine (hK n).trans ?_
            have : (0:ℝ) ≤ ((s n : ℝ) + 1) ^ q := Real.rpow_nonneg (by positivity) q
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_abs_self K) this)
          have part3 : Tendsto s atTop atTop := by
            rw [tendsto_atTop]
            intro b
            obtain ⟨n0, hn0⟩ := exists_nat_gt ((b:ℝ) + |K| * ((b:ℝ) + 1) ^ q)
            filter_upwards [eventually_ge_atTop n0] with n hn
            by_contra h
            push Not at h
            have hsr : (s n : ℝ) ≤ b := by exact_mod_cast h.le
            have hpw : ((s n : ℝ) + 1) ^ q ≤ ((b:ℝ) + 1) ^ q :=
              Real.rpow_le_rpow (by positivity) (by linarith only [hsr]) (by linarith only [hq1])
            have h1 := hsb n
            have hnr : (n0 : ℝ) ≤ n := by exact_mod_cast hn
            have h2 := mul_le_mul_of_nonneg_left hpw (abs_nonneg K)
            linarith only [h1, hnr, h2, hn0, hsr]
          -- Part 4
          set Q : ℝ := q + 1 with hQ
          have hD : Tendsto (fun y => Real.log (Real.log Q + y) - Real.log y) atTop (𝓝 0) := by
            have hlQ : 0 ≤ Real.log Q := Real.log_nonneg (by linarith only [hq1, hQ])
            have h1 : Tendsto (fun y : ℝ => Real.log Q / y + 1) atTop (𝓝 (0 + 1)) :=
              (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
            have h2 := h1.log (by norm_num)
            rw [zero_add, Real.log_one] at h2
            apply h2.congr'
            filter_upwards [eventually_gt_atTop 0] with y hy
            rw [← Real.log_div (add_pos_of_nonneg_of_pos hlQ hy).ne' hy.ne', div_add_one hy.ne']
          obtain ⟨M2, hM2⟩ := exists_nat_ge (1 + |K| * 2 ^ q)
          have hpoly : ∀ m : ℕ, max M2 1 ≤ m → (m:ℝ) + |K| * ((m:ℝ) + 1) ^ q ≤ (m:ℝ) ^ Q := by
            intro m hm
            have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (le_trans (le_max_right _ _) hm)
            have hmM : (M2:ℝ) ≤ m := by exact_mod_cast (le_trans (le_max_left _ _) hm)
            have hm0 : (0:ℝ) < m := by linarith only [hm1]
            have e1 : ((m:ℝ) + 1) ^ q ≤ 2 ^ q * (m:ℝ) ^ q := by
              rw [← Real.mul_rpow (by norm_num) hm0.le]
              exact Real.rpow_le_rpow (by linarith only [hm1]) (by linarith only [hm1])
                (by linarith only [hq1])
            have e2 : (m:ℝ) ≤ (m:ℝ) ^ q := by
              calc (m:ℝ) = (m:ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
                _ ≤ (m:ℝ) ^ q := Real.rpow_le_rpow_of_exponent_le hm1 hq1
            have e3 : (m:ℝ) ^ Q = (m:ℝ) ^ q * m := Real.rpow_add_one hm0.ne' q
            have hpq : (0:ℝ) ≤ (m:ℝ) ^ q := Real.rpow_nonneg hm0.le q
            have e4 := mul_le_mul_of_nonneg_left e1 (abs_nonneg K)
            have e5 : (1 + |K| * 2 ^ q) * (m:ℝ) ^ q ≤ (m:ℝ) * (m:ℝ) ^ q :=
              mul_le_mul_of_nonneg_right (by linarith only [hM2, hmM]) hpq
            rw [e3]; linarith only [e2, e4, e5]
          have hℓmono : ∀ x y : ℝ, 3 ≤ x → x ≤ y → ℓ x ≤ ℓ y := by
            intro x y hx hxy
            obtain ⟨h1, h2⟩ := hpos x hx
            exact Real.log_le_log h2 (Real.log_le_log (by linarith only [h1])
              (Real.log_le_log (by linarith only [hx]) hxy))
          have hℓQ : ∀ m : ℕ, 3 ≤ m →
              ℓ ((m:ℝ) ^ Q) = Real.log (Real.log Q + Real.log (Real.log m)) := by
            intro m hm
            have h3 : (3:ℝ) ≤ m := by exact_mod_cast hm
            obtain ⟨h1, _⟩ := hpos m h3
            simp only [hℓ]
            rw [Real.log_rpow (by linarith only [h3]), Real.log_mul (by linarith only [hq1, hQ])
              (by linarith only [h1])]
          have part4 : Tendsto (fun n => ∑ r ∈ Finset.Ico (s n) n, α (r + 1)) atTop (𝓝 0) := by
            have hT : Tendsto (fun n => c * (Real.log (Real.log Q + Real.log (Real.log (s n : ℝ)))
                - Real.log (Real.log (Real.log (s n : ℝ))))) atTop (𝓝 0) := by
              have := (hD.comp (hL2t.comp part3)).const_mul c
              rw [mul_zero] at this
              exact this
            apply squeeze_zero' _ _ hT
            · exact Eventually.of_forall fun n =>
                Finset.sum_nonneg fun r _ => (hα (r + 1)).le
            · filter_upwards [part3.eventually (eventually_ge_atTop (max M (max M2 1)))] with n hn
              have hnM : M ≤ s n := le_trans (le_max_left _ _) hn
              have hn2 : max M2 1 ≤ s n := le_trans (le_max_right _ _) hn
              have h3 : 3 ≤ s n := le_trans (le_max_right _ _) hnM
              have hb := hsumU (s n) n hnM (hs n)
              have hnr : (n:ℝ) ≤ (s n : ℝ) ^ Q := (hsb n).trans (hpoly (s n) hn2)
              have h3r : (3:ℝ) ≤ n := by exact_mod_cast (le_trans h3 (hs n))
              have hmono := hℓmono n _ h3r hnr
              rw [hℓQ (s n) h3] at hmono
              calc ∑ r ∈ Finset.Ico (s n) n, α (r + 1) ≤ c * (ℓ n - ℓ (s n)) := hb
                _ ≤ _ := by
                  apply mul_le_mul_of_nonneg_left _ hc.le
                  simp only [hℓ] at hmono ⊢
                  linarith only [hmono]
          exact ⟨part1, part2, part3, part4⟩
        have hstep : Summable (fun n => α n ^ 2) ∧ ¬ Summable α ∧ Tendsto s atTop atTop ∧
            Tendsto (fun n => ∑ r ∈ Finset.Ico (s n) n, α (r + 1)) atTop (𝓝 0) := by
          obtain ⟨hα, hs, hreg⟩ := hA2
          rcases hreg with h | h | h | h
          · exact pB1 α s hα hs h
          · exact pB2 α s hα hs h
          · exact pB3 α s hα hs h
          · exact pB4 α s hα hs h
        have hsq := hstep.1
        have hmart : ∀ᵐ a ∂P, ∃ M : EuclideanSpace ℝ (Fin d), Tendsto (fun n => ∑ k ∈ Finset.range n,
            α (k + 1) • (stochGrad F (proj X (Y (s k) a)) (ω (k + 1) a) -
              meanGrad F μ (proj X (Y (s k) a)))) atTop (𝓝 M) := by
          classical
          -- per-coordinate real martingale convergence
          have hcoord : ∀ i : Fin d, ∀ᵐ a ∂P, ∃ c : ℝ, Tendsto (fun n => (∑ k ∈ Finset.range n,
              α (k + 1) • (stochGrad F (proj X (Y (s k) a)) (ω (k + 1) a) -
                meanGrad F μ (proj X (Y (s k) a)))) i) atTop (𝓝 c) := by
            intro i
            obtain ⟨hαpos, hsle, -⟩ := hA2
            obtain ⟨B, hB⟩ := hA1.second_moment
            set Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k a => proj X (Y (s k) a) with hZdef
            set D : ℕ → Ω → ℝ := fun k a => α (k + 1) * ((stochGrad F (Z k a) (ω (k + 1) a)) i -
              (meanGrad F μ (Z k a)) i) with hDdef
            set Mi : ℕ → Ω → ℝ := fun n a => ∑ k ∈ Finset.range n, D k a with hMidef
            have hMi : ∀ n a, (∑ k ∈ Finset.range n, α (k + 1) • (stochGrad F (proj X (Y (s k) a))
                (ω (k + 1) a) - meanGrad F μ (proj X (Y (s k) a)))) i = Mi n a := by
              intro n a
              simp [Mi, D, Z, WithLp.ofLp_sum]
            let ℱ : Filtration ℕ (‹MeasurableSpace Ω›) :=
              { seq := fun n => ⨆ j ∈ Set.Iic n, MeasurableSpace.comap (ω j) inferInstance
                mono' := by
                  intro m n hmn
                  exact biSup_mono (fun j hj => le_trans (Set.mem_Iic.1 hj) hmn)
                le' := by
                  intro n
                  exact iSup₂_le (fun j _ => (hω.measurable j).comap_le) }
            have hℱ : ∀ n, ℱ n = ⨆ j ∈ Set.Iic n, MeasurableSpace.comap (ω j) inferInstance :=
              fun n => rfl
            have hωm : ∀ n, Measurable[ℱ n] (ω n) := by
              intro n
              rw [hℱ]
              exact (comap_measurable (ω n)).mono (le_iSup₂ (f := fun j (_ : j ∈ Set.Iic n) =>
                MeasurableSpace.comap (ω j) inferInstance) n (Set.mem_Iic.2 le_rfl)) le_rfl
            have hprojc : Continuous (proj X) := by
              refine LipschitzWith.continuous (K := 1) ?_
              refine LipschitzWith.of_dist_le_mul fun y z => ?_
              simpa [dist_eq_norm] using hprojL y z
            have hYm : ∀ n, Measurable[ℱ n] (Y n) := by
              intro n
              induction n using Nat.strong_induction_on with
              | _ n ih =>
                cases n with
                | zero =>
                  have : Y 0 = fun _ => Y₀ := funext hY.1
                  rw [this]; exact measurable_const
                | succ n =>
                  have hsn := hsle n
                  have hYn := (ih n (by omega)).mono (ℱ.mono (Nat.le_succ n)) le_rfl
                  have hYs := (ih (s n) (by omega)).mono (ℱ.mono (by omega : s n ≤ n + 1)) le_rfl
                  have hZ := hprojc.measurable.comp hYs
                  have h1 : Measurable[ℱ (n + 1)]
                      (fun a => ((⟨proj X (Y (s n) a), hproj _⟩ : X), ω (n + 1) a)) :=
                    hZ.subtype_mk.prodMk (hωm (n + 1))
                  have hg := hA1.measurable_grad.comp h1
                  have : Y (n + 1) = fun a => Y n a - α (n + 1) •
                      stochGrad F (proj X (Y (s n) a)) (ω (n + 1) a) := funext (hY.2 n)
                  rw [this]; exact hYn.sub (hg.const_smul (α (n + 1)))
            have hZm : ∀ k, Measurable[ℱ k] (Z k) := by
              intro k
              exact hprojc.measurable.comp ((hYm (s k)).mono (ℱ.mono (hsle k)) le_rfl)
            have hgm : ∀ k, Measurable[ℱ (k + 1)] (fun a => stochGrad F (Z k a) (ω (k + 1) a)) := by
              intro k
              have h1 : Measurable[ℱ (k + 1)] (fun a => ((⟨Z k a, hproj _⟩ : X), ω (k + 1) a)) :=
                (((hZm k).mono (ℱ.mono (Nat.le_succ k)) le_rfl).subtype_mk).prodMk (hωm (k + 1))
              exact hA1.measurable_grad.comp h1
            have hmeanc : Continuous (fun x : X => meanGrad F μ (x : EuclideanSpace ℝ (Fin d))) := by
              obtain ⟨L, hL⟩ := hA1.lipschitz
              exact continuousOn_iff_continuous_domRestrict.1 hL.continuousOn
            have hmm : ∀ k, Measurable[ℱ k] (fun a => meanGrad F μ (Z k a)) := by
              intro k
              exact hmeanc.measurable.comp (Measurable.subtype_mk (h := fun a => hproj (Y (s k) a)) (hZm k))
            have hDm : ∀ k, Measurable[ℱ (k + 1)] (D k) := by
              intro k
              have h1 := ((measurable_pi_apply i).comp (PiLp.continuous_ofLp 2 _).measurable).comp (hgm k)
              have h2 := ((measurable_pi_apply i).comp (PiLp.continuous_ofLp 2 _).measurable).comp
                ((hmm k).mono (ℱ.mono (Nat.le_succ k)) le_rfl)
              exact (h1.sub h2).const_mul _
            have hindep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (ω (k + 1)) inferInstance) P := by
              intro k
              have := indep_iSup_of_disjoint (fun j => (hω.measurable j).comap_le)
                ((iIndepFun_iff_iIndep _ _ _).1 hω.indep) (S := Set.Iic k) (T := {k + 1})
                (by simp [Set.disjoint_singleton_right])
              simpa only [Set.mem_singleton_iff, iSup_iSup_eq_left] using this
            have hgint : ∀ z : X, Integrable (fun ξ => stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ) μ :=
              fun z => (hA1.memLp z z.2).integrable one_le_two
            have hgnorm : ∀ z : X, ∫ ξ, ‖stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ‖ ∂μ ≤ 1 + B := by
              intro z
              have h2 : Integrable (fun ξ => ‖stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ‖ ^ 2) μ := by
                simpa using (hA1.memLp z z.2).integrable_norm_rpow'

              calc ∫ ξ, ‖stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ‖ ∂μ
                  ≤ ∫ ξ, (1 + ‖stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ‖ ^ 2) ∂μ := by
                    refine integral_mono (hgint z).norm ((integrable_const _).add h2) fun ξ => ?_
                    have h3 := two_mul_le_add_sq ‖stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ‖ 1
                    have h4 := norm_nonneg (stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ)
                    rw [one_pow, mul_one] at h3
                    linarith only [h3, h4]
                _ = 1 + ∫ ξ, ‖stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ‖ ^ 2 ∂μ := by
                    rw [integral_add (integrable_const _) h2]; simp
                _ ≤ 1 + B := by linarith [hB z z.2]
            have hmnorm : ∀ z : X, ‖meanGrad F μ (z : EuclideanSpace ℝ (Fin d))‖ ≤ 1 + B :=
              fun z => (norm_integral_le_integral_norm _).trans (hgnorm z)
            let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
            have hL : ∀ x, L x = x i := fun x => rfl
            have hgi : ∀ z : X, Integrable (fun ξ => (stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ) i -
                (meanGrad F μ (z : EuclideanSpace ℝ (Fin d))) i) μ :=
              fun z => by
                have h := (L.integrable_comp (hgint z)).sub
                  (integrable_const ((meanGrad F μ (z : EuclideanSpace ℝ (Fin d))) i))
                exact h
            have hgi0 : ∀ z : X, ∫ ξ, ((stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ) i -
                (meanGrad F μ (z : EuclideanSpace ℝ (Fin d))) i) ∂μ = 0 := by
              intro z
              rw [integral_sub (f := fun ξ => (stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ) i)
                (by exact L.integrable_comp (hgint z)) (integrable_const _)]
              have := L.integral_comp_comm (hgint z)
              simp only [hL] at this
              rw [this]; simp [meanGrad]
            have hgib : ∀ z : X, ∫ ξ, |(stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ) i -
                (meanGrad F μ (z : EuclideanSpace ℝ (Fin d))) i| ∂μ ≤ 2 * (1 + B) := by
              intro z
              calc _ ≤ ∫ ξ, (‖stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ‖ + (1 + B)) ∂μ := by
                    refine integral_mono (hgi z).abs ((hgint z).norm.add (integrable_const _)) fun ξ => ?_
                    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
                    · exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le _ _)
                    · exact ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le _ _)).trans (hmnorm z)
                _ ≤ 2 * (1 + B) := by
                    rw [integral_add (hgint z).norm (integrable_const _)]; simp; linarith [hgnorm z]
            have hcore : ∀ k (T : Ω → ℝ), Measurable[ℱ k] T → Integrable T P →
                Integrable (fun a => T a * D k a) P ∧ ∫ a, T a * D k a ∂P = 0 := by
              intro k T hT hTi
              let V : Ω → X × ℝ := fun a => (⟨Z k a, hproj _⟩, T a)
              have hVm : Measurable[ℱ k] V :=
                (Measurable.subtype_mk (h := fun a => hproj (Y (s k) a)) (hZm k)).prodMk hT
              have hVm' : Measurable V := hVm.mono (ℱ.le k) le_rfl
              have hVind : IndepFun V (ω (k + 1)) P := by
                rw [IndepFun_iff_Indep]
                exact indep_of_indep_of_le_left (hindep k) hVm.comap_le
              have hlaw : P.map (fun a => (V a, ω (k + 1) a)) = (P.map V).prod μ := by
                rw [(indepFun_iff_map_prod_eq_prod_map_map hVm'.aemeasurable
                  (hω.measurable _).aemeasurable).1 hVind, hω.law]
              let φ : (X × ℝ) × Ξ → ℝ := fun p => p.1.2 * (α (k + 1) *
                ((stochGrad F p.1.1 p.2) i - (meanGrad F μ p.1.1) i))
              have hφm : Measurable φ := by
                have h1 : Measurable (fun p : (X × ℝ) × Ξ => stochGrad F p.1.1 p.2) :=
                  hA1.measurable_grad.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
                have h2 : Measurable (fun p : (X × ℝ) × Ξ => meanGrad F μ p.1.1) :=
                  hmeanc.measurable.comp (measurable_fst.comp measurable_fst)
                have h1' := ((measurable_pi_apply i).comp (PiLp.continuous_ofLp 2 _).measurable).comp h1
                have h2' := ((measurable_pi_apply i).comp (PiLp.continuous_ofLp 2 _).measurable).comp h2
                exact (measurable_snd.comp measurable_fst).mul ((h1'.sub h2').const_mul _)
              have hφint : Integrable φ ((P.map V).prod μ) := by
                rw [integrable_prod_iff hφm.aestronglyMeasurable]
                constructor
                · exact Eventually.of_forall fun v => ((hgi v.1).const_mul (α (k + 1))).const_mul v.2
                · have hTV : Integrable (fun v : X × ℝ => |v.2| * (|α (k + 1)| * (2 * (1 + B))))
                      (P.map V) :=
                    ((integrable_map_measure (measurable_snd.norm).aestronglyMeasurable
                      hVm'.aemeasurable).2 hTi.norm).mul_const _
                  refine Integrable.mono' hTV
                    (hφm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
                    (Eventually.of_forall fun v => ?_)
                  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
                  simp only [φ, norm_mul, Real.norm_eq_abs]
                  rw [integral_const_mul, integral_const_mul]
                  gcongr
                  exact hgib v.1
              have hφ0 : ∀ v, ∫ ξ, φ (v, ξ) ∂μ = 0 := by
                intro v
                simp only [φ]
                rw [integral_const_mul, integral_const_mul, hgi0 v.1]; simp
              have hpm : Measurable (fun a => (V a, ω (k + 1) a)) := hVm'.prodMk (hω.measurable _)
              have heq : (fun a => T a * D k a) = φ ∘ (fun a => (V a, ω (k + 1) a)) := rfl
              rw [heq]
              constructor
              · rw [← hlaw] at hφint
                exact hφint.comp_measurable hpm
              · show ∫ a, φ (V a, ω (k + 1) a) ∂P = 0
                rw [← integral_map hpm.aemeasurable hφm.aestronglyMeasurable, hlaw,
                  integral_prod _ hφint]
                simp [hφ0]
            have hDint : ∀ k, Integrable (D k) P := by
              intro k
              simpa using (hcore k (fun _ => 1) measurable_const (integrable_const _)).1
            have hDmart : ∀ k A, MeasurableSet[ℱ k] A → ∫ a in A, D k a ∂P = 0 := by
              intro k A hA
              have hTm : Measurable[ℱ k] (A.indicator (fun _ : Ω => (1 : ℝ))) :=
                Measurable.indicator measurable_const hA
              have h := (hcore k (A.indicator (fun _ => (1 : ℝ))) hTm
                ((integrable_const (1 : ℝ)).indicator (ℱ.le k _ hA))).2
              rw [← h, ← integral_indicator (ℱ.le k _ hA)]
              congr 1; ext a
              by_cases ha : a ∈ A <;> simp [ha]
            have hmart : Martingale Mi ℱ P := by
              refine martingale_of_setIntegral_eq_succ ?_ ?_ ?_
              · intro n
                refine Measurable.stronglyMeasurable ?_
                refine Finset.measurable_sum _ fun k hk => ?_
                exact (hDm k).mono (ℱ.mono (Finset.mem_range.1 hk)) le_rfl
              · intro n
                exact integrable_finsetSum _ fun k _ => hDint k
              · intro n A hA
                simp only [Mi, Finset.sum_range_succ]
                rw [integral_add (integrable_finsetSum _ fun k _ => (hDint k).integrableOn)
                  (hDint n).integrableOn, hDmart n A hA, add_zero]
            have hbdd : ∃ R : ℝ≥0, ∀ n, eLpNorm (Mi n) 1 P ≤ R := by
              set C : ℝ := 2 * (B + (1 + B) ^ 2) with hC
              have hsqk : ∀ k, Integrable (fun a => D k a ^ 2) P ∧
                  ∫ a, D k a ^ 2 ∂P ≤ α (k + 1) ^ 2 * C := by
                intro k
                let V : Ω → X := fun a => ⟨Z k a, hproj _⟩
                have hVm : Measurable[ℱ k] V :=
                  Measurable.subtype_mk (h := fun a => hproj (Y (s k) a)) (hZm k)
                have hVm' : Measurable V := hVm.mono (ℱ.le k) le_rfl
                have hVind : IndepFun V (ω (k + 1)) P := by
                  rw [IndepFun_iff_Indep]
                  exact indep_of_indep_of_le_left (hindep k) hVm.comap_le
                have hlaw : P.map (fun a => (V a, ω (k + 1) a)) = (P.map V).prod μ := by
                  rw [(indepFun_iff_map_prod_eq_prod_map_map hVm'.aemeasurable
                    (hω.measurable _).aemeasurable).1 hVind, hω.law]
                let ψ : X × Ξ → ℝ := fun p => (α (k + 1) *
                  ((stochGrad F p.1 p.2) i - (meanGrad F μ p.1) i)) ^ 2
                have hψm : Measurable ψ := by
                  have h1' := ((measurable_pi_apply i).comp (PiLp.continuous_ofLp 2 _).measurable).comp
                    hA1.measurable_grad
                  have h2' := ((measurable_pi_apply i).comp (PiLp.continuous_ofLp 2 _).measurable).comp
                    (hmeanc.measurable.comp (measurable_fst : Measurable (Prod.fst : X × Ξ → X)))
                  exact ((h1'.sub h2').const_mul _).pow_const 2
                have hbd : ∀ z : X, ∀ ξ, ψ (z, ξ) ≤ α (k + 1) ^ 2 *
                    (2 * ‖stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ‖ ^ 2 + 2 * (1 + B) ^ 2) := by
                  intro z ξ
                  have ha : |(stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ) i| ≤
                      ‖stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ‖ :=
                    (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le _ _)
                  have hb : |(meanGrad F μ (z : EuclideanSpace ℝ (Fin d))) i| ≤ 1 + B :=
                    ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le _ _)).trans (hmnorm z)
                  have ha2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
                  have hb2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
                  rw [sq_abs] at ha2 hb2
                  simp only [ψ, mul_pow]
                  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                  have := sq_nonneg ((stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ) i +
                    (meanGrad F μ (z : EuclideanSpace ℝ (Fin d))) i)
                  nlinarith [this, ha2, hb2]
                have hg2 : ∀ z : X, Integrable
                    (fun ξ => ‖stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ‖ ^ 2) μ := fun z => by
                  simpa using (hA1.memLp z z.2).integrable_norm_rpow'
                have hbi : ∀ z : X, Integrable (fun ξ => α (k + 1) ^ 2 *
                    (2 * ‖stochGrad F (z : EuclideanSpace ℝ (Fin d)) ξ‖ ^ 2 + 2 * (1 + B) ^ 2)) μ :=
                  fun z => (((hg2 z).const_mul 2).add (integrable_const _)).const_mul _
                have hψi : ∀ z : X, Integrable (fun ξ => ψ (z, ξ)) μ := fun z =>
                  (hbi z).mono' (hψm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
                    (Eventually.of_forall fun ξ => by
                      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd z ξ)
                have hψI : ∀ z : X, ∫ ξ, ψ (z, ξ) ∂μ ≤ α (k + 1) ^ 2 * C := by
                  intro z
                  refine (integral_mono (hψi z) (hbi z) (hbd z)).trans ?_
                  rw [integral_const_mul, integral_add ((hg2 z).const_mul 2) (integrable_const _),
                    integral_const_mul]
                  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
                  rw [hC]
                  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                  linarith only [hB z z.2]
                have hψint : Integrable ψ ((P.map V).prod μ) := by
                  rw [integrable_prod_iff hψm.aestronglyMeasurable]
                  refine ⟨Eventually.of_forall fun z => hψi z, ?_⟩
                  refine Integrable.mono' (integrable_const (α (k + 1) ^ 2 * C))
                    (hψm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
                    (Eventually.of_forall fun z => ?_)
                  have : ∫ ξ, ‖ψ (z, ξ)‖ ∂μ = ∫ ξ, ψ (z, ξ) ∂μ :=
                    integral_congr_ae (Eventually.of_forall fun ξ => Real.norm_of_nonneg (sq_nonneg _))
                  rw [this, Real.norm_of_nonneg (integral_nonneg fun ξ => sq_nonneg _)]
                  exact hψI z
                have hpm : Measurable (fun a => (V a, ω (k + 1) a)) := hVm'.prodMk (hω.measurable _)
                have heq : (fun a => D k a ^ 2) = ψ ∘ (fun a => (V a, ω (k + 1) a)) := rfl
                rw [heq]
                constructor
                · rw [← hlaw] at hψint
                  exact hψint.comp_measurable hpm
                · show ∫ a, ψ (V a, ω (k + 1) a) ∂P ≤ _
                  rw [← integral_map hpm.aemeasurable hψm.aestronglyMeasurable, hlaw,
                    integral_prod _ hψint]
                  have : IsProbabilityMeasure (P.map V) := Measure.isProbabilityMeasure_map hVm'.aemeasurable
                  refine (integral_mono hψint.integral_prod_left (integrable_const _) hψI).trans ?_
                  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul, le_refl]
              have hMint : ∀ n, Integrable (Mi n) P := fun n => integrable_finsetSum _ fun k _ => hDint k
              have hMm : ∀ n, Measurable[ℱ n] (Mi n) := fun n => Finset.measurable_sum _ fun k hk =>
                (hDm k).mono (ℱ.mono (Finset.mem_range.1 hk)) le_rfl
              have hM2 : ∀ n, Integrable (fun a => Mi n a ^ 2) P ∧
                  ∫ a, Mi n a ^ 2 ∂P ≤ C * ∑ k ∈ Finset.range n, α (k + 1) ^ 2 := by
                intro n
                induction n with
                | zero => simp [Mi]
                | succ n ih =>
                  have hc := hcore n (Mi n) (hMm n) (hMint n)
                  have hexp : (fun a => Mi (n + 1) a ^ 2) =
                      fun a => Mi n a ^ 2 + 2 * (Mi n a * D n a) + D n a ^ 2 := by
                    ext a; simp only [Mi, Finset.sum_range_succ]; ring
                  have hi1 := ih.1.add (hc.1.const_mul 2)
                  rw [hexp]
                  refine ⟨hi1.add (hsqk n).1, ?_⟩
                  rw [integral_add (f := fun a => Mi n a ^ 2 + 2 * (Mi n a * D n a)) hi1 (hsqk n).1,
                    integral_add (f := fun a => Mi n a ^ 2) ih.1 (hc.1.const_mul 2), integral_const_mul,
                    hc.2, Finset.sum_range_succ]
                  rw [mul_add]
                  linarith [ih.2, (hsqk n).2]
              have hS : ∀ n, ∑ k ∈ Finset.range n, α (k + 1) ^ 2 ≤ ∑' k, α k ^ 2 := by
                intro n
                have hs1 : Summable (fun k => α (k + 1) ^ 2) := (summable_nat_add_iff (f := fun k => α k ^ 2) 1).2 hsq
                exact (hs1.sum_le_tsum (Finset.range n) (fun k _ => sq_nonneg _)).trans
                  (hs1.tsum_le_tsum_of_inj (fun k => k + 1) (add_left_injective 1)
                    (fun _ _ => sq_nonneg _) (fun _ => le_rfl) hsq)
              have hC0 : 0 ≤ C := by
                obtain ⟨x0, hx0⟩ := hXne
                have h1 := hB x0 hx0
                have h2 : 0 ≤ ∫ ξ, ‖stochGrad F x0 ξ‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
                have hB0 : 0 ≤ B := le_trans h2 h1
                rw [hC]; positivity
              have hpos : 0 ≤ 1 + C * ∑' k, α k ^ 2 := by
                have : 0 ≤ ∑' k, α k ^ 2 := tsum_nonneg (fun k => sq_nonneg (α k))
                have := mul_nonneg hC0 this
                linarith only [this]
              refine ⟨⟨1 + C * ∑' k, α k ^ 2, hpos⟩, fun n => ?_⟩
              rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hMint n)]
              have h1 : ∫ a, ‖Mi n a‖ ∂P ≤ ∫ a, (1 + Mi n a ^ 2) ∂P := by
                refine integral_mono (hMint n).norm ((integrable_const _).add (hM2 n).1) fun a => ?_
                rw [Real.norm_eq_abs]
                have h3 := two_mul_le_add_sq |Mi n a| 1
                rw [one_pow, mul_one, sq_abs] at h3
                linarith only [h3, abs_nonneg (Mi n a)]
              rw [integral_add (integrable_const _) (hM2 n).1] at h1
              simp only [integral_const, smul_eq_mul] at h1
              simp at h1
              have h2 := (hM2 n).2
              have h3 := mul_le_mul_of_nonneg_left (hS n) hC0
              have h4 : ∫ a, ‖Mi n a‖ ∂P ≤ 1 + C * ∑' k, α k ^ 2 := by
                simp only [Real.norm_eq_abs]; linarith
              calc ENNReal.ofReal (∫ a, ‖Mi n a‖ ∂P) ≤ ENNReal.ofReal (1 + C * ∑' k, α k ^ 2) :=
                    ENNReal.ofReal_le_ofReal h4
                _ = _ := by
                    rw [ENNReal.ofReal_eq_coe_nnreal hpos]; rfl
            obtain ⟨R, hR⟩ := hbdd
            filter_upwards [hmart.submartingale.exists_ae_tendsto_of_bdd hR] with a ha
            simpa only [hMi] using ha
          rw [← ae_all_iff] at hcoord
          filter_upwards [hcoord] with a ha
          choose c hc using ha
          refine ⟨WithLp.toLp 2 c, ?_⟩
          have h1 := ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).tendsto c).comp (tendsto_pi_nhds.2 hc)
          exact h1
        have pE12 : ∀ (α : ℕ → ℝ) (hα : ∀ n, 0 < α n) (hns : ¬ Summable α),
          (∀ t : ℝ≥0, interpTime α (interpIndex α t) ≤ t ∧ (t : ℝ) < interpTime α (interpIndex α t + 1)) ∧
          (∀ y : ℕ → EuclideanSpace ℝ (Fin d), Continuous (affineInterp α y)) ∧
          (∀ (y : ℕ → EuclideanSpace ℝ (Fin d)) (τ : ℝ), 0 ≤ τ →
            HasDerivWithinAt (fun r : ℝ => affineInterp α y (Real.toNNReal r))
              ((α (interpIndex α (Real.toNNReal τ) + 1))⁻¹ •
                (y (interpIndex α (Real.toNNReal τ) + 1) - y (interpIndex α (Real.toNNReal τ))))
              (Set.Ici τ) τ) := by
          clear hY hω hP hA1 hA2 hXc hXcv hXne hproj hprojL hL hG hstep hmart pB1 pB2 pB3 pB4
          intro α hα hns
          have : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin d)) := inferInstance
          have hsucc : ∀ n, interpTime α (n + 1) = interpTime α n + α (n + 1) := by
            intro n; simp [interpTime, Finset.sum_range_succ]
          have hzero : interpTime α 0 = 0 := by simp [interpTime]
          have hmono : StrictMono (interpTime α) := by
            refine strictMono_nat_of_lt_succ fun n => ?_
            rw [hsucc]; linarith [hα (n + 1)]
          have hunb : ∀ t : ℝ, ∃ n, t < interpTime α n := by
            intro t
            have hns' : ¬ Summable (fun r => α (r + 1)) := by
              rwa [summable_nat_add_iff 1]
            have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg
              (f := fun r => α (r + 1)) (fun n => (hα (n + 1)).le)).mp hns'
            obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop t).exists
            exact ⟨n, hn⟩
          have hnn : ∀ n, 0 ≤ interpTime α n := by
            intro n; rw [← hzero]; exact hmono.monotone (Nat.zero_le n)
          have part1 : ∀ t : ℝ≥0, interpTime α (interpIndex α t) ≤ t ∧
              (t : ℝ) < interpTime α (interpIndex α t + 1) := by
            intro t
            obtain ⟨N, hN⟩ := hunb t
            have hbdd : BddAbove {n : ℕ | interpTime α n ≤ t} := by
              refine ⟨N, fun n hn => ?_⟩
              by_contra h
              push Not at h
              have := hmono h
              simp only [Set.mem_ofPred_eq] at hn
              linarith
            have hne : ({n : ℕ | interpTime α n ≤ t} : Set ℕ).Nonempty :=
              ⟨0, by simp [hzero]⟩
            refine ⟨Nat.sSup_mem hne hbdd, ?_⟩
            by_contra h
            push Not at h
            have := le_csSup hbdd (show interpIndex α t + 1 ∈ {n : ℕ | interpTime α n ≤ t} from h)
            unfold interpIndex at this
            omega
          have huniq : ∀ (t : ℝ≥0) n, interpTime α n ≤ t → (t : ℝ) < interpTime α (n + 1) →
              interpIndex α t = n := by
            intro t n h1 h2
            obtain ⟨k1, k2⟩ := part1 t
            rcases lt_trichotomy (interpIndex α t) n with h | h | h
            · exact absurd (k2.trans_le ((hmono.monotone (Nat.succ_le_of_lt h)).trans h1)) (lt_irrefl _)
            · exact h
            · exact absurd (h2.trans_le ((hmono.monotone (Nat.succ_le_of_lt h)).trans k1)) (lt_irrefl _)
          -- the affine piece
          have hseg : ∀ (y : ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ) (s : ℝ), interpTime α m ≤ s →
              s ≤ interpTime α (m + 1) →
              affineInterp α y (Real.toNNReal s) =
                y m + ((s - interpTime α m) / α (m + 1)) • (y (m + 1) - y m) := by
            intro y m s h1 h2
            have hs0 : 0 ≤ s := le_trans (hnn m) h1
            have hcoe : ((Real.toNNReal s : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs0
            rcases lt_or_eq_of_le h2 with h2 | h2
            · have hi : interpIndex α (Real.toNNReal s) = m := huniq _ _ (by rw [hcoe]; exact h1)
                (by rw [hcoe]; exact h2)
              simp only [affineInterp, hi, hcoe]
            · have hi : interpIndex α (Real.toNNReal s) = m + 1 := huniq _ _ (by rw [hcoe, h2])
                (by rw [hcoe, h2]; exact hmono (Nat.lt_succ_self _))
              simp only [affineInterp, hi, hcoe]
              have hq : (interpTime α (m + 1) - interpTime α m) / α (m + 1) = 1 := by
                rw [hsucc, add_sub_cancel_left, div_self (hα (m + 1)).ne']
              rw [h2, hq, sub_self, zero_div, zero_smul, one_smul, add_zero]
              abel
          have hgderiv : ∀ (y : ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ) (r : ℝ),
              HasDerivAt (fun s : ℝ => y m + ((s - interpTime α m) / α (m + 1)) • (y (m + 1) - y m))
                ((α (m + 1))⁻¹ • (y (m + 1) - y m)) r := by
            intro y m r
            have := ((((hasDerivAt_id' r).sub_const (interpTime α m)).div_const (α (m + 1))).smul_const
              (y (m + 1) - y m)).const_add (y m)
            rw [one_div] at this
            exact this
          have part3 : ∀ (y : ℕ → EuclideanSpace ℝ (Fin d)) (τ : ℝ), 0 ≤ τ →
              HasDerivWithinAt (fun r : ℝ => affineInterp α y (Real.toNNReal r))
                ((α (interpIndex α (Real.toNNReal τ) + 1))⁻¹ •
                  (y (interpIndex α (Real.toNNReal τ) + 1) - y (interpIndex α (Real.toNNReal τ))))
                (Set.Ici τ) τ := by
            intro y τ hτ
            obtain ⟨k1, k2⟩ := part1 (Real.toNNReal τ)
            rw [Real.coe_toNNReal τ hτ] at k1 k2
            refine ((hgderiv y _ τ).hasDerivWithinAt (s := Set.Ici τ)).congr_of_eventuallyEq ?_
              (hseg y _ τ k1 k2.le)
            filter_upwards [Ico_mem_nhdsGE k2] with s hs
            exact hseg y _ s (le_trans k1 hs.1) hs.2.le
          refine ⟨part1, ?_, part3⟩
          intro y
          have hF : Continuous (fun r : ℝ => affineInterp α y (Real.toNNReal r)) := by
            refine continuous_iff_continuousAt.2 fun r => ?_
            rcases lt_or_ge r 0 with hr | hr
            · refine (continuousAt_const (y := affineInterp α y (Real.toNNReal 0))).congr ?_
              filter_upwards [Iio_mem_nhds hr] with s hs
              rw [Real.toNNReal_of_nonpos (le_of_lt hs), Real.toNNReal_zero]
            · rw [continuousAt_iff_continuous_left_right]
              refine ⟨?_, (part3 y r hr).continuousWithinAt⟩
              obtain ⟨k1, k2⟩ := part1 (Real.toNNReal r)
              rw [Real.coe_toNNReal r hr] at k1 k2
              generalize interpIndex α (Real.toNNReal r) = n at k1 k2
              rcases lt_or_eq_of_le k1 with hlt | heq
              · refine (hgderiv y n r).continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ (hseg y n r k1 k2.le)
                filter_upwards [Ioc_mem_nhdsLE hlt] with s hs
                exact hseg y n s hs.1.le (hs.2.trans k2.le)
              · rcases n with _ | m
                · rw [hzero] at heq
                  refine (continuousWithinAt_const
                    (b := affineInterp α y (Real.toNNReal r))).congr_of_eventuallyEq ?_ rfl
                  filter_upwards [self_mem_nhdsWithin] with s hs
                  rw [Real.toNNReal_of_nonpos (le_trans hs heq.ge),
                    Real.toNNReal_of_nonpos heq.ge]
                · have hlt : interpTime α m < r := heq ▸ hmono (Nat.lt_succ_self m)
                  refine (hgderiv y m r).continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_
                    (hseg y m r hlt.le heq.ge)
                  filter_upwards [Ioc_mem_nhdsLE hlt] with s hs
                  exact hseg y m s hs.1.le (hs.2.trans heq.ge)
          have : affineInterp α y = (fun r : ℝ => affineInterp α y (Real.toNNReal r)) ∘ NNReal.toReal := by
            funext t; simp
          rw [this]
          exact hF.comp NNReal.continuous_coe
        obtain ⟨hinterp, hcont, hderiv⟩ := pE12 α hA2.1 hstep.2.1
        have pE3 : ∀ (α : ℕ → ℝ) (s : ℕ → ℕ) (hα : ∀ n, 0 < α n) (hs : ∀ n, s n ≤ n)
          (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          (Pf : Flow ℝ≥0 (EuclideanSpace ℝ (Fin d)))
          (hP : ∀ (y : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0),
            HasDerivWithinAt (fun τ : ℝ => Pf (Real.toNNReal τ) y) (-h (Pf t y)) (Set.Ici (t : ℝ)) (t : ℝ))
          (L : ℝ) (hL0 : 0 ≤ L) (hL : ∀ y z, ‖h y - h z‖ ≤ L * ‖y - z‖)
          (G : ℝ) (hG0 : 0 ≤ G) (hG : ∀ y, ‖h y‖ ≤ G)
          (hstep : Summable (fun n => α n ^ 2) ∧ ¬ Summable α ∧ Tendsto s atTop atTop ∧
            Tendsto (fun n => ∑ r ∈ Finset.Ico (s n) n, α (r + 1)) atTop (𝓝 0))
          (hinterp : ∀ t : ℝ≥0, interpTime α (interpIndex α t) ≤ t ∧ (t : ℝ) < interpTime α (interpIndex α t + 1))
          (hcont : ∀ y : ℕ → EuclideanSpace ℝ (Fin d), Continuous (affineInterp α y))
          (hderiv : ∀ (y : ℕ → EuclideanSpace ℝ (Fin d)) (τ : ℝ), 0 ≤ τ →
            HasDerivWithinAt (fun r : ℝ => affineInterp α y (Real.toNNReal r))
              ((α (interpIndex α (Real.toNNReal τ) + 1))⁻¹ •
                (y (interpIndex α (Real.toNNReal τ) + 1) - y (interpIndex α (Real.toNNReal τ))))
              (Set.Ici τ) τ),
          ∀ y u : ℕ → EuclideanSpace ℝ (Fin d),
            (∀ n, y (n + 1) = y n - α (n + 1) • (h (y (s n)) + u n)) →
            (∃ M, Tendsto (fun n => ∑ k ∈ Finset.range n, α (k + 1) • u k) atTop (𝓝 M)) →
            StochApproxDyn.LimitSet.IsAsymptoticPseudotrajectory Pf (affineInterp α y) := by
          clear hY hω hP hA1 hA2 hXc hXcv hXne hproj hprojL hL hG hstep hmart pB1 pB2 pB3 pB4 hinterp hcont hderiv
          intro α s hα hs h Pf hP L hL0 hL G hG0 hG hstep hinterp hcont hderiv
          have _instCS : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin d)) := IsBoundedSMul.continuousSMul
          intro y u hy hMex
          obtain ⟨Mlim, hM⟩ := hMex
          obtain ⟨M, hMdef⟩ : ∃ M : ℕ → EuclideanSpace ℝ (Fin d),
              M = fun n => ∑ k ∈ Finset.range n, α (k + 1) • u k := ⟨_, rfl⟩
          rw [← hMdef] at hM
          obtain ⟨yt, hytdef⟩ : ∃ yt : ℕ → EuclideanSpace ℝ (Fin d), yt = fun n => y n + M n :=
            ⟨_, rfl⟩
          have hMsucc : ∀ n, M (n+1) = M n + α (n+1) • u n := by
            intro n; simp [hMdef, Finset.sum_range_succ]
          have hMstep : ∀ n, M (n+1) - M n = α (n+1) • u n := by
            intro n; rw [hMsucc n]; abel
          have hyt : ∀ n, yt (n+1) = yt n - α (n+1) • h (y (s n)) := by
            intro n
            simp only [hytdef]
            rw [hy n, hMsucc n, smul_add]; abel
          have hlin : ∀ t, affineInterp α yt t = affineInterp α y t + affineInterp α M t := by
            intro t; simp only [affineInterp, hytdef, smul_sub, smul_add]; abel
          have hθ : ∀ (Y : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0),
              ‖affineInterp α Y t - Y (interpIndex α t)‖
                ≤ ‖Y (interpIndex α t + 1) - Y (interpIndex α t)‖ := by
            intro Y t
            obtain ⟨h1, h2⟩ := hinterp t
            have hτ : interpTime α (interpIndex α t + 1)
                = interpTime α (interpIndex α t) + α (interpIndex α t + 1) := by
              simp [interpTime, Finset.sum_range_succ]
            have ha := hα (interpIndex α t + 1)
            simp only [affineInterp, add_sub_cancel_left, norm_smul]
            have h0 : 0 ≤ ((t:ℝ) - interpTime α (interpIndex α t)) / α (interpIndex α t + 1) :=
              div_nonneg (sub_nonneg.mpr h1) ha.le
            have h1' : ((t:ℝ) - interpTime α (interpIndex α t)) / α (interpIndex α t + 1) ≤ 1 := by
              rw [div_le_one ha]; linarith only [hτ, h2]
            rw [Real.norm_of_nonneg h0]
            exact mul_le_of_le_one_left (norm_nonneg _) h1'
          have hmono : Monotone (interpTime α) := by
            intro a b hab
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
              (fun i _ _ => (hα _).le)
          have hidx : Tendsto (interpIndex α) atTop atTop := by
            rw [tendsto_atTop_atTop]
            intro N
            refine ⟨Real.toNNReal (interpTime α N), fun t ht => ?_⟩
            by_contra hlt
            have h2 := (hinterp t).2
            have h3 : interpTime α (interpIndex α t + 1) ≤ interpTime α N := hmono (not_le.mp hlt)
            have h4 : (Real.toNNReal (interpTime α N) : ℝ) ≤ t := NNReal.coe_le_coe.mpr ht
            linarith only [h2, h3, h4, Real.le_coe_toNNReal (interpTime α N)]
          have hαlim : Tendsto α atTop (𝓝 0) := by
            have e : (fun n => Real.sqrt (α n ^ 2)) = α := funext fun n => Real.sqrt_sq (hα n).le
            have := hstep.1.tendsto_atTop_zero.sqrt
            rwa [e, Real.sqrt_zero] at this
          have hMd : Tendsto (fun n => M (n+1) - M n) atTop (𝓝 0) := by
            have := ((hM.comp (tendsto_add_atTop_nat 1)).sub hM)
            rw [sub_self] at this
            exact this
          have hMs : Tendsto (fun n => M n - M (s n)) atTop (𝓝 0) := by
            have := (hM.sub (hM.comp hstep.2.2.1))
            rw [sub_self] at this
            exact this
          have hyd : Tendsto (fun n => y (n+1) - y n) atTop (𝓝 0) := by
            apply squeeze_zero_norm (a := fun n => α (n+1) * G + ‖M (n+1) - M n‖)
            · intro n
              rw [hy n, hMstep n, smul_add]
              calc ‖y n - (α (n+1) • h (y (s n)) + α (n+1) • u n) - y n‖
                  = ‖-(α (n+1) • h (y (s n))) - α (n+1) • u n‖ := by congr 1; abel
                _ ≤ ‖-(α (n+1) • h (y (s n)))‖ + ‖α (n+1) • u n‖ := norm_sub_le _ _
                _ ≤ α (n+1) * G + ‖α (n+1) • u n‖ := by
                  refine add_le_add ?_ le_rfl
                  rw [norm_neg, norm_smul, Real.norm_of_nonneg (hα _).le]
                  exact mul_le_mul_of_nonneg_left (hG _) (hα _).le
            · have := ((hαlim.comp (tendsto_add_atTop_nat 1)).mul_const G).add hMd.norm
              simpa using this
          have hytb : ∀ m n, m ≤ n → ‖yt n - yt m‖ ≤ G * ∑ r ∈ Finset.Ico m n, α (r+1) := by
            intro m n hmn
            induction n, hmn using Nat.le_induction with
            | base => simp
            | succ n hmn ih =>
              rw [Finset.sum_Ico_succ_top hmn, hyt n, mul_add]
              calc ‖yt n - α (n+1) • h (y (s n)) - yt m‖
                  = ‖(yt n - yt m) - α (n+1) • h (y (s n))‖ := by congr 1; abel
                _ ≤ ‖yt n - yt m‖ + ‖α (n+1) • h (y (s n))‖ := norm_sub_le _ _
                _ ≤ _ := by
                  refine add_le_add ih ?_
                  rw [norm_smul, Real.norm_of_nonneg (hα _).le, mul_comm]
                  exact mul_le_mul_of_nonneg_right (hG _) (hα _).le
          have hys : Tendsto (fun n => y n - y (s n)) atTop (𝓝 0) := by
            apply squeeze_zero_norm
              (a := fun n => G * ∑ r ∈ Finset.Ico (s n) n, α (r+1) + ‖M n - M (s n)‖)
            · intro n
              have e : y n - y (s n) = (yt n - yt (s n)) - (M n - M (s n)) := by
                simp only [hytdef]; abel
              rw [e]
              exact (norm_sub_le _ _).trans (add_le_add_left (hytb _ _ (hs n)) _)
            · have := (hstep.2.2.2.const_mul G).add hMs.norm
              simpa using this
          have hAhat : Tendsto (affineInterp α M) atTop (𝓝 Mlim) := by
            rw [tendsto_iff_norm_sub_tendsto_zero]
            apply squeeze_zero (fun _ => norm_nonneg _)
              (g := fun t => ‖M (interpIndex α t + 1) - M (interpIndex α t)‖
                + ‖M (interpIndex α t) - Mlim‖)
            · intro t
              calc ‖affineInterp α M t - Mlim‖
                  = ‖(affineInterp α M t - M (interpIndex α t)) + (M (interpIndex α t) - Mlim)‖ := by
                    congr 1; abel
                _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (hθ M t) _)
            · have h1 := (hMd.comp hidx).norm
              have h2 := ((tendsto_iff_norm_sub_tendsto_zero.mp hM).comp hidx)
              have := h1.add h2
              rw [norm_zero, add_zero] at this
              exact this
          have hAy : Tendsto (fun t => affineInterp α y t - y (s (interpIndex α t))) atTop (𝓝 0) := by
            apply squeeze_zero_norm
              (a := fun t => ‖y (interpIndex α t + 1) - y (interpIndex α t)‖
                + ‖y (interpIndex α t) - y (s (interpIndex α t))‖)
            · intro t
              calc ‖affineInterp α y t - y (s (interpIndex α t))‖
                  = ‖(affineInterp α y t - y (interpIndex α t))
                      + (y (interpIndex α t) - y (s (interpIndex α t)))‖ := by congr 1; abel
                _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (hθ y t) _)
            · have h1 := (hyd.comp hidx).norm
              have h2 := (hys.comp hidx).norm
              have := h1.add h2
              rw [norm_zero, add_zero] at this
              exact this
          refine ⟨hcont y, ?_⟩
          intro T hT ε hε
          -- Gronwall constant
          obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε' : ℝ, 0 ≤ ε' → ∀ x ∈ Set.Icc (0:ℝ) T,
              gronwallBound 0 L ε' x ≤ ε' * C := by
            refine ⟨(T:ℝ) * Real.exp (L * T), mul_nonneg T.2 (Real.exp_pos _).le, fun ε' hε' x hx => ?_⟩
            have hx0 : 0 ≤ x := hx.1
            have hxT : x ≤ (T:ℝ) := hx.2
            have hexp : Real.exp (L * x) ≤ Real.exp (L * T) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxT hL0)
            rcases hL0.lt_or_eq with hLp | hLz
            · rw [gronwallBound_of_K_ne_0 hLp.ne']
              simp only [zero_mul, zero_add]
              have a1 : 1 - L * x ≤ Real.exp (-(L * x)) := by
                have := Real.add_one_le_exp (-(L * x)); linarith only [this]
              have a2 : Real.exp (L * x) * (1 - L * x) ≤ 1 := by
                have := mul_le_mul_of_nonneg_left a1 (Real.exp_pos (L * x)).le
                rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
              have a3 : Real.exp (L * x) - 1 ≤ L * (T * Real.exp (L * T)) := by
                have : L * x * Real.exp (L * x) ≤ L * T * Real.exp (L * T) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hxT hL0) hexp (Real.exp_pos _).le
                    (mul_nonneg hL0 T.2)
                linarith only [a2, this]
              rw [div_mul_eq_mul_div, div_le_iff₀ hLp]
              have a4 := mul_le_mul_of_nonneg_left a3 hε'
              linarith only [a4]
            · subst hLz
              rw [gronwallBound_K0]
              simp only [zero_add, zero_mul, Real.exp_zero, mul_one]
              exact mul_le_mul_of_nonneg_left hxT hε'
          set δ : ℝ := ε / (2 * (1 + 2 * L * C)) with hδdef
          have hden : 0 < 1 + 2 * L * C :=
            add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg zero_le_two hL0) hC0)
          have hδ : 0 < δ := div_pos hε (mul_pos two_pos hden)
          have hδε : δ + L * (2 * δ) * C < ε := by
            have : δ * (2 * (1 + 2 * L * C)) = ε := div_mul_cancel₀ _ (mul_pos two_pos hden).ne'
            linarith only [this, hε]
          obtain ⟨t₁, ht₁⟩ := Metric.tendsto_atTop.mp hAhat (δ / 2) (half_pos hδ)
          obtain ⟨t₂, ht₂⟩ := Metric.tendsto_atTop.mp hAy δ hδ
          refine ⟨max t₁ t₂, fun t ht w hwT => ?_⟩
          have htr : ∀ r : ℝ, 0 ≤ r → Real.toNNReal ((t:ℝ) + r) = t + Real.toNNReal r := by
            intro r hr; rw [Real.toNNReal_add (NNReal.coe_nonneg t) hr, Real.toNNReal_coe]
          have hAh2 : ∀ t' : ℝ≥0, t ≤ t' → ‖affineInterp α M t' - affineInterp α M t‖ < δ := by
            intro t' htt
            have a1 := ht₁ t' (le_trans (le_max_left _ _) (ht.trans htt))
            have a2 := ht₁ t (le_trans (le_max_left _ _) ht)
            rw [dist_eq_norm] at a1 a2
            calc ‖affineInterp α M t' - affineInterp α M t‖
                = ‖(affineInterp α M t' - Mlim) - (affineInterp α M t - Mlim)‖ := by
                  rw [sub_sub_sub_cancel_right]
              _ ≤ ‖affineInterp α M t' - Mlim‖ + ‖affineInterp α M t - Mlim‖ := norm_sub_le _ _
              _ < δ := (add_lt_add a1 a2).trans_eq (add_halves δ)
          have hAy2 : ∀ t' : ℝ≥0, t ≤ t' →
              ‖affineInterp α y t' - y (s (interpIndex α t'))‖ < δ := by
            intro t' htt
            have a1 := ht₂ t' (le_trans (le_max_right _ _) (ht.trans htt))
            rwa [dist_eq_norm, sub_zero] at a1
          set x0 := affineInterp α y t with hx0
          let e : ℝ → EuclideanSpace ℝ (Fin d) := fun r =>
            affineInterp α yt (Real.toNNReal ((t:ℝ) + r)) - affineInterp α yt t + x0
              - Pf (Real.toNNReal r) x0
          let e' : ℝ → EuclideanSpace ℝ (Fin d) := fun r =>
            -h (y (s (interpIndex α (Real.toNNReal ((t:ℝ) + r))))) + h (Pf (Real.toNNReal r) x0)
          have he_cont : ContinuousOn e (Set.Icc 0 (T:ℝ)) := by
            apply Continuous.continuousOn
            have c1 : Continuous fun r : ℝ => affineInterp α yt (Real.toNNReal ((t:ℝ) + r)) :=
              (hcont yt).comp (continuous_real_toNNReal.comp (continuous_const.add continuous_id))
            have c2 : Continuous fun r : ℝ => Pf (Real.toNNReal r) x0 :=
              Pf.continuous continuous_real_toNNReal continuous_const
            exact ((c1.sub continuous_const).add continuous_const).sub c2
          have he_deriv : ∀ r ∈ Set.Ico (0:ℝ) T, HasDerivWithinAt e (e' r) (Set.Ici r) r := by
            intro r hr
            have hr0 : 0 ≤ r := hr.1
            have d1 := hderiv yt ((t:ℝ) + r) (add_nonneg t.2 hr0)
            have d2 : HasDerivWithinAt (fun r : ℝ => (t:ℝ) + r) 1 (Set.Ici r) r :=
              ((hasDerivAt_id r).const_add (t:ℝ)).hasDerivWithinAt
            have d3 := d1.scomp r d2 (fun x hx => by simp only [Set.mem_Ici] at hx ⊢; linarith only [hx])
            have d4 := hP x0 (Real.toNNReal r)
            rw [Real.coe_toNNReal r hr0] at d4
            have d5 := ((d3.sub_const (affineInterp α yt t)).add_const x0).sub d4
            have hD : (1:ℝ) • ((α (interpIndex α (Real.toNNReal ((t:ℝ) + r)) + 1))⁻¹ •
                  (yt (interpIndex α (Real.toNNReal ((t:ℝ) + r)) + 1)
                    - yt (interpIndex α (Real.toNNReal ((t:ℝ) + r))))) - -h (Pf (Real.toNNReal r) x0)
                = e' r := by
              rw [one_smul, hyt, sub_sub_cancel_left, smul_neg, smul_smul,
                inv_mul_cancel₀ (hα _).ne', one_smul, sub_neg_eq_add]
            exact d5.congr_deriv hD
          have he0 : ‖e 0‖ ≤ 0 := by
            simp [e, Flow.map_zero_apply]
          have he_bound : ∀ r ∈ Set.Ico (0:ℝ) T, ‖e' r‖ ≤ L * ‖e r‖ + L * (2 * δ) := by
            intro r hr
            have htt : t ≤ Real.toNNReal ((t:ℝ) + r) := by rw [htr r hr.1]; exact le_self_add
            have b1 := hAy2 _ htt
            have b2 := hAh2 _ htt
            have key : Pf (Real.toNNReal r) x0 - y (s (interpIndex α (Real.toNNReal ((t:ℝ) + r))))
                = (affineInterp α y (Real.toNNReal ((t:ℝ) + r))
                      - y (s (interpIndex α (Real.toNNReal ((t:ℝ) + r)))))
                  + (affineInterp α M (Real.toNNReal ((t:ℝ) + r)) - affineInterp α M t) - e r := by
              simp only [e, hlin, hx0]; abel
            have hn : ‖e' r‖ ≤ L * ‖Pf (Real.toNNReal r) x0
                - y (s (interpIndex α (Real.toNNReal ((t:ℝ) + r))))‖ := by
              have : e' r = h (Pf (Real.toNNReal r) x0)
                  - h (y (s (interpIndex α (Real.toNNReal ((t:ℝ) + r))))) := by
                simp only [e']; abel
              rw [this]; exact hL _ _
            rw [key] at hn
            have hn2 : ‖(affineInterp α y (Real.toNNReal ((t:ℝ) + r))
                      - y (s (interpIndex α (Real.toNNReal ((t:ℝ) + r)))))
                  + (affineInterp α M (Real.toNNReal ((t:ℝ) + r)) - affineInterp α M t) - e r‖
                ≤ ‖e r‖ + 2 * δ := by
              refine (norm_sub_le _ _).trans ?_
              have := norm_add_le (affineInterp α y (Real.toNNReal ((t:ℝ) + r))
                      - y (s (interpIndex α (Real.toNNReal ((t:ℝ) + r)))))
                  (affineInterp α M (Real.toNNReal ((t:ℝ) + r)) - affineInterp α M t)
              linarith only [this, b1, b2]
            calc ‖e' r‖ ≤ L * (‖e r‖ + 2 * δ) := hn.trans (mul_le_mul_of_nonneg_left hn2 hL0)
              _ = L * ‖e r‖ + L * (2 * δ) := by ring
          have hgr := norm_le_gronwallBound_of_norm_deriv_right_le he_cont he_deriv he0 he_bound
          have hw : ‖e w‖ ≤ L * (2 * δ) * C := by
            have := hgr w ⟨w.2, hwT⟩
            rw [sub_zero] at this
            exact this.trans (hC _ (mul_nonneg hL0 (mul_nonneg zero_le_two hδ.le)) w ⟨w.2, hwT⟩)
          have hfin : affineInterp α y (t + w) - Pf w x0
              = e w - (affineInterp α M (t + w) - affineInterp α M t) := by
            have h1 : Real.toNNReal ((t:ℝ) + (w:ℝ)) = t + w := by
              rw [htr _ (NNReal.coe_nonneg w), Real.toNNReal_coe]
            simp only [e, h1, Real.toNNReal_coe, hlin, hx0]
            abel
          rw [dist_eq_norm, hfin]
          calc ‖e w - (affineInterp α M (t + w) - affineInterp α M t)‖
              ≤ ‖e w‖ + ‖affineInterp α M (t + w) - affineInterp α M t‖ := norm_sub_le _ _
            _ < L * (2 * δ) * C + δ := add_lt_add_of_le_of_lt hw (hAh2 _ le_self_add)
            _ < ε := (add_comm _ _).trans_lt hδε
        have hdet := pE3 α s hA2.1 hA2.2.1 (fun x => meanGrad F μ (proj X x)) Pf (fun y t => hP y t)
          L hL0 hL G hG0 hG hstep hinterp hcont hderiv
        filter_upwards [hmart] with a ha
        refine hdet (fun n => Y n a) _ (fun n => ?_) ha
        rw [hY.2 n a]
        simp
