-- Prove2me | solution 1 for NegativeDP.EssFinite.Supplement.theorem43
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:17:11.985276+00:00
-- url     : https://prove2.me/submissions/5770670f-b922-414e-bfeb-d89e1dd394d5

import Mathlib
import Definitions.hex_04.hex_f9.Def_DiscountedDP_Stationary_Model
import Definitions.hex_6d.hex_4d.Def_DiscountedDP_Stationary_Return
import Definitions.hex_8f.hex_c7.Def_DiscountedDP_Stationary_Operators
import Definitions.hex_b4.hex_c7.Def_NegativeDP_Stationary_Model
import Definitions.hex_65.hex_fd.Def_NegativeDP_EssFinite_Supplement_Model
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open DiscountedDP.Stationary (Hist Plan MarkovPlan Problem I T Ta U optReturn IsOptimal IsBM supNorm stationary IsGenerated IsGeneratedPlan)
open NegativeDP.Stationary (switchAt prefixPlan IsSemiMarkov IsMarkov IsRandomSemiMarkov IsRandomMarkov)

open NegativeDP
open NegativeDP.EssFinite
open NegativeDP.EssFinite.Supplement

variable {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]

/-- Theorem 4.3 (p. 877), discounted case: for any policy `π` and `p ∈ P(S)` there are a
semi-Markov `τ` and a Markov `σ` with `I(τ) ≥ I(π)` and `pI(σ) ≥ pI(π)`. The negative case is
the published `NegativeDP.Stationary.theorem43`. -/
theorem solution (P : Problem S A) (π : Plan (S := S) (A := A))
    (p : Measure S) [IsProbabilityMeasure p] :
    ∃ τ σ : Plan (S := S) (A := A), IsSemiMarkov τ ∧ IsMarkov σ ∧
      (∀ s, I P π s ≤ I P τ s) ∧ ∫ s, I P π s ∂p ≤ ∫ s, I P σ s ∂p := by
        set_option backward.isDefEq.respectTransparency false in
          set_option backward.isDefEq.respectTransparency.types false in
            classical
            letI : IsMarkovKernel P.q := P.q_markov
            letI (n : ℕ) : StandardBorelSpace (Hist S A n) := by
              dsimp [Hist, DiscountedDP.Stationary.instMeasurableSpaceHist]
              infer_instance
            have hhist (ρ : Plan (S := S) (A := A)) (s : S) (n : ℕ) :
                IsProbabilityMeasure (DiscountedDP.Stationary.historyLaw P ρ s n) := by
              induction n with
              | zero => change IsProbabilityMeasure (Measure.dirac _); exact Measure.dirac.isProbabilityMeasure
              | succ n ih =>
                letI := ih
                letI := ρ.κ_markov n
                letI : IsMarkovKernel (DiscountedDP.Stationary.nextKernel P n) := by
                  dsimp [DiscountedDP.Stationary.nextKernel]
                  infer_instance
                unfold DiscountedDP.Stationary.historyLaw
                apply Measure.isProbabilityMeasure_map
                · fun_prop
            have hstage (ρ : Plan (S := S) (A := A)) (s : S) (n : ℕ) :
                IsProbabilityMeasure (DiscountedDP.Stationary.stageLaw P ρ s n) := by
              letI := hhist ρ s n
              letI := ρ.κ_markov n
              dsimp [DiscountedDP.Stationary.stageLaw, DiscountedDP.Stationary.nextKernel]
              infer_instance
            obtain ⟨C, hC⟩ := P.r_bounded
            have hC0 : 0 ≤ C := (abs_nonneg (P.r (Classical.choice ‹Nonempty S›,
                Classical.choice ‹Nonempty A›, Classical.choice ‹Nonempty S›))).trans (hC _)
            have hreward (ρ : Plan (S := S) (A := A)) (s : S) (n : ℕ) :
                |DiscountedDP.Stationary.stageReward P ρ s n| ≤ C := by
              letI := hstage ρ s n
              simpa [DiscountedDP.Stationary.stageReward, Real.norm_eq_abs] using
                (norm_integral_le_of_norm_le_const (μ := DiscountedDP.Stationary.stageLaw P ρ s n)
                  (f := fun x => P.r (x.1.1.2, x.1.2, x.2))
                  (Filter.Eventually.of_forall fun x => hC _))
            have hsum (ρ : Plan (S := S) (A := A)) (s : S) :
                Summable (fun n : ℕ => P.β ^ n * DiscountedDP.Stationary.stageReward P ρ s n) := by
              apply Summable.of_norm_bounded (g := fun n : ℕ => P.β ^ n * C)
              · exact (summable_geometric_of_lt_one P.β_nonneg P.β_lt_one).mul_right C
              · intro n
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.β_nonneg _)]
                exact mul_le_mul_of_nonneg_left (hreward ρ s n) (pow_nonneg P.β_nonneg _)
            have hbound (ρ : Plan (S := S) (A := A)) (s : S) :
                |I P ρ s| ≤ C / (1 - P.β) := by
              have hmajor : HasSum (fun n : ℕ => P.β ^ n * C) (C / (1 - P.β)) := by
                convert (hasSum_geometric_of_lt_one P.β_nonneg P.β_lt_one).mul_right C using 1 <;> first | rfl | ring
              have ht := tsum_of_norm_bounded hmajor (f := fun n : ℕ =>
                P.β ^ n * DiscountedDP.Stationary.stageReward P ρ s n) (fun n => by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.β_nonneg _)]
                  exact mul_le_mul_of_nonneg_left (hreward ρ s n) (pow_nonneg P.β_nonneg _))
              exact ht
            have hsupp : ∀ {X : Type _} {Y : Type _} [MeasurableSpace X]
                [MeasurableSpace Y] [MetricSpace Y] [CompleteSpace Y]
                [SecondCountableTopology Y] [BorelSpace Y] [Nonempty Y]
                (κ : Kernel X Y) (hκ : ∀ x, κ x ≠ 0),
                ∃ f : X → Y, Measurable f ∧ ∀ x, f x ∈ (κ x).support := by
              intro X Y mX mY dY cY sY bY neY κ hκ
              let d : ℕ → Y := TopologicalSpace.denseSeq Y
              have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq Y
              let r : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
              have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
              have hcover (n : ℕ) : (⋃ j, Metric.ball (d j) (r n)) = Set.univ := by
                ext y
                simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
                obtain ⟨j, hj⟩ := hd.exists_dist_lt y (hr n)
                exact ⟨j, by simpa only [Metric.mem_ball, dist_comm] using hj⟩
              have hex (x : X) (n : ℕ) (B : Set Y) (hB : κ x B ≠ 0) :
                  ∃ j, κ x (B ∩ Metric.ball (d j) (r n)) ≠ 0 := by
                by_contra! h
                have hz := measure_iUnion_null h
                rw [← Set.inter_iUnion, hcover, Set.inter_univ] at hz
                exact hB hz
              have hzero (x : X) : ∃ j, κ x (Metric.ball (d j) (r 0)) ≠ 0 := by
                simpa only [Set.univ_inter] using hex x 0 Set.univ (fun hz => hκ x (Measure.measure_univ_eq_zero.mp hz))
              let first : X → ℕ := fun x => Nat.find (hzero x)
              have hfirst : Measurable first := measurable_find hzero
                (fun j => ((κ.measurable_coe Metric.isOpen_ball.measurableSet) (measurableSet_singleton 0)).compl)
              let step : ℕ → X → ℕ → ℕ := fun n x j =>
                if h : κ x (Metric.ball (d j) (r n)) ≠ 0 then
                  Nat.find (hex x (n + 1) (Metric.ball (d j) (r n)) h)
                else 0
              have hstep (n j : ℕ) : Measurable (fun x => step n x j) := by
                dsimp [step]
                refine Measurable.dite (s := {x | κ x (Metric.ball (d j) (r n)) ≠ 0})
                  (f := fun x => Nat.find (hex x.val (n + 1) (Metric.ball (d j) (r n)) x.property))
                  (g := fun _ => 0) ?_ measurable_const ?_
                · apply measurable_find
                  intro k
                  exact (((κ.measurable_coe (Metric.isOpen_ball.measurableSet.inter
                    Metric.isOpen_ball.measurableSet)).comp measurable_subtype_coe)
                      (measurableSet_singleton 0)).compl
                · exact ((κ.measurable_coe Metric.isOpen_ball.measurableSet) (measurableSet_singleton 0)).compl
              let idx : ℕ → X → ℕ := fun n => Nat.rec first (fun n f x => step n x (f x)) n
              have hidx (n : ℕ) : Measurable (idx n) := by
                induction n with
                | zero => exact hfirst
                | succ n ih =>
                  exact Measurable.comp (measurable_from_prod_countable_right (f := fun z : ℕ × X => step n z.2 z.1) (fun j => hstep n j))
                    (ih.prodMk measurable_id)
              have hpos (n : ℕ) (x : X) : κ x (Metric.ball (d (idx n x)) (r n)) ≠ 0 := by
                induction n with
                | zero => exact Nat.find_spec (hzero x)
                | succ n ih =>
                  have ht := Nat.find_spec (hex x (n + 1) (Metric.ball (d (idx n x)) (r n)) ih)
                  have hi : idx (n + 1) x = Nat.find (hex x (n + 1)
                      (Metric.ball (d (idx n x)) (r n)) ih) := by
                    simp only [idx, Nat.rec_add_one, step, dif_pos ih]
                  rw [hi]
                  exact ne_zero_of_lt (lt_of_lt_of_le (pos_iff_ne_zero.mpr ht) (measure_mono Set.inter_subset_right))
              have hdist (x : X) (n : ℕ) :
                  dist (d (idx n x)) (d (idx (n + 1) x)) ≤ 2 * (1 / 2 : ℝ) ^ n := by
                have hp := hpos n x
                have hi : idx (n + 1) x = Nat.find (hex x (n + 1)
                    (Metric.ball (d (idx n x)) (r n)) hp) := by
                  simp only [idx, Nat.rec_add_one, step, dif_pos hp]
                have ht := Nat.find_spec (hex x (n + 1) (Metric.ball (d (idx n x)) (r n)) hp)
                rw [← hi] at ht
                obtain ⟨y, hy, hy'⟩ := nonempty_of_measure_ne_zero ht
                have htri := dist_triangle (d (idx n x)) y (d (idx (n + 1) x))
                rw [Metric.mem_ball, dist_comm y] at hy
                rw [Metric.mem_ball] at hy'
                dsimp [r] at hy hy'
                rw [pow_succ] at hy'
                nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]
              have hc (x : X) : CauchySeq (fun n => d (idx n x)) :=
                cauchySeq_of_le_geometric (1 / 2) 2 (by norm_num) (hdist x)
              choose f hf using fun x => cauchySeq_tendsto_of_complete (hc x)
              refine ⟨f, ?_, ?_⟩
              · exact measurable_of_tendsto_metrizable (fun n => (measurable_of_countable d).comp (hidx n)) (tendsto_pi_nhds.mpr hf)
              · intro x
                have hs (n : ℕ) : (Metric.ball (d (idx n x)) (r n) ∩ (κ x).support).Nonempty :=
                  (κ x).nonempty_inter_support_of_pos (pos_iff_ne_zero.mpr (hpos n x))
                choose z hz hz' using hs
                have hlim : Tendsto z atTop (𝓝 (f x)) := by
                  apply (tendsto_iff_dist_tendsto_zero).2
                  have ht : Tendsto (fun n => dist (z n) (d (idx n x))) atTop (𝓝 0) :=
                    squeeze_zero (fun n => dist_nonneg) (fun n => (hz n).le)
                      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
                  have ht' := ht.add ((tendsto_iff_dist_tendsto_zero).1 (hf x))
                  exact squeeze_zero (fun n => dist_nonneg) (fun n => dist_triangle _ _ _) (by simpa using ht')
                exact Measure.isClosed_support.mem_of_tendsto hlim (Filter.Eventually.of_forall hz')
            have hsel : ∀ {X : Type _} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
                (κ : Kernel X A) [IsMarkovKernel κ] (R : Set (X × A)),
                MeasurableSet R → (∀ x, κ x (Prod.mk x ⁻¹' R) ≠ 0) →
                ∃ f : X → A, Measurable f ∧ ∀ x, (x, f x) ∈ R := by
              intro X mX stdX neX κ hκ R hR hpos
              letI := upgradeStandardBorel X
              letI := upgradeStandardBorel A
              let old : TopologicalSpace (X × A) := inferInstance
              have hclosedFiber (x : X) : @IsClosed (X × A) old {z | z.1 = x} :=
                isClosed_eq continuous_fst continuous_const
              obtain ⟨top, hle, hpol, hclosed, hopen⟩ := hR.isClopenable
              have hb : @borel (X × A) top = (inferInstance : MeasurableSpace (X × A)) := by
                rw [borel_eq_borel_of_le hpol (inferInstance : @PolishSpace (X × A) old) hle]
                exact BorelSpace.measurable_eq.symm
              letI : TopologicalSpace (X × A) := top
              letI : PolishSpace (X × A) := hpol
              letI : BorelSpace (X × A) := ⟨hb.symm⟩
              letI := TopologicalSpace.upgradeIsCompletelyMetrizable (X × A)
              let θ : Kernel X (X × A) := (Kernel.id ×ₖ κ).restrict hR
              have hθ (x : X) : θ x ≠ 0 := by
                intro hz
                have he := congrArg (fun μ : Measure (X × A) => μ Set.univ) hz
                have heq : θ x Set.univ = κ x (Prod.mk x ⁻¹' R) := by
                  dsimp only [θ]
                  rw [Kernel.restrict_apply, Measure.restrict_apply_univ,
                    Kernel.id_prod_apply' _ _ hR]
                rw [heq] at he
                exact hpos x he
              obtain ⟨f, hf, hfs⟩ := hsupp θ hθ
              have hfR (x : X) : f x ∈ R := by
                apply (θ x).support_subset_of_isClosed hclosed _ (hfs x)
                dsimp [θ]
                rw [Kernel.restrict_apply]
                exact ae_restrict_mem hR
              have hfst (x : X) : (f x).1 = x := by
                have hc : IsClosed {z : X × A | z.1 = x} :=
                  ⟨hle _ (hclosedFiber x).isOpen_compl⟩
                have hae : {z : X × A | z.1 = x} ∈ ae (θ x) := by
                  change {z : X × A | z.1 = x} ∈ ae (((Kernel.id ×ₖ κ) x).restrict R)
                  apply ae_restrict_of_ae
                  have he : (Kernel.id ×ₖ κ) x {z : X × A | z.1 ≠ x} = 0 := by
                    rw [Kernel.id_prod_apply' _ _ (by measurability)]
                    simp
                  exact he
                exact (θ x).support_subset_of_isClosed hc hae (hfs x)
              refine ⟨fun x => (f x).2, ?_, fun x => ?_⟩
              · exact measurable_snd.comp hf
              · have hpair : f x = (x, (f x).2) := by ext <;> simp [hfst]
                rw [← hpair]
                exact hfR x
            have hpur : ∀ {X : Type _} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
                (κ : Kernel X A) [IsMarkovKernel κ] (u : X × A → ℝ),
                Measurable u → (∃ M : ℝ, ∀ z, |u z| ≤ M) →
                ∃ f : X → A, Measurable f ∧ ∀ x, (∫ a, u (x, a) ∂κ x) ≤ u (x, f x) := by
              intro X mX stdX neX κ hκ u hu huB
              obtain ⟨M, hM⟩ := huB
              have hint (x : X) : Integrable (fun a => u (x, a)) (κ x) :=
                Integrable.of_bound ((hu.comp measurable_prodMk_left).aestronglyMeasurable) M
                  (Filter.Eventually.of_forall (fun a => hM _))
              have hm : Measurable (fun x => ∫ a, u (x, a) ∂κ x) :=
                hu.stronglyMeasurable.integral_kernel_prod_right'.measurable
              apply hsel κ {z | (∫ a, u (z.1, a) ∂κ z.1) ≤ u z}
              · exact measurableSet_le (hm.comp measurable_fst) hu
              · intro x
                exact (measure_integral_le_pos (hint x)).ne'
            have hres : ∀ {Z : Type _} [MeasurableSpace Z] (L : Kernel Z Z) [IsMarkovKernel L]
                (w : Z → ℝ) (M : ℝ), Measurable w → (∀ z, |w z| ≤ M) →
                ∃ v : Z → ℝ, Measurable v ∧ (∀ z, |v z| ≤ M / (1 - P.β)) ∧
                  ∀ z, v z = w z + P.β * ∫ t, v t ∂L z := by
              intro Z mZ L hL w M hw hwB
              let K : ℕ → Kernel Z Z := fun n => Nat.rec Kernel.id (fun _ K => K ∘ₖ L) n
              have hK (n : ℕ) : IsMarkovKernel (K n) := by
                induction n with
                | zero => dsimp [K]; infer_instance
                | succ n ih => letI := ih; dsimp only [K, Nat.rec_add_one]; infer_instance
              have hint (μ : Measure Z) [IsProbabilityMeasure μ] : Integrable w μ :=
                Integrable.of_bound hw.aestronglyMeasurable M (Filter.Eventually.of_forall hwB)
              let f : ℕ → Z → ℝ := fun n z => ∫ t, w t ∂K n z
              have hfm (n : ℕ) : Measurable (f n) := hw.stronglyMeasurable.integral_kernel.measurable
              have hfB (n : ℕ) (z : Z) : |f n z| ≤ M := by
                change |∫ t : Z, w t ∂K n z| ≤ M
                letI : IsProbabilityMeasure (K n z) := (hK n).isProbabilityMeasure z
                have ht := @norm_integral_le_of_norm_le_const Z ℝ _ _ mZ (K n z) (by infer_instance) w M
                    (show ∀ᵐ t ∂K n z, ‖w t‖ ≤ M from by
                      simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall hwB)
                have hm : ((K n) z).real Set.univ = 1 :=
                  @probReal_univ Z mZ ((K n) z) ((hK n).isProbabilityMeasure z)
                rw [hm, mul_one] at ht
                exact ht
              have hmajor : HasSum (fun n : ℕ => P.β ^ n * M) (M / (1 - P.β)) := by
                convert (hasSum_geometric_of_lt_one P.β_nonneg P.β_lt_one).mul_right M using 1 <;>
                  first | rfl | ring
              have hs (z : Z) : Summable (fun n : ℕ => P.β ^ n * f n z) := by
                apply Summable.of_norm_bounded hmajor.summable
                intro n
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.β_nonneg _)]
                exact mul_le_mul_of_nonneg_left (hfB n z) (pow_nonneg P.β_nonneg _)
              let v : Z → ℝ := fun z => ∑' n : ℕ, P.β ^ n * f n z
              have hv : Measurable v := Measurable.tsum (fun n => measurable_const.mul (hfm n))
              have hvB (z : Z) : |v z| ≤ M / (1 - P.β) := by
                exact tsum_of_norm_bounded hmajor (f := fun n : ℕ => P.β ^ n * f n z) (fun n => by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.β_nonneg _)]
                  exact mul_le_mul_of_nonneg_left (hfB n z) (pow_nonneg P.β_nonneg _))
              refine ⟨v, hv, hvB, fun z => ?_⟩
              have hfi (n : ℕ) : Integrable (f n) (L z) :=
                Integrable.of_bound (hfm n).aestronglyMeasurable M
                  (Filter.Eventually.of_forall (hfB n))
              have hcomm : ∫ t, v t ∂L z = ∑' n : ℕ, P.β ^ n * ∫ t, f n t ∂L z := by
                dsimp only [v]
                rw [← integral_tsum_of_summable_integral_norm]
                · simp_rw [integral_const_mul]
                · intro n
                  exact (hfi n).const_mul _
                · apply Summable.of_norm_bounded hmajor.summable
                  intro n
                  have ht := norm_integral_le_of_norm_le_const (μ := L z)
                    (f := fun t => ‖P.β ^ n * f n t‖) (C := P.β ^ n * M)
                    (Filter.Eventually.of_forall (fun t => by
                      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
                        abs_mul, abs_of_nonneg (pow_nonneg P.β_nonneg _)]
                      exact mul_le_mul_of_nonneg_left (hfB n t) (pow_nonneg P.β_nonneg _)))
                  simpa using ht
              have hf0 : f 0 z = w z := by
                dsimp [f, K]
                rw [Kernel.id_apply, integral_dirac' _ _ hw.stronglyMeasurable]
              have hfs (n : ℕ) : f (n + 1) z = ∫ t, f n t ∂L z := by
                letI := hK n
                dsimp only [f, K, Nat.rec_add_one]
                exact Kernel.integral_comp (hint _)
              change (∑' n : ℕ, P.β ^ n * f n z) = _
              rw [(hs z).tsum_eq_zero_add, pow_zero, one_mul, hf0, hcomm]
              congr 1
              simp_rw [pow_succ, hfs]
              rw [← tsum_mul_left]
              congr 1
              funext n
              ring
            have htel (a b : ℕ → ℝ) (B : ℝ)
                (hb : ∀ n, |b n| ≤ B)
                (ha : Summable (fun n : ℕ => P.β ^ n * a n))
                (hstep : ∀ n, b n ≤ a n + P.β * b (n + 1)) :
                b 0 ≤ ∑' n : ℕ, P.β ^ n * a n := by
              have hfin (n : ℕ) : b 0 ≤ (∑ k ∈ Finset.range n, P.β ^ k * a k) + P.β ^ n * b n := by
                induction n with
                | zero => simp
                | succ n ih =>
                  have hs := mul_le_mul_of_nonneg_left (hstep n) (pow_nonneg P.β_nonneg n)
                  rw [Finset.sum_range_succ, pow_succ]
                  nlinarith
              have hterm : Tendsto (fun n : ℕ => P.β ^ n * b n) atTop (𝓝 0) := by
                apply tendsto_zero_iff_norm_tendsto_zero.mpr
                apply squeeze_zero (g := fun n : ℕ => P.β ^ n * B) (fun n => norm_nonneg _)
                · intro n
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.β_nonneg _)]
                  exact mul_le_mul_of_nonneg_left (hb n) (pow_nonneg P.β_nonneg _)
                · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one P.β_nonneg P.β_lt_one).mul_const B
              simpa using ge_of_tendsto ((ha.hasSum.tendsto_sum_nat).add hterm) (Filter.Eventually.of_forall hfin)
            have hn (n : ℕ) (ha : Hist S A n × A) :
                DiscountedDP.Stationary.nextKernel P n ha = P.q (ha.1.2, ha.2) := by
              unfold DiscountedDP.Stationary.nextKernel
              rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]
            have hnextM (n : ℕ) : IsMarkovKernel (DiscountedDP.Stationary.nextKernel P n) := by
              dsimp [DiscountedDP.Stationary.nextKernel]
              infer_instance
            have hhistm (ρ : Plan (S := S) (A := A)) (n : ℕ) :
                Measurable (fun s => DiscountedDP.Stationary.historyLaw P ρ s n) := by
              induction n with
              | zero =>
                exact (Measure.measurable_dirac).comp (measurable_const.prodMk measurable_id)
              | succ n ih =>
                letI := ρ.κ_markov n
                letI := hnextM n
                letI (s : S) := hhist ρ s n
                have hm₁ : Measurable (fun s => DiscountedDP.Stationary.historyLaw P ρ s n ⊗ₘ ρ.κ n) := by
                  simp_rw [Measure.compProd_eq_comp_prod]
                  exact (Measure.measurable_bind' (Kernel.id ×ₖ ρ.κ n).measurable).comp ih
                have hm₂ : Measurable (fun s =>
                    (DiscountedDP.Stationary.historyLaw P ρ s n ⊗ₘ ρ.κ n) ⊗ₘ
                      DiscountedDP.Stationary.nextKernel P n) := by
                  rw [show (fun s => (DiscountedDP.Stationary.historyLaw P ρ s n ⊗ₘ ρ.κ n) ⊗ₘ
                      DiscountedDP.Stationary.nextKernel P n) = (fun s =>
                        (Kernel.id ×ₖ DiscountedDP.Stationary.nextKernel P n) ∘ₘ
                          (DiscountedDP.Stationary.historyLaw P ρ s n ⊗ₘ ρ.κ n)) by
                    funext s; exact Measure.compProd_eq_comp_prod _ _]
                  exact (Measure.measurable_bind'
                    (Kernel.id ×ₖ DiscountedDP.Stationary.nextKernel P n).measurable).comp hm₁
                exact (Measure.measurable_map _ (by fun_prop)).comp hm₂
            let H (ρ : Plan (S := S) (A := A)) (n : ℕ) : Kernel S (Hist S A n) :=
              ⟨fun s => DiscountedDP.Stationary.historyLaw P ρ s n, hhistm ρ n⟩
            have hH (ρ : Plan (S := S) (A := A)) (n : ℕ) : IsMarkovKernel (H ρ n) :=
              ⟨fun s => hhist ρ s n⟩
            let sn (n : ℕ) : ((Hist S A n × A) × S) → Hist S A (n + 1) :=
              fun x => NegativeDP.Switching.Hist.snoc x.1.1 x.1.2 x.2
            have hsn (n : ℕ) : Measurable (sn n) := by
              dsimp [sn, NegativeDP.Switching.Hist.snoc]
              fun_prop
            have hstepInt (ρ : Plan (S := S) (A := A)) (s : S) (n : ℕ)
                (F : ((Hist S A n × A) × S) → ℝ) (hF : Measurable F)
                (M : ℝ) (hFB : ∀ z, |F z| ≤ M) :
                (∫ z, F z ∂DiscountedDP.Stationary.stageLaw P ρ s n) =
                  ∫ h, ∫ a, ∫ t, F ((h, a), t) ∂P.q (h.2, a) ∂ρ.κ n h
                    ∂DiscountedDP.Stationary.historyLaw P ρ s n := by
              letI := ρ.κ_markov n
              letI := hhist ρ s n
              letI := hnextM n
              have hi : Integrable F (DiscountedDP.Stationary.stageLaw P ρ s n) := by
                letI := hstage ρ s n
                exact Integrable.of_bound hF.aestronglyMeasurable M
                  (by simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall hFB)
              rw [show DiscountedDP.Stationary.stageLaw P ρ s n =
                (DiscountedDP.Stationary.historyLaw P ρ s n ⊗ₘ ρ.κ n) ⊗ₘ
                  DiscountedDP.Stationary.nextKernel P n from rfl]
              rw [Measure.integral_compProd hi]
              rw [Measure.integral_compProd]
              · simp_rw [hn]
              · apply Integrable.of_bound
                  hF.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable M
                filter_upwards with z
                have ht := norm_integral_le_of_norm_le_const (μ := DiscountedDP.Stationary.nextKernel P n z)
                  (f := fun t => F (z, t)) (C := M) (by
                    simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall (fun t => hFB (z, t)))
                simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using ht
            have hhistInt (ρ : Plan (S := S) (A := A)) (s : S) (n : ℕ)
                (F : Hist S A (n + 1) → ℝ) (hF : Measurable F)
                (M : ℝ) (hFB : ∀ z, |F z| ≤ M) :
                (∫ h, F h ∂DiscountedDP.Stationary.historyLaw P ρ s (n + 1)) =
                  ∫ h, ∫ a, ∫ t, F (sn n ((h, a), t)) ∂P.q (h.2, a) ∂ρ.κ n h
                    ∂DiscountedDP.Stationary.historyLaw P ρ s n := by
              change (∫ h, F h ∂(DiscountedDP.Stationary.stageLaw P ρ s n).map (sn n)) = _
              rw [integral_map (hsn n).aemeasurable hF.aestronglyMeasurable]
              exact hstepInt ρ s n (F ∘ sn n) (hF.comp (hsn n)) M (fun z => hFB _)
            have hstageMeas (ρ : Plan (S := S) (A := A)) (n : ℕ) :
                Measurable (fun s => DiscountedDP.Stationary.stageReward P ρ s n) := by
              letI := ρ.κ_markov n
              letI := hH ρ n
              letI := hnextM n
              let J : Kernel S ((Hist S A n × A) × S) :=
                (Kernel.id ×ₖ DiscountedDP.Stationary.nextKernel P n) ∘ₖ
                  ((Kernel.id ×ₖ ρ.κ n) ∘ₖ H ρ n)
              have heq (s : S) : J s = DiscountedDP.Stationary.stageLaw P ρ s n := by
                dsimp only [J]
                rw [Kernel.comp_apply, Kernel.comp_apply]
                simp only [← Measure.compProd_eq_comp_prod]
                rfl
              have hm : Measurable (fun s => ∫z, P.r (z.1.1.2, z.1.2, z.2) ∂J s) :=
                (P.r_measurable.comp (by fun_prop)).stronglyMeasurable.integral_kernel.measurable
              simpa only [heq, DiscountedDP.Stationary.stageReward] using hm
            have hIMeas (ρ : Plan (S := S) (A := A)) : Measurable (I P ρ) :=
              Measurable.tsum (fun n => measurable_const.mul (hstageMeas ρ n))
            have hpid : ∀ {X : Type _} [MeasurableSpace X] [MeasurableSingletonClass X]
                (κ : Kernel X A) [IsMarkovKernel κ] (u : X × A → ℝ), Measurable u →
                ∀ x, (∫ z, u z ∂(Kernel.id ×ₖ κ) x) = ∫ a, u (x, a) ∂κ x := by
              intro X mX msX κ hκ u hu x
              rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
                integral_map measurable_prodMk_left.aemeasurable hu.aestronglyMeasurable]
            let s₀ : S := Classical.choice ‹Nonempty S›
            let X := Bool × S
            letI : StandardBorelSpace X := by dsimp [X]; infer_instance
            let Z := ℕ × (X × S)
            letI : StandardBorelSpace Z := by dsimp [Z, X]; infer_instance
            letI : Nonempty Z := by dsimp [Z, X]; infer_instance
            let initK : Kernel X S := ⟨fun x => if x.1 = true then Measure.dirac x.2 else p, by
              exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
                (Measure.measurable_dirac.comp measurable_snd) measurable_const⟩
            letI : IsMarkovKernel initK := ⟨fun x => by
              change IsProbabilityMeasure (if x.1 = true then Measure.dirac x.2 else p)
              split_ifs <;> infer_instance⟩
            let μ (n : ℕ) : Kernel X (Hist S A n) := H π n ∘ₖ initK
            have hμ (n : ℕ) : IsMarkovKernel (μ n) := by
              letI := hH π n
              dsimp [μ]
              infer_instance
            let γ (n : ℕ) : Kernel X (S × A) :=
              (((Kernel.id ×ₖ π.κ n) ∘ₖ μ n).map (fun ha => (ha.1.2, ha.2)))
            have hγ (n : ℕ) : IsMarkovKernel (γ n) := by
              letI := π.κ_markov n
              letI := hμ n
              exact Kernel.IsMarkovKernel.map _ (by try dsimp only [Z, X, Hist]; fun_prop)
            let η (n : ℕ) : Kernel (X × S) A := (γ n).condKernel
            have hη (n : ℕ) : IsMarkovKernel (η n) := by
              letI := hγ n
              dsimp [η]
              infer_instance
            let κ : Kernel Z A := ⟨fun z => η z.1 z.2,
              measurable_from_prod_countable_right (fun n => (η n).measurable)⟩
            letI : IsMarkovKernel κ := ⟨fun z => (hη z.1).isProbabilityMeasure z.2⟩
            let qZ : Kernel (Z × A) S := P.q.comap (fun za => (za.1.2.2, za.2)) (by try dsimp only [Z, X, Hist]; fun_prop)
            letI : IsMarkovKernel qZ := by dsimp [qZ]; infer_instance
            let Q : Kernel (Z × A) Z := (Kernel.id ×ₖ qZ).map
              (fun zt => (zt.1.1.1 + 1, (zt.1.1.2.1, zt.2)))
            letI : IsMarkovKernel Q := Kernel.IsMarkovKernel.map _ (by try dsimp only [Z, X, Hist]; fun_prop)
            have hQ (v : Z → ℝ) (hv : Measurable v) (z : Z × A) :
                (∫ t, v t ∂Q z) = ∫ t, v (z.1.1 + 1, (z.1.2.1, t)) ∂P.q (z.1.2.2, z.2) := by
              have hm : Measurable (fun zt : (Z × A) × S => v (zt.1.1.1 + 1, (zt.1.1.2.1, zt.2))) :=
                hv.comp (by try dsimp only [Z, X, Hist]; fun_prop)
              dsimp only [Q]
              rw [Kernel.map_apply _ (by try dsimp only [Z, X, Hist]; fun_prop),
                integral_map (by try dsimp only [Z, X, Hist]; fun_prop) hv.aestronglyMeasurable,
                Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
                integral_map measurable_prodMk_left.aemeasurable hm.aestronglyMeasurable]
              rfl
            let R : S × A → ℝ := fun sa => ∫ t, P.r (sa.1, sa.2, t) ∂P.q sa
            have hRm : Measurable R :=
              (P.r_measurable.comp (show Measurable (fun z : (S × A) × S => (z.1.1, z.1.2, z.2)) by
                fun_prop)).stronglyMeasurable.integral_kernel_prod_right'.measurable
            have hRB (sa : S × A) : |R sa| ≤ C := by
              have ht := norm_integral_le_of_norm_le_const (μ := P.q sa)
                (f := fun t => P.r (sa.1, sa.2, t)) (C := C)
                (by simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall (fun t => hC (sa.1, sa.2, t)))
              simpa only [R, Real.norm_eq_abs, probReal_univ, mul_one] using ht
            let L : Kernel Z Z := Q ∘ₖ (Kernel.id ×ₖ κ)
            letI : IsMarkovKernel L := by dsimp [L]; infer_instance
            let w : Z → ℝ := fun z => ∫ a, R (z.2.2, a) ∂κ z
            have hwm : Measurable w :=
              (hRm.comp (show Measurable (fun za : Z × A => (za.1.2.2, za.2)) by
                try dsimp only [Z, X, Hist]; fun_prop)).stronglyMeasurable.integral_kernel_prod_right'.measurable
            have hwB (z : Z) : |w z| ≤ C := by
              have ht := norm_integral_le_of_norm_le_const (μ := κ z)
                (f := fun a => R (z.2.2, a)) (C := C)
                (by simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall (fun a => hRB (z.2.2, a)))
              simpa only [w, Real.norm_eq_abs, probReal_univ, mul_one] using ht
            obtain ⟨v, hvm, hvB, hvL⟩ := hres L w C hwm hwB
            let B : ℝ := C / (1 - P.β)
            have hB : 0 ≤ B := div_nonneg hC0 (sub_pos.mpr P.β_lt_one).le
            have hvint (ν : Measure Z) [IsProbabilityMeasure ν] : Integrable v ν :=
              Integrable.of_bound hvm.aestronglyMeasurable B
                (by simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall hvB)
            have hLint (z : Z) : (∫t, v t ∂L z) = ∫ a, ∫ t,
                v (z.1 + 1, (z.2.1, t)) ∂P.q (z.2.2, a) ∂κ z := by
              dsimp only [L]
              rw [Kernel.integral_comp (hvint _), Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
                integral_map measurable_prodMk_left.aemeasurable
                  hvm.stronglyMeasurable.integral_kernel.aestronglyMeasurable]
              apply integral_congr_ae
              exact Filter.Eventually.of_forall (fun a => hQ v hvm (z, a))
            let u : Z × A → ℝ := fun za => R (za.1.2.2, za.2) + P.β * ∫ t, v t ∂Q za
            have hum : Measurable u :=
              (hRm.comp (by try dsimp only [Z, X, Hist]; fun_prop)).add (measurable_const.mul hvm.stronglyMeasurable.integral_kernel.measurable)
            have huB (za : Z × A) : |u za| ≤ C + P.β * B := by
              have ht := norm_integral_le_of_norm_le_const (μ := Q za) (f := v) (C := B)
                (by simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall hvB)
              have hi : |∫t, v t ∂Q za| ≤ B := by simpa using ht
              exact (abs_add_le _ _).trans (add_le_add (hRB _) (by
                rw [abs_mul, abs_of_nonneg P.β_nonneg]
                exact mul_le_mul_of_nonneg_left hi P.β_nonneg))
            have hvκ (z : Z) : v z = ∫ a, u (z, a) ∂κ z := by
              rw [hvL]
              have hiR : Integrable (fun a => R (z.2.2, a)) (κ z) :=
                Integrable.of_bound (hRm.comp (by try dsimp only [Z, X, Hist]; fun_prop)).aestronglyMeasurable C
                  (by simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall (fun a => hRB _))
              have hiV : Integrable (fun a => ∫t, v t ∂Q (z, a)) (κ z) := by
                apply Integrable.of_bound
                  (hvm.stronglyMeasurable.integral_kernel.measurable.comp measurable_prodMk_left).aestronglyMeasurable B
                filter_upwards with a
                have ht := norm_integral_le_of_norm_le_const (μ := Q (z, a)) (f := v) (C := B)
                  (by simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall hvB)
                simpa using ht
              dsimp only [u, w]
              rw [integral_add hiR (hiV.const_mul _), integral_const_mul]
              congr 1
              apply congrArg (fun t : ℝ => P.β * t)
              exact hLint z |>.trans (integral_congr_ae (Filter.Eventually.of_forall (fun a => (hQ v hvm (z, a)).symm)))
            obtain ⟨g, hgm, hg⟩ := hpur κ u hum ⟨C + P.β * B, huB⟩
            have hgV (z : Z) : v z ≤ R (z.2.2, g z) + P.β * ∫ t,
                v (z.1 + 1, (z.2.1, t)) ∂P.q (z.2.2, g z) := by
              rw [hvκ]
              simpa only [u, hQ v hvm] using hg z
            have hγint (n : ℕ) (x : X) (f : S × A → ℝ) (hf : Measurable f)
                (M : ℝ) (hfB : ∀ sa, |f sa| ≤ M) :
                (∫ sa, f sa ∂γ n x) = ∫ h, ∫ a, f (h.2, a) ∂π.κ n h ∂μ n x := by
              letI := π.κ_markov n
              letI := hμ n
              dsimp only [γ]
              rw [Kernel.map_apply _ (by try dsimp only [Z, X, Hist]; fun_prop), integral_map (by try dsimp only [Z, X, Hist]; fun_prop) hf.aestronglyMeasurable]
              rw [Kernel.integral_comp]
              · apply integral_congr_ae
                exact Filter.Eventually.of_forall (fun h =>
                  hpid (π.κ n) (fun ha => f (ha.1.2, ha.2)) (hf.comp (by try dsimp only [Z, X, Hist]; fun_prop)) h)
              · apply Integrable.of_bound (hf.comp (by try dsimp only [Z, X, Hist]; fun_prop)).aestronglyMeasurable M
                exact Filter.Eventually.of_forall (fun z => hfB _)
            have hγdis (n : ℕ) (x : X) (f : S × A → ℝ) (hf : Measurable f)
                (M : ℝ) (hfB : ∀ sa, |f sa| ≤ M) :
                (∫ sa, f sa ∂γ n x) = ∫ s, ∫ a, f (s, a) ∂η n (x, s) ∂(γ n).fst x := by
              letI := hγ n
              letI := hη n
              have heq : (γ n).fst ⊗ₖ η n = γ n := Kernel.disintegrate (γ n) (η n)
              rw [← heq]
              rw [ProbabilityTheory.integral_compProd]
              · rw [heq]
              · apply Integrable.of_bound hf.aestronglyMeasurable M
                exact Filter.Eventually.of_forall hfB
            have hγfst (n : ℕ) (x : X) (f : S → ℝ) (hf : Measurable f)
                (M : ℝ) (hfB : ∀ s, |f s| ≤ M) :
                (∫ s, f s ∂(γ n).fst x) = ∫ h, f h.2 ∂μ n x := by
              letI := π.κ_markov n
              rw [Kernel.fst_apply, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
              rw [hγint n x (fun sa => f sa.1) (hf.comp measurable_fst) M (fun sa => hfB _)]
              simp
            have hγFormula (n : ℕ) (x : X) (F : S × A × S → ℝ) (hF : Measurable F)
                (M : ℝ) (hFB : ∀ z, |F z| ≤ M) :
                (∫ sa, ∫ t, F (sa.1, sa.2, t) ∂P.q sa ∂γ n x) =
                ∫ s, ∫ z, F (z.1.1.2, z.1.2, z.2) ∂DiscountedDP.Stationary.stageLaw P π s n ∂initK x := by
              letI := π.κ_markov n
              letI := hμ n
              letI := hH π n
              let F₁ : S × A → ℝ := fun sa => ∫ t, F (sa.1, sa.2, t) ∂P.q sa
              have hF₁ : Measurable F₁ :=
                (hF.comp (show Measurable (fun z : (S × A) × S => (z.1.1, z.1.2, z.2)) by
                fun_prop)).stronglyMeasurable.integral_kernel_prod_right'.measurable
              have hF₁B (sa : S × A) : |F₁ sa| ≤ M := by
                have ht := norm_integral_le_of_norm_le_const (μ := P.q sa)
                  (f := fun t => F (sa.1, sa.2, t)) (C := M)
                  (by simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall (fun t => hFB _))
                simpa [F₁] using ht
              let F₂ : Hist S A n → ℝ := fun h => ∫ a, F₁ (h.2, a) ∂π.κ n h
              have hF₂ : Measurable F₂ :=
                (hF₁.comp (show Measurable (fun ha : Hist S A n × A => (ha.1.2, ha.2)) by
                  dsimp only [Hist]; fun_prop)).stronglyMeasurable.integral_kernel_prod_right'.measurable
              have hF₂B (h : Hist S A n) : |F₂ h| ≤ M := by
                have ht := norm_integral_le_of_norm_le_const (μ := π.κ n h)
                  (f := fun a => F₁ (h.2, a)) (C := M)
                  (by simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall (fun a => hF₁B _))
                simpa [F₂] using ht
              change (∫ sa, F₁ sa ∂γ n x) = _
              rw [hγint n x F₁ hF₁ M hF₁B]
              change (∫ h, F₂ h ∂(H π n ∘ₖ initK) x) = _
              rw [Kernel.integral_comp]
              · apply integral_congr_ae
                exact Filter.Eventually.of_forall (fun s =>
                  (hstepInt π s n (fun z => F (z.1.1.2, z.1.2, z.2))
                    (hF.comp (by try dsimp only [Z, X, Hist]; fun_prop)) M (fun z => hFB _)).symm)
              · exact Integrable.of_bound hF₂.aestronglyMeasurable M
                  (by simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall hF₂B)
            have hγR (n : ℕ) (x : X) : (∫ sa, R sa ∂γ n x) =
                ∫ s, DiscountedDP.Stationary.stageReward P π s n ∂initK x :=
              hγFormula n x P.r P.r_measurable C hC
            have hγNext (n : ℕ) (x : X) (f : S → ℝ) (hf : Measurable f)
                (M : ℝ) (hfB : ∀ s, |f s| ≤ M) :
                (∫ sa, ∫ t, f t ∂P.q sa ∂γ n x) = ∫ h, f h.2 ∂μ (n + 1) x := by
              letI := hH π (n + 1)
              rw [hγFormula n x (fun z => f z.2.2) (hf.comp (measurable_snd.comp measurable_snd)) M (fun z => hfB _)]
              change _ = ∫ h, f h.2 ∂(H π (n + 1) ∘ₖ initK) x
              rw [Kernel.integral_comp]
              · apply integral_congr_ae
                filter_upwards with s
                change _ = ∫ h, f h.2 ∂(DiscountedDP.Stationary.stageLaw P π s n).map (sn n)
                symm
                exact integral_map (f := fun h : Hist S A (n + 1) => f h.2) (hsn n).aemeasurable
                  (hf.comp (show Measurable (fun h : Hist S A (n + 1) => h.2) from measurable_snd)).aestronglyMeasurable
              · apply Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable M
                exact Filter.Eventually.of_forall (fun h => hfB _)
            have hbase (x : X) : (∫ s, I P π s ∂initK x) = ∫ s, v (0, (x, s)) ∂initK x := by
              let a : ℕ → ℝ := fun n => ∫ s, DiscountedDP.Stationary.stageReward P π s n ∂initK x
              let b : ℕ → ℝ := fun n => ∫ h, v (n, (x, h.2)) ∂μ n x
              have haB (n : ℕ) : |a n| ≤ C := by
                have ht := norm_integral_le_of_norm_le_const (μ := initK x)
                  (f := fun s => DiscountedDP.Stationary.stageReward P π s n) (C := C)
                  (by simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall (hreward π · n))
                simpa [a] using ht
              have hbB (n : ℕ) : |b n| ≤ B := by
                letI := hμ n
                have ht := norm_integral_le_of_norm_le_const (μ := μ n x)
                  (f := fun h => v (n, (x, h.2))) (C := B)
                  (by simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall (fun h : Hist S A n => hvB (n, (x, h.2))))
                simpa [b] using ht
              have hmajor : Summable (fun n : ℕ => P.β ^ n * C) :=
                (summable_geometric_of_lt_one P.β_nonneg P.β_lt_one).mul_right C
              have hasa : Summable (fun n : ℕ => P.β ^ n * a n) := by
                apply Summable.of_norm_bounded hmajor
                intro n
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.β_nonneg _)]
                exact mul_le_mul_of_nonneg_left (haB n) (pow_nonneg P.β_nonneg _)
              have hrec (n : ℕ) : b n = a n + P.β * b (n + 1) := by
                letI := hγ n
                letI := hμ n
                letI := hη n
                let f : S → ℝ := fun t => v (n + 1, (x, t))
                have hfm : Measurable f := hvm.comp (by try dsimp only [Z, X, Hist]; fun_prop)
                let J : S × A → ℝ := fun sa => ∫ t, f t ∂P.q sa
                have hJm : Measurable J := hfm.stronglyMeasurable.integral_kernel.measurable
                have hJB (sa : S × A) : |J sa| ≤ B := by
                  have ht := norm_integral_le_of_norm_le_const (μ := P.q sa) (f := f) (C := B)
                    (by simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall (fun t => hvB (n + 1, (x, t))))
                  simpa using ht
                let F : S × A → ℝ := fun sa => R sa + P.β * J sa
                have hFm : Measurable F := hRm.add (measurable_const.mul hJm)
                have hFB (sa : S × A) : |F sa| ≤ C + P.β * B :=
                  (abs_add_le _ _).trans (add_le_add (hRB sa) (by
                    rw [abs_mul, abs_of_nonneg P.β_nonneg]
                    exact mul_le_mul_of_nonneg_left (hJB sa) P.β_nonneg))
                have hiR : Integrable R (γ n x) := Integrable.of_bound hRm.aestronglyMeasurable C
                  (by simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall hRB)
                have hiJ : Integrable J (γ n x) := Integrable.of_bound hJm.aestronglyMeasurable B
                  (by simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall hJB)
                calc
                  b n = ∫ s, v (n, (x, s)) ∂(γ n).fst x :=
                    (hγfst n x (fun s => v (n, (x, s)))
                      (hvm.comp (by try dsimp only [Z, X, Hist]; fun_prop)) B (fun s => hvB _)).symm
                  _ = ∫ s, ∫ a, F (s, a) ∂η n (x, s) ∂(γ n).fst x := by
                    apply integral_congr_ae
                    filter_upwards with s
                    simpa only [κ, Kernel.coe_mk, u, hQ v hvm, F, J, f] using hvκ (n, (x, s))
                  _ = ∫ sa, F sa ∂γ n x := (hγdis n x F hFm (C + P.β * B) hFB).symm
                  _ = a n + P.β * b (n + 1) := by
                    dsimp only [F]
                    rw [integral_add hiR (hiJ.const_mul _), integral_const_mul, hγR,
                      hγNext n x f hfm B (fun t => hvB _)]
              have heq : b 0 = ∑' n : ℕ, P.β ^ n * a n := by
                apply le_antisymm (htel a b B hbB hasa (fun n => (hrec n).le))
                have hn := htel (fun n => -a n) (fun n => -b n) B
                  (fun n => by simpa using hbB n)
                  (by simpa only [mul_neg] using hasa.neg)
                  (fun n => by rw [hrec n]; ring_nf; exact le_rfl)
                simp only [mul_neg, tsum_neg] at hn
                linarith
              have hcomm : (∑' n : ℕ, P.β ^ n * a n) = ∫ s, I P π s ∂initK x := by
                have hint (n : ℕ) : Integrable (fun s => P.β ^ n *
                    DiscountedDP.Stationary.stageReward P π s n) (initK x) :=
                  (Integrable.of_bound (hstageMeas π n).aestronglyMeasurable C
                    (by simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall (hreward π · n))).const_mul _
                have hsNorm : Summable (fun n : ℕ => ∫ s, ‖P.β ^ n *
                    DiscountedDP.Stationary.stageReward P π s n‖ ∂initK x) := by
                  apply Summable.of_norm_bounded hmajor
                  intro n
                  have ht := norm_integral_le_of_norm_le_const (μ := initK x)
                    (f := fun s => ‖P.β ^ n * DiscountedDP.Stationary.stageReward P π s n‖)
                    (C := P.β ^ n * C) (by
                      filter_upwards with s
                      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
                        abs_mul, abs_of_nonneg (pow_nonneg P.β_nonneg _)]
                      exact mul_le_mul_of_nonneg_left (hreward π s n) (pow_nonneg P.β_nonneg _))
                  simpa using ht
                simpa only [a, I, integral_const_mul] using integral_tsum_of_summable_integral_norm hint hsNorm
              rw [← hcomm, ← heq]
              letI := hH π 0
              change (∫ h, v (0, (x, h.2)) ∂(H π 0 ∘ₖ initK) x) = _
              rw [Kernel.integral_comp]
              · apply integral_congr_ae
                filter_upwards with s
                change (∫ h, v (0, (x, h.2)) ∂Measure.dirac ((fun i : Fin 0 => Fin.elim0 i), s)) = _
                rw [integral_dirac]
              · apply Integrable.of_bound (hvm.comp (by try dsimp only [Z, X, Hist]; fun_prop)).aestronglyMeasurable B
                exact Filter.Eventually.of_forall (fun h => hvB _)
            have hsninit (n : ℕ) (z : (Hist S A n × A) × S) :
                NegativeDP.Stationary.Hist.init (sn n z) = NegativeDP.Stationary.Hist.init z.1.1 := by
              cases n with
              | zero =>
                simp [sn, NegativeDP.Switching.Hist.snoc, NegativeDP.Stationary.Hist.init,
                  MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_last', Fin.snoc]
              | succ n =>
                simp [sn, NegativeDP.Switching.Hist.snoc, NegativeDP.Stationary.Hist.init,
                  MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_last', Fin.snoc_apply_zero]
            have hinit (ρ : Plan (S := S) (A := A)) (s : S) (n : ℕ) :
                ∀ᵐ h ∂DiscountedDP.Stationary.historyLaw P ρ s n,
                  NegativeDP.Stationary.Hist.init h = s := by
              induction n with
              | zero =>
                change ∀ᵐ h ∂Measure.dirac ((fun i : Fin 0 => Fin.elim0 i), s),
                  NegativeDP.Stationary.Hist.init h = s
                exact (ae_dirac_iff (measurableSet_eq_fun (NegativeDP.Stationary.Hist.measurable_init 0)
                  measurable_const)).mpr rfl
              | succ n ih =>
                have hi₁ := Measure.ae_compProd_of_ae_fst (ρ.κ n)
                  (measurableSet_eq_fun (NegativeDP.Stationary.Hist.measurable_init n) measurable_const) ih
                have hi₂ := Measure.ae_compProd_of_ae_fst (DiscountedDP.Stationary.nextKernel P n)
                  (measurableSet_eq_fun ((NegativeDP.Stationary.Hist.measurable_init n).comp measurable_fst)
                    measurable_const) hi₁
                change ∀ᵐ h ∂(DiscountedDP.Stationary.stageLaw P ρ s n).map (sn n),
                  NegativeDP.Stationary.Hist.init h = s
                rw [ae_map_iff (hsn n).aemeasurable
                  (measurableSet_eq_fun (NegativeDP.Stationary.Hist.measurable_init (n + 1)) measurable_const)]
                filter_upwards [hi₂] with z hz
                simpa only [hsninit, Function.comp_apply] using hz
            let mk (c : S → X) (hc : Measurable c) : Plan (S := S) (A := A) := {
              κ := fun n => Kernel.deterministic
                (fun h : Hist S A n => g (n, (c (NegativeDP.Stationary.Hist.init h), h.2)))
                (hgm.comp (measurable_const.prodMk
                  ((hc.comp (NegativeDP.Stationary.Hist.measurable_init n)).prodMk measurable_snd)))
              κ_markov := fun n => by infer_instance }
            have hpure (c : S → X) (hc : Measurable c) (s : S) :
                v (0, (c s, s)) ≤ I P (mk c hc) s := by
              let ρ := mk c hc
              let a : ℕ → ℝ := fun n => DiscountedDP.Stationary.stageReward P ρ s n
              let b : ℕ → ℝ := fun n => ∫ h, v (n, (c s, h.2))
                ∂DiscountedDP.Stationary.historyLaw P ρ s n
              have hbB (n : ℕ) : |b n| ≤ B := by
                letI := hhist ρ s n
                have ht := norm_integral_le_of_norm_le_const
                  (μ := DiscountedDP.Stationary.historyLaw P ρ s n)
                  (f := fun h => v (n, (c s, h.2))) (C := B)
                  (by simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall (fun h => hvB _))
                simpa [b] using ht
              have hrec (n : ℕ) : b n ≤ a n + P.β * b (n + 1) := by
                letI := hhist ρ s n
                let f : S → ℝ := fun t => v (n + 1, (c s, t))
                have hfm : Measurable f := hvm.comp (by try dsimp only [Z, X, Hist]; fun_prop)
                let J : S × A → ℝ := fun sa => ∫t, f t ∂P.q sa
                have hJm : Measurable J := hfm.stronglyMeasurable.integral_kernel.measurable
                have hJB (sa : S × A) : |J sa| ≤ B := by
                  have ht := norm_integral_le_of_norm_le_const (μ := P.q sa) (f := f) (C := B)
                    (by simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall (fun t => hvB _))
                  simpa using ht
                let act : Hist S A n → A :=
                  fun h => g (n, (c (NegativeDP.Stationary.Hist.init h), h.2))
                have hact : Measurable act := hgm.comp (measurable_const.prodMk
                  ((hc.comp (NegativeDP.Stationary.Hist.measurable_init n)).prodMk measurable_snd))
                let Fh : Hist S A n → ℝ := fun h => R (h.2, act h)
                let Jh : Hist S A n → ℝ := fun h => J (h.2, act h)
                have hiF : Integrable Fh (DiscountedDP.Stationary.historyLaw P ρ s n) :=
                  Integrable.of_bound (hRm.comp (measurable_snd.prodMk hact)).aestronglyMeasurable C
                    (by simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall (fun h => hRB _))
                have hiJ : Integrable Jh (DiscountedDP.Stationary.historyLaw P ρ s n) :=
                  Integrable.of_bound (hJm.comp (measurable_snd.prodMk hact)).aestronglyMeasurable B
                    (by simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall (fun h => hJB _))
                have hiV : Integrable (fun h : Hist S A n => v (n, (c s, h.2)))
                    (DiscountedDP.Stationary.historyLaw P ρ s n) :=
                  Integrable.of_bound (hvm.comp (by try dsimp only [Z, X, Hist]; fun_prop)).aestronglyMeasurable B
                    (by simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall (fun h => hvB _))
                have haeq : a n = ∫h, Fh h ∂DiscountedDP.Stationary.historyLaw P ρ s n := by
                  change (∫z, P.r (z.1.1.2, z.1.2, z.2) ∂DiscountedDP.Stationary.stageLaw P ρ s n) = _
                  rw [hstepInt ρ s n (fun z => P.r (z.1.1.2, z.1.2, z.2))
                    (P.r_measurable.comp (show Measurable (fun z : (Hist S A n × A) × S =>
                      (z.1.1.2, z.1.2, z.2)) by dsimp only [Hist]; fun_prop)) C (fun z => hC _)]
                  simp only [ρ, mk, Kernel.deterministic_apply, integral_dirac]
                  rfl
                have hbeq : b (n + 1) = ∫h, Jh h ∂DiscountedDP.Stationary.historyLaw P ρ s n := by
                  change (∫h, v (n + 1, (c s, h.2)) ∂DiscountedDP.Stationary.historyLaw P ρ s (n + 1)) = _
                  rw [hhistInt ρ s n (fun h : Hist S A (n + 1) => v (n + 1, (c s, h.2)))
                    (hvm.comp (show Measurable (fun h : Hist S A (n + 1) => (n + 1, (c s, h.2))) by
                      dsimp only [Z, X, Hist]; fun_prop)) B (fun h => hvB _)]
                  change (∫h, ∫a, ∫t, v (n + 1, (c s, t)) ∂P.q (h.2, a) ∂ρ.κ n h
                    ∂DiscountedDP.Stationary.historyLaw P ρ s n) = _
                  simp only [ρ, mk, Kernel.deterministic_apply, integral_dirac]
                  rfl
                calc
                  b n ≤ ∫h, Fh h + P.β * Jh h ∂DiscountedDP.Stationary.historyLaw P ρ s n := by
                    apply integral_mono_ae hiV (hiF.add (hiJ.const_mul _))
                    filter_upwards [hinit ρ s n] with h hh
                    change v (n, (c s, h.2)) ≤ Fh h + P.β * Jh h
                    dsimp only [Fh, Jh, act, J, f]
                    rw [hh]
                    exact hgV (n, (c s, h.2))
                  _ = a n + P.β * b (n + 1) := by
                    rw [integral_add hiF (hiJ.const_mul _), integral_const_mul, ← haeq, ← hbeq]
              have ht := htel a b B hbB (hsum ρ s) hrec
              have hb0 : b 0 = v (0, (c s, s)) := by
                change (∫h, v (0, (c s, h.2)) ∂Measure.dirac ((fun i : Fin 0 => Fin.elim0 i), s)) = _
                rw [integral_dirac]
              rw [hb0] at ht
              exact ht
            let τ := mk (fun s => (true, s)) (measurable_const.prodMk measurable_id)
            let σ := mk (fun _ : S => (false, s₀)) measurable_const
            refine ⟨τ, σ, ?_, ?_, ?_, ?_⟩
            · refine ⟨fun n ss => g (n, ((true, ss.1), ss.2)), ?_, ?_⟩
              · intro n
                exact hgm.comp (measurable_const.prodMk ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
              · intro n h
                rfl
            · let m : MarkovPlan S A := fun n => ⟨fun s => g (n, ((false, s₀), s)),
                hgm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))⟩
              exact ⟨m, rfl⟩
            · intro s
              have hs : I P π s = v (0, ((true, s), s)) := by
                simpa [initK] using hbase ((true, s))
              rw [hs]
              exact hpure (fun s => (true, s)) (measurable_const.prodMk measurable_id) s
            · have hs : (∫ s, I P π s ∂p) = ∫ s, v (0, ((false, s₀), s)) ∂p := by
                simpa [initK] using hbase ((false, s₀))
              rw [hs]
              apply integral_mono
              · apply Integrable.of_bound (hvm.comp (by try dsimp only [Z, X, Hist]; fun_prop)).aestronglyMeasurable B
                exact Filter.Eventually.of_forall (fun s => hvB _)
              · apply Integrable.of_bound (hIMeas σ).aestronglyMeasurable B
                exact Filter.Eventually.of_forall (fun s => hbound σ s)
              · intro s
                exact hpure (fun _ : S => (false, s₀)) measurable_const s
