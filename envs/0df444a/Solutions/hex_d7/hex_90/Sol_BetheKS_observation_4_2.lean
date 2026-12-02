-- Prove2me | solution 1 for BetheKS.observation_4_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:25:20.705216+00:00
-- url     : https://prove2.me/submissions/812dd55f-f7a8-4755-bff1-91d6dc1da02d

import Mathlib
import Definitions.hex_8d.hex_da.Def_BetheKS_GWTree

section
set_option autoImplicit false

namespace BetheKS.Dev.Obs

open MeasureTheory ProbabilityTheory

lemma measurable_eval (w : List ℕ) : Measurable (fun K : Offspring => K w) :=
  measurable_pi_apply w

lemma measurable_subtree (j : ℕ) : Measurable (fun K : Offspring => subtree K j) :=
  measurable_pi_lambda _ (fun w => measurable_pi_apply (w ++ [j]))

lemma iIndep_coord (d : ℝ) :
    iIndepFun (fun (w : List ℕ) (K : Offspring) => K w) (gwLaw d) := by
  unfold gwLaw
  exact iIndepFun_infinitePi (P := fun _ : List ℕ => poissonMeasure d.toNNReal)
    (X := fun _ x => x) (fun _ => measurable_id)

lemma law_subtree (d : ℝ) (j : ℕ) :
    (gwLaw d).map (fun K => subtree K j) = gwLaw d := by
  have hinj : Function.Injective (fun w : List ℕ => w ++ [j]) := fun a b h => by simpa using h
  have h := (iIndep_coord d).precomp hinj
  have h2 := (iIndepFun_iff_map_fun_eq_infinitePi_map (P := gwLaw d)
    (X := fun (w : List ℕ) (K : Offspring) => K (w ++ [j]))
    (fun w => measurable_pi_apply _)).1 h
  have h3 : (fun w : List ℕ => (gwLaw d).map (fun K : Offspring => K (w ++ [j])))
      = fun _ => poissonMeasure d.toNNReal := by
    funext w
    unfold gwLaw
    exact Measure.infinitePi_map_eval _ _
  rw [h3] at h2
  exact h2

lemma indep_root_subtree (d : ℝ) (j : ℕ) :
    IndepFun (fun K : Offspring => K []) (fun K => subtree K j) (gwLaw d) := by
  have hi := (iIndep_coord d)
  rw [iIndepFun_iff_iIndep] at hi
  have hdisj : Disjoint ({[]} : Set (List ℕ)) (Set.range (fun w : List ℕ => w ++ [j])) := by
    rw [Set.disjoint_left]
    rintro w rfl ⟨x, hx⟩
    simp at hx
  have h := indep_iSup_of_disjoint (fun i => (measurable_pi_apply (X := fun _ : List ℕ => ℕ) i).comap_le) hi hdisj
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h ?_) ?_
  · refine le_iSup₂_of_le [] rfl ?_
    exact le_rfl
  · show MeasurableSpace.comap (fun K : Offspring => subtree K j) MeasurableSpace.pi ≤ _
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun w => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂_of_le (w ++ [j]) ⟨w, rfl⟩ le_rfl

end BetheKS.Dev.Obs
end

section
set_option autoImplicit false

namespace BetheKS.Dev.Obs

open MeasureTheory Filter Topology

noncomputable def cD (t δ : ℝ) : ℝ := t / (t ^ 2 + δ)

lemma iter_bounds (t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) :
    ∀ M K, 0 ≤ treeGammaIter t δ M K ∧ treeGammaIter t δ M K ≤ cD t δ ∧
      treeGammaIter t δ M K ≤ treeGammaIter t δ (M + 1) K := by
  have hpos : 0 < t ^ 2 + δ := by positivity
  have htc : t * cD t δ ≤ 1 := by
    unfold cD
    have : t * (t / (t ^ 2 + δ)) = t ^ 2 / (t ^ 2 + δ) := by field_simp
    rw [this, div_le_one hpos]; linarith
  -- denominator lower bound
  have den : ∀ (K : Offspring) (f : ℕ → ℝ), (∀ j, 0 ≤ f j ∧ f j ≤ cD t δ) →
      t ^ 2 + δ ≤ t ^ 2 + (K [] : ℝ) + δ - t * ∑ j ∈ Finset.range (K []), f j := by
    intro K f hf
    have hs : ∑ j ∈ Finset.range (K []), f j ≤ (K [] : ℝ) * cD t δ := by
      have := Finset.sum_le_card_nsmul (Finset.range (K [])) f (cD t δ) (fun j _ => (hf j).2)
      simpa using this
    have : t * ∑ j ∈ Finset.range (K []), f j ≤ (K [] : ℝ) := by
      calc t * ∑ j ∈ Finset.range (K []), f j ≤ t * ((K [] : ℝ) * cD t δ) :=
            mul_le_mul_of_nonneg_left hs ht.le
        _ = (K [] : ℝ) * (t * cD t δ) := by ring
        _ ≤ (K [] : ℝ) * 1 := mul_le_mul_of_nonneg_left htc (by positivity)
        _ = _ := mul_one _
    linarith
  have hb : ∀ M K, 0 ≤ treeGammaIter t δ M K ∧ treeGammaIter t δ M K ≤ cD t δ := by
    intro M
    induction M with
    | zero => intro K; simp only [treeGammaIter]; exact ⟨le_rfl, by unfold cD; positivity⟩
    | succ M ih =>
      intro K
      have hD := den K (fun j => treeGammaIter t δ M (subtree K j)) (fun j => ih _)
      simp only [treeGammaIter]
      refine ⟨div_nonneg ht.le (by linarith), ?_⟩
      unfold cD
      exact div_le_div_of_nonneg_left ht.le hpos hD
  intro M
  induction M with
  | zero => intro K; exact ⟨(hb 0 K).1, (hb 0 K).2, by simpa [treeGammaIter] using (hb 1 K).1⟩
  | succ M ih =>
    intro K
    refine ⟨(hb _ K).1, (hb _ K).2, ?_⟩
    have hD' := den K (fun j => treeGammaIter t δ (M + 1) (subtree K j)) (fun j => hb _ _)
    have hsum : ∑ j ∈ Finset.range (K []), treeGammaIter t δ M (subtree K j) ≤
        ∑ j ∈ Finset.range (K []), treeGammaIter t δ (M + 1) (subtree K j) :=
      Finset.sum_le_sum (fun j _ => (ih (subtree K j)).2.2)
    show t / _ ≤ t / _
    apply div_le_div_of_nonneg_left ht.le (lt_of_lt_of_le hpos hD')
    have := mul_le_mul_of_nonneg_left hsum ht.le
    linarith

lemma treeGamma_eq_iSup (t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) (K : Offspring) :
    Tendsto (fun M => treeGammaIter t δ M K) atTop (𝓝 (treeGamma t δ K)) := by
  have hmono : Monotone (fun M => treeGammaIter t δ M K) :=
    monotone_nat_of_le_succ (fun M => (iter_bounds t δ ht hδ M K).2.2)
  have hbdd : BddAbove (Set.range fun M => treeGammaIter t δ M K) :=
    ⟨cD t δ, by rintro _ ⟨M, rfl⟩; exact (iter_bounds t δ ht hδ M K).2.1⟩
  have h := tendsto_atTop_ciSup hmono hbdd
  unfold treeGamma
  rw [h.limUnder_eq]; exact h

lemma treeGamma_bounds (t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) (K : Offspring) :
    0 ≤ treeGamma t δ K ∧ treeGamma t δ K ≤ cD t δ := by
  have h := treeGamma_eq_iSup t δ ht hδ K
  exact ⟨ge_of_tendsto' h (fun M => (iter_bounds t δ ht hδ M K).1),
    le_of_tendsto' h (fun M => (iter_bounds t δ ht hδ M K).2.1)⟩

lemma measurable_sum_range (g : ℕ → Offspring → ℝ) (hg : ∀ j, Measurable (g j)) :
    Measurable (fun K : Offspring => ∑ j ∈ Finset.range (K []), g j K) := by
  have : Measurable (fun p : Offspring × ℕ => ∑ j ∈ Finset.range p.2, g j p.1) :=
    measurable_from_prod_countable_left (fun n => by
      show Measurable fun x : Offspring => ∑ j ∈ Finset.range n, g j x
      exact Finset.measurable_sum _ (fun j _ => hg j))
  exact this.comp (measurable_id.prodMk (measurable_eval []))

lemma measurable_iter (t δ : ℝ) : ∀ M, Measurable (treeGammaIter t δ M) := by
  intro M
  induction M with
  | zero => exact measurable_const
  | succ M ih =>
    have hs := measurable_sum_range (fun j K => treeGammaIter t δ M (subtree K j))
      (fun j => (ih.comp (measurable_subtree j)))
    have hk : Measurable (fun K : Offspring => ((K [] : ℕ) : ℝ)) :=
      (measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (measurable_eval [])
    show Measurable (fun K : Offspring => t / (t ^ 2 + (K [] : ℝ) + δ -
      t * ∑ j ∈ Finset.range (K []), treeGammaIter t δ M (subtree K j)))
    exact measurable_const.div (((measurable_const.add hk).add measurable_const).sub
      (measurable_const.mul hs))

lemma measurable_treeGamma (t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) :
    Measurable (treeGamma t δ) :=
  measurable_of_tendsto_metrizable (fun M => measurable_iter t δ M)
    (tendsto_pi_nhds.2 (fun K => treeGamma_eq_iSup t δ ht hδ K))

end BetheKS.Dev.Obs
end

section
set_option autoImplicit false

namespace BetheKS.Dev.Obs

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

lemma poisson_second_moment_lt_top (r : ℝ≥0) :
    ∫⁻ k, ((k : ℝ≥0∞)) ^ 2 ∂(poissonMeasure r) < ∞ := by
  unfold poissonMeasure
  rw [lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac]
  have hle : ∀ n : ℕ, ENNReal.ofReal (Real.exp (-r) * r ^ n / (n.factorial)) * (n : ℝ≥0∞) ^ 2
      ≤ ENNReal.ofReal (Real.exp (-r) * (4 * (r:ℝ)) ^ n / (n.factorial)) := by
    intro n
    have h1 : ((n : ℝ≥0∞)) ^ 2 = ENNReal.ofReal ((n : ℝ) ^ 2) := by
      rw [ENNReal.ofReal_pow (by positivity)]; simp
    rw [h1, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h2 : ((n : ℝ)) ^ 2 ≤ 4 ^ n := by
      have : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
      calc (n : ℝ) ^ 2 ≤ (2 ^ n) ^ 2 := by gcongr
        _ = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have : (r : ℝ) ^ n * (n : ℝ) ^ 2 ≤ (4 * (r : ℝ)) ^ n := by
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hf]
    calc Real.exp (-r) * r ^ n * (n : ℝ) ^ 2 = Real.exp (-r) * (r ^ n * (n : ℝ) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
  calc ∑' n : ℕ, ENNReal.ofReal (Real.exp (-r) * r ^ n / (n.factorial)) * (n : ℝ≥0∞) ^ 2
      ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-r) * (4 * (r:ℝ)) ^ n / (n.factorial)) :=
        ENNReal.tsum_le_tsum hle
    _ = ENNReal.ofReal (∑' n : ℕ, Real.exp (-r) * (4 * (r:ℝ)) ^ n / (n.factorial)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)]
        have := (Real.summable_pow_div_factorial (4 * (r:ℝ))).mul_left (Real.exp (-r))
        simpa [mul_div_assoc] using this
    _ < ∞ := ENNReal.ofReal_lt_top

end BetheKS.Dev.Obs
end

section
set_option autoImplicit false

namespace BetheKS.Dev.Obs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

noncomputable def Lop (t δ : ℝ) (f : Offspring → ℂ) : Offspring → ℂ :=
  fun K => (treeGamma t δ K : ℂ) * ∑ j ∈ Finset.range (K []), f (subtree K j)

lemma sq_sum_le (k : ℕ) (a : ℕ → ℝ≥0∞) :
    (∑ j ∈ Finset.range k, a j) ^ 2 ≤ (k : ℝ≥0∞) * ∑ j ∈ Finset.range k, a j ^ 2 := by
  have := ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.range k) a (p := 2) (by norm_num)
  simpa [ENNReal.rpow_two, show ((2:ℝ) - 1) = 1 by norm_num] using this

lemma pointwise (t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) (f : Offspring → ℂ) (K : Offspring) :
    ‖Lop t δ f K‖ₑ ^ 2 ≤ ENNReal.ofReal (cD t δ) ^ 2 *
      ∑' j : ℕ, (if j < K [] then ((K [] : ℕ) : ℝ≥0∞) else 0) * ‖f (subtree K j)‖ₑ ^ 2 := by
  have hg := treeGamma_bounds t δ ht hδ K
  have h1 : ‖Lop t δ f K‖ₑ ≤ ENNReal.ofReal (cD t δ) * ∑ j ∈ Finset.range (K []), ‖f (subtree K j)‖ₑ := by
    unfold Lop
    rw [enorm_mul]
    gcongr
    · have hc : ‖((treeGamma t δ K : ℝ) : ℂ)‖ₑ = ‖treeGamma t δ K‖ₑ := by
        rw [enorm_eq_nnnorm, enorm_eq_nnnorm]; congr 1; exact NNReal.eq (by simp)
      rw [hc, Real.enorm_eq_ofReal hg.1]
      exact ENNReal.ofReal_le_ofReal hg.2
    · exact enorm_sum_le _ _
  calc ‖Lop t δ f K‖ₑ ^ 2 ≤ (ENNReal.ofReal (cD t δ) * ∑ j ∈ Finset.range (K []), ‖f (subtree K j)‖ₑ) ^ 2 := by gcongr
    _ = ENNReal.ofReal (cD t δ) ^ 2 * (∑ j ∈ Finset.range (K []), ‖f (subtree K j)‖ₑ) ^ 2 := by rw [mul_pow]
    _ ≤ ENNReal.ofReal (cD t δ) ^ 2 * ((K [] : ℝ≥0∞) * ∑ j ∈ Finset.range (K []), ‖f (subtree K j)‖ₑ ^ 2) := by
        gcongr; exact sq_sum_le _ _
    _ = ENNReal.ofReal (cD t δ) ^ 2 *
      ∑' j : ℕ, (if j < K [] then ((K [] : ℕ) : ℝ≥0∞) else 0) * ‖f (subtree K j)‖ₑ ^ 2 := by
        congr 1
        rw [tsum_eq_sum (s := Finset.range (K [])) (by
          intro j hj; simp at hj; simp [Nat.not_lt.mpr hj])]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp at hj; simp [hj]



noncomputable def uj (j : ℕ) (k : ℕ) : ℝ≥0∞ := if j < k then (k : ℝ≥0∞) else 0

lemma tsum_uj (k : ℕ) : ∑' j : ℕ, uj j k = (k : ℝ≥0∞) ^ 2 := by
  unfold uj
  rw [tsum_eq_sum (s := Finset.range k) (by intro j hj; simp at hj; simp [Nat.not_lt.mpr hj])]
  rw [Finset.sum_congr rfl (g := fun _ => (k : ℝ≥0∞)) (by intro j hj; simp at hj; simp [hj])]
  simp [sq]

lemma l2_bound (d t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) (f : Offspring → ℂ) (hf : Measurable f) :
    ∫⁻ K, ‖Lop t δ f K‖ₑ ^ 2 ∂(gwLaw d) ≤
      ENNReal.ofReal (cD t δ) ^ 2 * (∫⁻ K, ((K [] : ℕ) : ℝ≥0∞) ^ 2 ∂(gwLaw d)) *
        ∫⁻ K, ‖f K‖ₑ ^ 2 ∂(gwLaw d) := by
  have hF : ∀ j : ℕ, Measurable (fun K : Offspring => uj j (K []) * ‖f (subtree K j)‖ₑ ^ 2) := by
    intro j
    have h1 : Measurable (fun K : Offspring => uj j (K [])) :=
      (measurable_from_top (f := uj j)).comp (measurable_eval [])
    have h2 : Measurable (fun K : Offspring => ‖f (subtree K j)‖ₑ ^ 2) :=
      (hf.enorm.pow_const 2).comp (measurable_subtree j)
    exact h1.mul h2
  have hind : ∀ j : ℕ, ∫⁻ K, uj j (K []) * ‖f (subtree K j)‖ₑ ^ 2 ∂(gwLaw d) =
      (∫⁻ K, uj j (K []) ∂(gwLaw d)) * ∫⁻ K, ‖f K‖ₑ ^ 2 ∂(gwLaw d) := by
    intro j
    have hi := (indep_root_subtree d j).comp (measurable_from_top (f := uj j))
      (hf.enorm.pow_const 2)
    have := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      ((measurable_from_top (f := uj j)).comp (measurable_eval []))
      ((hf.enorm.pow_const 2).comp (measurable_subtree j)) hi
    simp only [Pi.mul_apply, Function.comp] at this
    rw [this]
    congr 1
    have := lintegral_map (μ := gwLaw d) (f := fun K : Offspring => ‖f K‖ₑ ^ 2)
      (hf.enorm.pow_const 2) (measurable_subtree j)
    rw [law_subtree] at this
    rw [← this]
  calc ∫⁻ K, ‖Lop t δ f K‖ₑ ^ 2 ∂(gwLaw d)
      ≤ ∫⁻ K, ENNReal.ofReal (cD t δ) ^ 2 * ∑' j : ℕ, uj j (K []) * ‖f (subtree K j)‖ₑ ^ 2 ∂(gwLaw d) :=
        lintegral_mono (fun K => pointwise t δ ht hδ f K)
    _ = ENNReal.ofReal (cD t δ) ^ 2 * ∑' j : ℕ, ∫⁻ K, uj j (K []) * ‖f (subtree K j)‖ₑ ^ 2 ∂(gwLaw d) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_tsum (fun j => (hF j).aemeasurable)]
    _ = ENNReal.ofReal (cD t δ) ^ 2 * ((∑' j : ℕ, ∫⁻ K, uj j (K []) ∂(gwLaw d)) *
          ∫⁻ K, ‖f K‖ₑ ^ 2 ∂(gwLaw d)) := by
        simp only [hind]
        rw [ENNReal.tsum_mul_right]
    _ = _ := by
        have h2 := lintegral_tsum (μ := gwLaw d) (f := fun j K => uj j (K []))
          (fun j => ((measurable_from_top (f := uj j)).comp (measurable_eval [])).aemeasurable)
        rw [← h2]
        simp only [tsum_uj]
        ring

end BetheKS.Dev.Obs
end

section
set_option autoImplicit false

namespace BetheKS.Dev.Obs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

lemma subtree_qmp (d : ℝ) (j : ℕ) :
    Measure.QuasiMeasurePreserving (fun K : Offspring => subtree K j) (gwLaw d) (gwLaw d) :=
  ⟨measurable_subtree j, by rw [law_subtree]⟩

lemma Lop_congr (d t δ : ℝ) {f g : Offspring → ℂ} (h : f =ᵐ[gwLaw d] g) :
    Lop t δ f =ᵐ[gwLaw d] Lop t δ g := by
  have h1 : ∀ j : ℕ, ∀ᵐ K ∂(gwLaw d), f (subtree K j) = g (subtree K j) :=
    fun j => (subtree_qmp d j).ae_eq_comp h
  have h2 := ae_all_iff.2 h1
  filter_upwards [h2] with K hK
  simp only [Lop]
  rw [Finset.sum_congr rfl (fun j _ => hK j)]

lemma measurable_sum_range_c (g : ℕ → Offspring → ℂ) (hg : ∀ j, Measurable (g j)) :
    Measurable (fun K : Offspring => ∑ j ∈ Finset.range (K []), g j K) := by
  have : Measurable (fun p : Offspring × ℕ => ∑ j ∈ Finset.range p.2, g j p.1) :=
    measurable_from_prod_countable_left (fun n => by
      show Measurable fun x : Offspring => ∑ j ∈ Finset.range n, g j x
      exact Finset.measurable_sum _ (fun j _ => hg j))
  exact this.comp (measurable_id.prodMk (measurable_eval []))

lemma Lop_measurable (t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) (g : Offspring → ℂ) (hg : Measurable g) :
    Measurable (Lop t δ g) := by
  unfold Lop
  exact (Complex.measurable_ofReal.comp (measurable_treeGamma t δ ht hδ)).mul
    (measurable_sum_range_c (fun j K => g (subtree K j)) (fun j => hg.comp (measurable_subtree j)))

lemma Lop_aesm (d t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) (g : Offspring → ℂ)
    (hg : AEStronglyMeasurable g (gwLaw d)) : AEStronglyMeasurable (Lop t δ g) (gwLaw d) := by
  have hm : Measurable (hg.mk g) := hg.stronglyMeasurable_mk.measurable
  exact ((Lop_measurable t δ ht hδ _ hm).aestronglyMeasurable).congr (Lop_congr d t δ hg.ae_eq_mk).symm

noncomputable def mom (d : ℝ) : ℝ≥0∞ := ∫⁻ K, ((K [] : ℕ) : ℝ≥0∞) ^ 2 ∂(gwLaw d)

lemma mom_lt_top (d : ℝ) : mom d < ∞ := by
  unfold mom
  have h := lintegral_map (μ := gwLaw d) (f := fun k : ℕ => ((k : ℕ) : ℝ≥0∞) ^ 2)
    (measurable_from_top) (measurable_eval (List.nil : List ℕ))
  have hl : (gwLaw d).map (fun K : Offspring => K []) = poissonMeasure d.toNNReal := by
    unfold gwLaw; exact Measure.infinitePi_map_eval _ _
  rw [hl] at h
  rw [← h]
  exact poisson_second_moment_lt_top _

end BetheKS.Dev.Obs
end

section
set_option autoImplicit false

namespace BetheKS.Dev.Obs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

noncomputable def Cc (d t δ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (cD t δ) ^ 2 * mom d

lemma Cc_lt_top (d t δ : ℝ) : Cc d t δ < ∞ :=
  ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (mom_lt_top d)

lemma eLpNorm_two (h : Offspring → ℂ) (d : ℝ) :
    eLpNorm h 2 (gwLaw d) = (∫⁻ K, ‖h K‖ₑ ^ 2 ∂(gwLaw d)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  simp [ENNReal.rpow_two]

lemma lint_bound (d t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) (g : Offspring → ℂ)
    (hg : AEStronglyMeasurable g (gwLaw d)) :
    ∫⁻ K, ‖Lop t δ g K‖ₑ ^ 2 ∂(gwLaw d) ≤ Cc d t δ * ∫⁻ K, ‖g K‖ₑ ^ 2 ∂(gwLaw d) := by
  have hm : Measurable (hg.mk g) := hg.stronglyMeasurable_mk.measurable
  have h1 : ∫⁻ K, ‖Lop t δ g K‖ₑ ^ 2 ∂(gwLaw d) = ∫⁻ K, ‖Lop t δ (hg.mk g) K‖ₑ ^ 2 ∂(gwLaw d) :=
    lintegral_congr_ae (by
      filter_upwards [Lop_congr d t δ hg.ae_eq_mk] with K hK using by rw [hK])
  have h2 : ∫⁻ K, ‖g K‖ₑ ^ 2 ∂(gwLaw d) = ∫⁻ K, ‖hg.mk g K‖ₑ ^ 2 ∂(gwLaw d) :=
    lintegral_congr_ae (by filter_upwards [hg.ae_eq_mk] with K hK using by rw [hK])
  rw [h1, h2]
  have := l2_bound d t δ ht hδ _ hm
  unfold Cc mom
  exact this

lemma eLpNorm_Lop_le (d t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) (g : Offspring → ℂ)
    (hg : AEStronglyMeasurable g (gwLaw d)) :
    eLpNorm (Lop t δ g) 2 (gwLaw d) ≤ (Cc d t δ) ^ (1 / 2 : ℝ) * eLpNorm g 2 (gwLaw d) := by
  rw [eLpNorm_two, eLpNorm_two, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact ENNReal.rpow_le_rpow (lint_bound d t δ ht hδ g hg) (by norm_num)

lemma memLp_Lop (d t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) (f : Lp ℂ 2 (gwLaw d)) :
    MemLp (Lop t δ f) 2 (gwLaw d) := by
  refine ⟨Lop_aesm d t δ ht hδ _ (Lp.aestronglyMeasurable f), ?_⟩
  refine lt_of_le_of_lt (eLpNorm_Lop_le d t δ ht hδ _ (Lp.aestronglyMeasurable f)) ?_
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (Cc_lt_top d t δ).ne)
    (Lp.memLp f).eLpNorm_lt_top

noncomputable def Lmap (d t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) (f : Lp ℂ 2 (gwLaw d)) :
    Lp ℂ 2 (gwLaw d) := (memLp_Lop d t δ ht hδ f).toLp (Lop t δ f)

lemma Lmap_add (d t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) (f g : Lp ℂ 2 (gwLaw d)) :
    Lmap d t δ ht hδ (f + g) = Lmap d t δ ht hδ f + Lmap d t δ ht hδ g := by
  apply Lp.ext
  have h1 := Lp.coeFn_add (Lmap d t δ ht hδ f) (Lmap d t δ ht hδ g)
  have h2 : ⇑(Lmap d t δ ht hδ (f + g)) =ᵐ[gwLaw d] Lop t δ ⇑(f + g) :=
    MemLp.coeFn_toLp (memLp_Lop d t δ ht hδ (f + g))
  have h3 : ⇑(Lmap d t δ ht hδ f) =ᵐ[gwLaw d] Lop t δ ⇑f :=
    MemLp.coeFn_toLp (memLp_Lop d t δ ht hδ f)
  have h4 : ⇑(Lmap d t δ ht hδ g) =ᵐ[gwLaw d] Lop t δ ⇑g :=
    MemLp.coeFn_toLp (memLp_Lop d t δ ht hδ g)
  have h5 := Lop_congr d t δ (Lp.coeFn_add f g)
  filter_upwards [h1, h2, h3, h4, h5] with K a b c e g'
  show (Lmap d t δ ht hδ (f + g)) K = (Lmap d t δ ht hδ f + Lmap d t δ ht hδ g) K
  rw [a, b, g']
  simp only [Pi.add_apply]
  rw [c, e]
  simp [Lop, Finset.sum_add_distrib, mul_add]

lemma Lmap_smul (d t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) (c : ℂ) (f : Lp ℂ 2 (gwLaw d)) :
    Lmap d t δ ht hδ (c • f) = c • Lmap d t δ ht hδ f := by
  apply Lp.ext
  have h1 := Lp.coeFn_smul c (Lmap d t δ ht hδ f)
  have h2 : ⇑(Lmap d t δ ht hδ (c • f)) =ᵐ[gwLaw d] Lop t δ ⇑(c • f) :=
    MemLp.coeFn_toLp (memLp_Lop d t δ ht hδ (c • f))
  have h3 : ⇑(Lmap d t δ ht hδ f) =ᵐ[gwLaw d] Lop t δ ⇑f :=
    MemLp.coeFn_toLp (memLp_Lop d t δ ht hδ f)
  have h5 := Lop_congr d t δ (Lp.coeFn_smul c f)
  filter_upwards [h1, h2, h3, h5] with K a b e g'
  show (Lmap d t δ ht hδ (c • f)) K = (c • Lmap d t δ ht hδ f) K
  rw [a, b, g']
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [e]
  simp [Lop, Finset.mul_sum, mul_left_comm]

lemma Lmap_bound (d t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) (f : Lp ℂ 2 (gwLaw d)) :
    ‖Lmap d t δ ht hδ f‖ ≤ ((Cc d t δ) ^ (1 / 2 : ℝ)).toReal * ‖f‖ := by
  unfold Lmap
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (Cc_lt_top d t δ).ne) (Lp.memLp f).eLpNorm_lt_top.ne)
    (eLpNorm_Lop_le d t δ ht hδ _ (Lp.aestronglyMeasurable f))

theorem observation (d t δ : ℝ) (hd : 1 < d) (ht : Real.sqrt d ≤ t) (hδ : 0 < δ) :
    ∃ T : Lp ℂ 2 (gwLaw d) →L[ℂ] Lp ℂ 2 (gwLaw d), ∀ f : Lp ℂ 2 (gwLaw d),
      (T f : Offspring → ℂ) =ᵐ[gwLaw d]
        (fun K => (treeGamma t δ K : ℂ) * ∑ j ∈ Finset.range (K []), (f : Offspring → ℂ) (subtree K j)) := by
  have ht0 : 0 < t := lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith)) ht
  let L : Lp ℂ 2 (gwLaw d) →ₗ[ℂ] Lp ℂ 2 (gwLaw d) :=
    { toFun := Lmap d t δ ht0 hδ
      map_add' := Lmap_add d t δ ht0 hδ
      map_smul' := Lmap_smul d t δ ht0 hδ }
  refine ⟨L.mkContinuous _ (Lmap_bound d t δ ht0 hδ), fun f => ?_⟩
  exact MemLp.coeFn_toLp (memLp_Lop d t δ ht0 hδ f)

end BetheKS.Dev.Obs
end

section
set_option autoImplicit false

open MeasureTheory

namespace BetheKS

theorem chk_observation_4_2 (d t δ : ℝ) (hd : 1 < d) (ht : Real.sqrt d ≤ t) (hδ : 0 < δ) :
    ∃ T : Lp ℂ 2 (gwLaw d) →L[ℂ] Lp ℂ 2 (gwLaw d), ∀ f : Lp ℂ 2 (gwLaw d),
      (T f : Offspring → ℂ) =ᵐ[gwLaw d]
        (fun K => (treeGamma t δ K : ℂ) * ∑ j ∈ Finset.range (K []), (f : Offspring → ℂ) (subtree K j)) :=
  Dev.Obs.observation d t δ hd ht hδ

end BetheKS
end

theorem solution : type_of% @BetheKS.chk_observation_4_2 := @BetheKS.chk_observation_4_2
