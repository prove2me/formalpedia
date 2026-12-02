-- Prove2me | solution 1 for BetheKS.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:41:07.038744+00:00
-- url     : https://prove2.me/submissions/a124c7e4-1f15-4509-ae89-a9bf0b2aedac

import Mathlib
import Definitions.hex_8d.hex_da.Def_BetheKS_GWTree
import Definitions.hex_52.hex_e6.Def_BetheKS_cavityIter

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

end BetheKS.Dev.Obs
end

section
set_option autoImplicit false

namespace BetheKS.Dev.Var

open MeasureTheory ProbabilityTheory
open BetheKS.Dev.Obs
open scoped ENNReal NNReal

end BetheKS.Dev.Var
end

section
set_option autoImplicit false

namespace BetheKS.Dev.Var

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

lemma hasSum_mean (r : ℝ≥0) :
    HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / (n.factorial) * (n : ℝ)) (r : ℝ) := by
  have h0 := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (r : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at h0
  -- shift: n / n! = 1/(n-1)!
  have h1 : HasSum (fun n : ℕ => (r : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ))
      ((r : ℝ) * Real.exp r) := by
    have := h0.mul_left (r : ℝ)
    have e : (fun n : ℕ => (r : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ))
        = fun n : ℕ => (r : ℝ) * ((r : ℝ) ^ n / (n.factorial : ℝ)) := by
      funext n
      rw [Nat.factorial_succ]
      push_cast
      have : ((n.factorial : ℝ)) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      field_simp
      ring
    rw [e]; exact this
  have h2 : HasSum (fun n : ℕ => (r : ℝ) ^ n / (n.factorial : ℝ) * (n : ℝ)) ((r : ℝ) * Real.exp r) := by
    rw [← hasSum_nat_add_iff' 1]; simpa using h1
  have h3 := h2.mul_left (Real.exp (-r))
  have h4 : Real.exp (-r) * ((r : ℝ) * Real.exp r) = r := by
    rw [mul_left_comm, ← Real.exp_add]; simp
  rw [h4] at h3
  have e : (fun n : ℕ => Real.exp (-r) * ((r : ℝ) ^ n / (n.factorial : ℝ) * (n : ℝ)))
      = fun n : ℕ => Real.exp (-r) * (r : ℝ) ^ n / (n.factorial : ℝ) * (n : ℝ) := by
    funext n; ring
  rw [e] at h3; exact h3

lemma poisson_mean (r : ℝ≥0) : ∫⁻ k, (k : ℝ≥0∞) ∂(poissonMeasure r) = r := by
  unfold poissonMeasure
  rw [lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac]
  have : ∀ n : ℕ, ENNReal.ofReal (Real.exp (-r) * r ^ n / (n.factorial)) * (n : ℝ≥0∞)
      = ENNReal.ofReal (Real.exp (-r) * r ^ n / (n.factorial) * (n : ℝ)) := by
    intro n
    rw [ENNReal.ofReal_mul (by positivity)]; simp
  simp only [smul_eq_mul]
  rw [tsum_congr this]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hasSum_mean r).summable,
    (hasSum_mean r).tsum_eq]
  simp

end BetheKS.Dev.Var
end

section
set_option autoImplicit false

namespace BetheKS.Dev.Var

open MeasureTheory ProbabilityTheory
open BetheKS.Dev.Obs
open scoped ENNReal NNReal

end BetheKS.Dev.Var
end

section
set_option autoImplicit false

namespace BetheKS.Dev.Var

open MeasureTheory ProbabilityTheory Filter
open BetheKS.Dev.Obs
open scoped ENNReal NNReal

lemma lintegral_root (d : ℝ) : ∫⁻ K, ((K [] : ℕ) : ℝ≥0∞) ∂(gwLaw d) = (d.toNNReal : ℝ≥0∞) := by
  have h := lintegral_map (μ := gwLaw d) (f := fun k : ℕ => (k : ℝ≥0∞))
    (measurable_from_top) (measurable_eval (List.nil : List ℕ))
  have hl : (gwLaw d).map (fun K : Offspring => K []) = poissonMeasure d.toNNReal := by
    unfold gwLaw; exact Measure.infinitePi_map_eval _ _
  rw [hl, poisson_mean] at h
  exact h.symm

end BetheKS.Dev.Var
end

section
set_option autoImplicit false

namespace BetheKS.Dev.A3

open MeasureTheory ProbabilityTheory
open BetheKS.Dev.Obs BetheKS.Dev.Var
open scoped ENNReal NNReal

noncomputable def ind (j : ℕ) (k : ℕ) : ℝ≥0∞ := if j < k then 1 else 0

lemma tsum_ind (k : ℕ) : ∑' j : ℕ, ind j k = (k : ℝ≥0∞) := by
  unfold ind
  rw [tsum_eq_sum (s := Finset.range k) (by intro j hj; simp at hj; simp [Nat.not_lt.mpr hj])]
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) (by intro j hj; simp at hj; simp [hj])]
  simp

/-- Wald's identity for the Poisson Galton–Watson tree. -/
lemma wald (d : ℝ) (hd : 0 ≤ d) (F : Offspring → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ K, ∑ j ∈ Finset.range (K []), F (subtree K j) ∂(gwLaw d) =
      ENNReal.ofReal d * ∫⁻ K, F K ∂(gwLaw d) := by
  have hpt : ∀ K : Offspring, ∑ j ∈ Finset.range (K []), F (subtree K j) =
      ∑' j : ℕ, ind j (K []) * F (subtree K j) := by
    intro K
    unfold ind
    rw [tsum_eq_sum (s := Finset.range (K [])) (by intro j hj; simp at hj; simp [Nat.not_lt.mpr hj])]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp at hj; simp [hj]
  have hm : ∀ j : ℕ, Measurable (fun K : Offspring => ind j (K []) * F (subtree K j)) := fun j =>
    ((measurable_from_top (f := ind j)).comp (measurable_eval [])).mul (hF.comp (measurable_subtree j))
  have hind : ∀ j : ℕ, ∫⁻ K, ind j (K []) * F (subtree K j) ∂(gwLaw d) =
      (∫⁻ K, ind j (K []) ∂(gwLaw d)) * ∫⁻ K, F K ∂(gwLaw d) := by
    intro j
    have hi := (indep_root_subtree d j).comp (measurable_from_top (f := ind j)) hF
    have := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      ((measurable_from_top (f := ind j)).comp (measurable_eval []))
      (hF.comp (measurable_subtree j)) hi
    simp only [Pi.mul_apply, Function.comp] at this
    rw [this]
    congr 1
    have := lintegral_map (μ := gwLaw d) (f := F) hF (measurable_subtree j)
    rw [law_subtree] at this
    rw [← this]
  simp only [hpt]
  rw [lintegral_tsum (fun j => (hm j).aemeasurable)]
  simp only [hind]
  rw [ENNReal.tsum_mul_right]
  congr 1
  have h2 := lintegral_tsum (μ := gwLaw d) (f := fun j K => ind j (K []))
    (fun j => ((measurable_from_top (f := ind j)).comp (measurable_eval [])).aemeasurable)
  rw [← h2]
  simp only [tsum_ind]
  rw [lintegral_root]; rfl

end BetheKS.Dev.A3
end

section
set_option autoImplicit false

namespace BetheKS.Dev.A3

open MeasureTheory ProbabilityTheory Filter Topology
open BetheKS.Dev.Obs BetheKS.Dev.Var
open scoped ENNReal NNReal

lemma den_ge' (t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) (k : ℕ) (f : ℕ → ℝ)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ cD t δ) :
    t ^ 2 + δ ≤ t ^ 2 + (k : ℝ) + δ - t * ∑ j ∈ Finset.range k, f j := by
  have hpos : 0 < t ^ 2 + δ := by positivity
  have htc : t * cD t δ ≤ 1 := by
    unfold cD
    have : t * (t / (t ^ 2 + δ)) = t ^ 2 / (t ^ 2 + δ) := by field_simp
    rw [this, div_le_one hpos]; linarith
  have hs : ∑ j ∈ Finset.range k, f j ≤ (k : ℝ) * cD t δ := by
    have := Finset.sum_le_card_nsmul (Finset.range k) f (cD t δ) (fun j _ => (hf j).2)
    simpa using this
  have : t * ∑ j ∈ Finset.range k, f j ≤ (k : ℝ) := by
    calc t * ∑ j ∈ Finset.range k, f j ≤ t * ((k : ℝ) * cD t δ) :=
          mul_le_mul_of_nonneg_left hs ht.le
      _ = (k : ℝ) * (t * cD t δ) := by ring
      _ ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left htc (by positivity)
      _ = _ := mul_one _
  linarith

/-- the deterministic one-step estimate -/
lemma step_real (t δ₁ δ₂ : ℝ) (ht : 0 < t) (h1 : 0 < δ₁) (h2 : 0 < δ₂) (k : ℕ) (f₁ f₂ : ℕ → ℝ)
    (hf₁ : ∀ j, 0 ≤ f₁ j ∧ f₁ j ≤ cD t δ₁) (hf₂ : ∀ j, 0 ≤ f₂ j ∧ f₂ j ≤ cD t δ₂) :
    |t / (t ^ 2 + (k : ℝ) + δ₁ - t * ∑ j ∈ Finset.range k, f₁ j) -
        t / (t ^ 2 + (k : ℝ) + δ₂ - t * ∑ j ∈ Finset.range k, f₂ j)| ≤
      t / ((t ^ 2 + δ₁) * (t ^ 2 + δ₂)) * |δ₁ - δ₂| +
        t ^ 2 / ((t ^ 2 + δ₁) * (t ^ 2 + δ₂)) * ∑ j ∈ Finset.range k, |f₁ j - f₂ j| := by
  have hD1 := den_ge' t δ₁ ht h1 k f₁ hf₁
  have hD2 := den_ge' t δ₂ ht h2 k f₂ hf₂
  set D1 := t ^ 2 + (k : ℝ) + δ₁ - t * ∑ j ∈ Finset.range k, f₁ j with hD1d
  set D2 := t ^ 2 + (k : ℝ) + δ₂ - t * ∑ j ∈ Finset.range k, f₂ j with hD2d
  have p1 : 0 < t ^ 2 + δ₁ := by positivity
  have p2 : 0 < t ^ 2 + δ₂ := by positivity
  have hD1p : 0 < D1 := lt_of_lt_of_le p1 hD1
  have hD2p : 0 < D2 := lt_of_lt_of_le p2 hD2
  have e : t / D1 - t / D2 = t * (D2 - D1) / (D1 * D2) := by field_simp
  rw [e, abs_div, abs_mul, abs_of_pos ht, abs_of_pos (mul_pos hD1p hD2p)]
  have hnum : |D2 - D1| ≤ |δ₁ - δ₂| + t * ∑ j ∈ Finset.range k, |f₁ j - f₂ j| := by
    have : D2 - D1 = (δ₂ - δ₁) + t * ∑ j ∈ Finset.range k, (f₁ j - f₂ j) := by
      rw [hD1d, hD2d, Finset.sum_sub_distrib]; ring
    rw [this]
    calc |(δ₂ - δ₁) + t * ∑ j ∈ Finset.range k, (f₁ j - f₂ j)|
        ≤ |δ₂ - δ₁| + |t * ∑ j ∈ Finset.range k, (f₁ j - f₂ j)| := abs_add_le _ _
      _ ≤ |δ₁ - δ₂| + t * ∑ j ∈ Finset.range k, |f₁ j - f₂ j| := by
          rw [abs_sub_comm δ₂ δ₁, abs_mul, abs_of_pos ht]
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
  have hden : (t ^ 2 + δ₁) * (t ^ 2 + δ₂) ≤ D1 * D2 := by
    exact mul_le_mul hD1 hD2 p2.le hD1p.le
  calc t * |D2 - D1| / (D1 * D2) ≤ t * |D2 - D1| / ((t ^ 2 + δ₁) * (t ^ 2 + δ₂)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ ≤ t * (|δ₁ - δ₂| + t * ∑ j ∈ Finset.range k, |f₁ j - f₂ j|) / ((t ^ 2 + δ₁) * (t ^ 2 + δ₂)) := by
        gcongr
    _ = _ := by field_simp

end BetheKS.Dev.A3
end

section
set_option autoImplicit false

namespace BetheKS.Dev.A3

open MeasureTheory ProbabilityTheory Filter Topology
open BetheKS.Dev.Obs BetheKS.Dev.Var
open scoped ENNReal NNReal

def IsSol (d t δ : ℝ) (G : Offspring → ℝ) : Prop :=
  Measurable G ∧ (∀ K, G K ∈ Set.Icc 0 (cD t δ)) ∧
    ∀ᵐ K ∂gwLaw d, G K = t / (t ^ 2 + (K [] : ℝ) + δ - t * ∑ j ∈ Finset.range (K []), G (subtree K j))

noncomputable def Eq' (d : ℝ) (G₁ G₂ : Offspring → ℝ) : ℝ≥0∞ :=
  ∫⁻ K, ENNReal.ofReal |G₁ K - G₂ K| ∂(gwLaw d)

lemma contr (d t δ₁ δ₂ : ℝ) (hd : 0 ≤ d) (ht : 0 < t) (h1 : 0 < δ₁) (h2 : 0 < δ₂)
    (G₁ G₂ : Offspring → ℝ) (s₁ : IsSol d t δ₁ G₁) (s₂ : IsSol d t δ₂ G₂) :
    Eq' d G₁ G₂ ≤ ENNReal.ofReal (t / ((t ^ 2 + δ₁) * (t ^ 2 + δ₂)) * |δ₁ - δ₂|) +
      ENNReal.ofReal (t ^ 2 / ((t ^ 2 + δ₁) * (t ^ 2 + δ₂)) * d) * Eq' d G₁ G₂ := by
  set a := t ^ 2 / ((t ^ 2 + δ₁) * (t ^ 2 + δ₂)) with ha
  set b := t / ((t ^ 2 + δ₁) * (t ^ 2 + δ₂)) with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hmeas : Measurable (fun K => ENNReal.ofReal |G₁ K - G₂ K|) :=
    ENNReal.measurable_ofReal.comp ((s₁.1.sub s₂.1).abs)
  have hae : ∀ᵐ K ∂(gwLaw d), ENNReal.ofReal |G₁ K - G₂ K| ≤
      ENNReal.ofReal (b * |δ₁ - δ₂|) +
        ENNReal.ofReal a * ∑ j ∈ Finset.range (K []), ENNReal.ofReal |G₁ (subtree K j) - G₂ (subtree K j)| := by
    filter_upwards [s₁.2.2, s₂.2.2] with K e1 e2
    have hs := step_real t δ₁ δ₂ ht h1 h2 (K []) (fun j => G₁ (subtree K j)) (fun j => G₂ (subtree K j))
      (fun j => s₁.2.1 _) (fun j => s₂.2.1 _)
    rw [← e1, ← e2] at hs
    calc ENNReal.ofReal |G₁ K - G₂ K| ≤ ENNReal.ofReal (b * |δ₁ - δ₂| +
        a * ∑ j ∈ Finset.range (K []), |G₁ (subtree K j) - G₂ (subtree K j)|) := ENNReal.ofReal_le_ofReal hs
      _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul ha0,
          ENNReal.ofReal_sum_of_nonneg (fun j _ => abs_nonneg _)]
  unfold Eq'
  calc ∫⁻ K, ENNReal.ofReal |G₁ K - G₂ K| ∂(gwLaw d)
      ≤ ∫⁻ K, (ENNReal.ofReal (b * |δ₁ - δ₂|) +
        ENNReal.ofReal a * ∑ j ∈ Finset.range (K []), ENNReal.ofReal |G₁ (subtree K j) - G₂ (subtree K j)|) ∂(gwLaw d) :=
        lintegral_mono_ae hae
    _ = ENNReal.ofReal (b * |δ₁ - δ₂|) + ENNReal.ofReal a * ∫⁻ K, ∑ j ∈ Finset.range (K []),
          ENNReal.ofReal |G₁ (subtree K j) - G₂ (subtree K j)| ∂(gwLaw d) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = _ := by
        rw [wald d hd _ hmeas, ENNReal.ofReal_mul ha0]
        ring

end BetheKS.Dev.A3
end

section
set_option autoImplicit false

namespace BetheKS.Dev.A3

open MeasureTheory ProbabilityTheory Filter Topology
open BetheKS.Dev.Obs BetheKS.Dev.Var
open scoped ENNReal NNReal

lemma treeGamma_fixed (t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) (K : Offspring) :
    treeGamma t δ K = t / (t ^ 2 + (K [] : ℝ) + δ - t * ∑ j ∈ Finset.range (K []), treeGamma t δ (subtree K j)) := by
  have hT : Tendsto (fun M => treeGammaIter t δ (M + 1) K) atTop (𝓝 (treeGamma t δ K)) :=
    (treeGamma_eq_iSup t δ ht hδ K).comp (tendsto_add_atTop_nat 1)
  have hS : Tendsto (fun M => ∑ j ∈ Finset.range (K []), treeGammaIter t δ M (subtree K j)) atTop
      (𝓝 (∑ j ∈ Finset.range (K []), treeGamma t δ (subtree K j))) :=
    tendsto_finset_sum _ (fun j _ => treeGamma_eq_iSup t δ ht hδ (subtree K j))
  have hD : (t ^ 2 + (K [] : ℝ) + δ - t * ∑ j ∈ Finset.range (K []), treeGamma t δ (subtree K j)) ≠ 0 := by
    have := den_ge' t δ ht hδ (K []) (fun j => treeGamma t δ (subtree K j))
      (fun j => treeGamma_bounds t δ ht hδ _)
    have : 0 < t ^ 2 + δ := by positivity
    linarith
  have hlim : Tendsto (fun M => treeGammaIter t δ (M + 1) K) atTop
      (𝓝 (t / (t ^ 2 + (K [] : ℝ) + δ - t * ∑ j ∈ Finset.range (K []), treeGamma t δ (subtree K j)))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub (tendsto_const_nhds.mul hS)) hD
  exact tendsto_nhds_unique hT hlim

lemma treeGamma_isSol (d t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) : IsSol d t δ (treeGamma t δ) :=
  ⟨measurable_treeGamma t δ ht hδ, fun K => ⟨(treeGamma_bounds t δ ht hδ K).1, (treeGamma_bounds t δ ht hδ K).2⟩,
    Filter.Eventually.of_forall (treeGamma_fixed t δ ht hδ)⟩

lemma toReal_bound (E : ℝ≥0∞) (hE : E ≠ ⊤) (β l : ℝ) (hβ : 0 ≤ β) (hl0 : 0 ≤ l) (hl : l < 1)
    (h : E ≤ ENNReal.ofReal β + ENNReal.ofReal l * E) : E.toReal ≤ β / (1 - l) := by
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE⟩) h
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ, ENNReal.toReal_ofReal hl0] at h1
  rw [le_div_iff₀ (by linarith)]
  nlinarith

lemma Eq'_ne_top (d t δ₁ δ₂ : ℝ) (G₁ G₂ : Offspring → ℝ) (s₁ : IsSol d t δ₁ G₁) (s₂ : IsSol d t δ₂ G₂) :
    Eq' d G₁ G₂ ≠ ⊤ := by
  have hb : ∀ K, |G₁ K - G₂ K| ≤ cD t δ₁ + cD t δ₂ := fun K => by
    have a1 := s₁.2.1 K; have a2 := s₂.2.1 K
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  unfold Eq'
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (cD t δ₁ + cD t δ₂)) ENNReal.ofReal_ne_top ?_
  calc ∫⁻ K, ENNReal.ofReal |G₁ K - G₂ K| ∂(gwLaw d)
      ≤ ∫⁻ _K, ENNReal.ofReal (cD t δ₁ + cD t δ₂) ∂(gwLaw d) :=
        lintegral_mono fun K => ENNReal.ofReal_le_ofReal (hb K)
    _ = _ := by simp

lemma unique (d t δ : ℝ) (hd : 1 < d) (ht : Real.sqrt d ≤ t) (hδ : 0 < δ)
    (G₁ G₂ : Offspring → ℝ) (s₁ : IsSol d t δ G₁) (s₂ : IsSol d t δ G₂) :
    G₁ =ᵐ[gwLaw d] G₂ := by
  have ht0 : 0 < t := lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith)) ht
  have hdt : d ≤ t ^ 2 := by
    have := Real.sq_sqrt (show (0:ℝ) ≤ d by linarith)
    nlinarith [Real.sqrt_nonneg d]
  have hc := contr d t δ δ (by linarith) ht0 hδ hδ G₁ G₂ s₁ s₂
  have hl : t ^ 2 / ((t ^ 2 + δ) * (t ^ 2 + δ)) * d < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
    nlinarith [sq_nonneg t, mul_pos ht0 ht0]
  have hl0 : 0 ≤ t ^ 2 / ((t ^ 2 + δ) * (t ^ 2 + δ)) * d := by positivity
  have h2 := toReal_bound _ (Eq'_ne_top d t δ δ G₁ G₂ s₁ s₂) 0 _ le_rfl hl0 hl (by simpa using hc)
  have h3 : (Eq' d G₁ G₂) = 0 := by
    have := ENNReal.toReal_nonneg (a := Eq' d G₁ G₂)
    have h2' : (Eq' d G₁ G₂).toReal ≤ 0 := by simpa using h2
    have h4 : (Eq' d G₁ G₂).toReal = 0 := le_antisymm h2' this
    exact (ENNReal.toReal_eq_zero_iff _).1 h4 |>.resolve_right (Eq'_ne_top d t δ δ G₁ G₂ s₁ s₂)
  unfold Eq' at h3
  have hmeas : Measurable (fun K => ENNReal.ofReal |G₁ K - G₂ K|) :=
    ENNReal.measurable_ofReal.comp ((s₁.1.sub s₂.1).abs)
  rw [lintegral_eq_zero_iff hmeas] at h3
  filter_upwards [h3] with K hK
  have : |G₁ K - G₂ K| ≤ 0 := ENNReal.ofReal_eq_zero.1 hK
  have := abs_nonneg (G₁ K - G₂ K)
  have : |G₁ K - G₂ K| = 0 := by linarith
  linarith [abs_eq_zero.1 this]

end BetheKS.Dev.A3
end

section
set_option autoImplicit false

namespace BetheKS.Dev.A3

open MeasureTheory ProbabilityTheory Filter Topology
open BetheKS.Dev.Obs BetheKS.Dev.Var
open scoped ENNReal NNReal

lemma cont_bound (d t : ℝ) (hd : 1 < d) (ht : Real.sqrt d ≤ t) (δ₀ : ℝ) (h0 : 0 < δ₀)
    (Γs : ℝ → Offspring → ℝ) (hs : ∀ δ : ℝ, 0 < δ → IsSol d t δ (Γs δ)) :
    ∃ C : ℝ, ∀ δ : ℝ, δ₀ / 2 < δ →
      ∫ K, |Γs δ K - Γs δ₀ K| ∂(gwLaw d) ≤ C * |δ - δ₀| := by
  have ht0 : 0 < t := lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith)) ht
  have hdt : d ≤ t ^ 2 := by
    have := Real.sq_sqrt (show (0:ℝ) ≤ d by linarith)
    nlinarith [Real.sqrt_nonneg d]
  set l₀ : ℝ := t ^ 4 / ((t ^ 2 + δ₀ / 2) * (t ^ 2 + δ₀)) with hl₀
  have hp1 : 0 < t ^ 2 + δ₀ / 2 := by positivity
  have hp2 : 0 < t ^ 2 + δ₀ := by positivity
  have hl₀lt : l₀ < 1 := by
    rw [hl₀, div_lt_one (by positivity)]
    nlinarith [sq_nonneg t, mul_pos ht0 ht0, pow_pos ht0 4]
  have hl₀0 : 0 ≤ l₀ := by positivity
  refine ⟨1 / (t ^ 3 * (1 - l₀)), fun δ hδ => ?_⟩
  have hδ0 : 0 < δ := by linarith
  have hc := contr d t δ δ₀ (by linarith) ht0 hδ0 h0 _ _ (hs δ hδ0) (hs δ₀ h0)
  have hq : 0 < t ^ 2 + δ := by positivity
  have hle : t ^ 2 / ((t ^ 2 + δ) * (t ^ 2 + δ₀)) * d ≤ l₀ := by
    rw [hl₀, div_mul_eq_mul_div]
    calc t ^ 2 * d / ((t ^ 2 + δ) * (t ^ 2 + δ₀)) ≤ t ^ 2 * t ^ 2 / ((t ^ 2 + δ₀ / 2) * (t ^ 2 + δ₀)) := by
          apply div_le_div₀ (by positivity) (by nlinarith [sq_nonneg t]) (by positivity)
          exact mul_le_mul (by linarith) le_rfl hp2.le hq.le
      _ = t ^ 4 / ((t ^ 2 + δ₀ / 2) * (t ^ 2 + δ₀)) := by ring
  have hc' : Eq' d (Γs δ) (Γs δ₀) ≤ ENNReal.ofReal (t / ((t ^ 2 + δ) * (t ^ 2 + δ₀)) * |δ - δ₀|) +
      ENNReal.ofReal l₀ * Eq' d (Γs δ) (Γs δ₀) :=
    hc.trans (by gcongr)
  have hβ : 0 ≤ t / ((t ^ 2 + δ) * (t ^ 2 + δ₀)) * |δ - δ₀| := by positivity
  have h2 := toReal_bound _ (Eq'_ne_top d t δ δ₀ _ _ (hs δ hδ0) (hs δ₀ h0)) _ l₀ hβ hl₀0 hl₀lt hc'
  have hint : ∫ K, |Γs δ K - Γs δ₀ K| ∂(gwLaw d) = (Eq' d (Γs δ) (Γs δ₀)).toReal := by
    unfold Eq'
    exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (((hs δ hδ0).1.sub (hs δ₀ h0).1).abs.aestronglyMeasurable)
  rw [hint]
  refine h2.trans ?_
  have hbb : t / ((t ^ 2 + δ) * (t ^ 2 + δ₀)) ≤ 1 / t ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : t ^ 2 * t ^ 2 ≤ (t ^ 2 + δ) * (t ^ 2 + δ₀) := by nlinarith [sq_nonneg t]
    nlinarith [pow_pos ht0 3, pow_pos ht0 4]
  have h1l : 0 < 1 - l₀ := by linarith
  calc t / ((t ^ 2 + δ) * (t ^ 2 + δ₀)) * |δ - δ₀| / (1 - l₀) ≤ 1 / t ^ 3 * |δ - δ₀| / (1 - l₀) := by
        gcongr
    _ = 1 / (t ^ 3 * (1 - l₀)) * |δ - δ₀| := by field_simp

lemma cont (d t : ℝ) (hd : 1 < d) (ht : Real.sqrt d ≤ t) (Γs : ℝ → Offspring → ℝ)
    (hs : ∀ δ : ℝ, 0 < δ → IsSol d t δ (Γs δ)) (δ₀ : ℝ) (h0 : 0 < δ₀) :
    Tendsto (fun δ => ∫ K, |Γs δ K - Γs δ₀ K| ∂(gwLaw d)) (𝓝[Set.Ioi 0] δ₀) (𝓝 0) := by
  obtain ⟨C, hC⟩ := cont_bound d t hd ht δ₀ h0 Γs hs
  have hev : ∀ᶠ δ in 𝓝[Set.Ioi 0] δ₀, δ₀ / 2 < δ :=
    eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (by linarith))
  have hlim : Tendsto (fun δ : ℝ => C * |δ - δ₀|) (𝓝[Set.Ioi 0] δ₀) (𝓝 0) := by
    have : Tendsto (fun δ : ℝ => C * |δ - δ₀|) (𝓝 δ₀) (𝓝 (C * |δ₀ - δ₀|)) :=
      ((continuous_id.sub continuous_const).abs.const_mul C).tendsto δ₀
    simpa using this.mono_left nhdsWithin_le_nhds
  exact squeeze_zero' (Filter.Eventually.of_forall fun δ => integral_nonneg fun _ => abs_nonneg _)
    (hev.mono fun δ hδ => hC δ hδ) hlim

end BetheKS.Dev.A3
end

section
set_option autoImplicit false

open MeasureTheory Filter Topology

namespace BetheKS

theorem chk_lemma_A_3 (d t : ℝ) (hd : 1 < d) (ht : Real.sqrt d ≤ t) :
    (∀ δ : ℝ, 0 < δ → ∃ Γ : Offspring → ℝ,
      (Measurable Γ ∧ (∀ K, Γ K ∈ Set.Icc 0 (cDelta t δ)) ∧
        ∀ᵐ K ∂gwLaw d, Γ K = t / (t ^ 2 + (K [] : ℝ) + δ -
          t * ∑ j ∈ Finset.range (K []), Γ (subtree K j))) ∧
      ∀ Γ' : Offspring → ℝ,
        (Measurable Γ' ∧ (∀ K, Γ' K ∈ Set.Icc 0 (cDelta t δ)) ∧
          ∀ᵐ K ∂gwLaw d, Γ' K = t / (t ^ 2 + (K [] : ℝ) + δ -
            t * ∑ j ∈ Finset.range (K []), Γ' (subtree K j))) →
        Γ' =ᵐ[gwLaw d] Γ) ∧
    (∀ Γs : ℝ → Offspring → ℝ,
      (∀ δ : ℝ, 0 < δ → Measurable (Γs δ) ∧ (∀ K, Γs δ K ∈ Set.Icc 0 (cDelta t δ)) ∧
        ∀ᵐ K ∂gwLaw d, Γs δ K = t / (t ^ 2 + (K [] : ℝ) + δ -
          t * ∑ j ∈ Finset.range (K []), Γs δ (subtree K j))) →
      ∀ δ₀ : ℝ, 0 < δ₀ →
        Tendsto (fun δ => ∫ K, |Γs δ K - Γs δ₀ K| ∂gwLaw d) (𝓝[Set.Ioi 0] δ₀) (𝓝 0)) := by
  have ht0 : 0 < t := lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith)) ht
  refine ⟨fun δ hδ => ⟨treeGamma t δ, Dev.A3.treeGamma_isSol d t δ ht0 hδ, fun Γ' h => ?_⟩, ?_⟩
  · exact Dev.A3.unique d t δ hd ht hδ Γ' (treeGamma t δ) h (Dev.A3.treeGamma_isSol d t δ ht0 hδ)
  · intro Γs hs δ₀ h0
    exact Dev.A3.cont d t hd ht Γs hs δ₀ h0

end BetheKS
end

theorem solution : type_of% @BetheKS.chk_lemma_A_3 := @BetheKS.chk_lemma_A_3
