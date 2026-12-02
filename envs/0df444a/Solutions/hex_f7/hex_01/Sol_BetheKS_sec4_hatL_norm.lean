-- Prove2me | solution 1 for BetheKS.sec4_hatL_norm
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:34:43.927176+00:00
-- url     : https://prove2.me/submissions/130fee91-71f3-4c2f-b5c1-2486ac7e97be

import Mathlib
import Definitions.hex_8d.hex_da.Def_BetheKS_GWTree
import Definitions.hex_52.hex_e6.Def_BetheKS_cavityIter
import Definitions.hex_4a.hex_49.Def_BetheKS_transferOp
import Theorems.hex_d7.hex_90.Thm_BetheKS_observation_4_2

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

namespace BetheKS.Dev.Obs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

noncomputable def Lop (t δ : ℝ) (f : Offspring → ℂ) : Offspring → ℂ :=
  fun K => (treeGamma t δ K : ℂ) * ∑ j ∈ Finset.range (K []), f (subtree K j)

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

end BetheKS.Dev.Obs
end

section
set_option autoImplicit false

namespace BetheKS.Dev.Obs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

lemma eLpNorm_two (h : Offspring → ℂ) (d : ℝ) :
    eLpNorm h 2 (gwLaw d) = (∫⁻ K, ‖h K‖ₑ ^ 2 ∂(gwLaw d)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  simp [ENNReal.rpow_two]

end BetheKS.Dev.Obs
end

section
set_option autoImplicit false

namespace BetheKS.Dev.Var

open MeasureTheory ProbabilityTheory
open BetheKS.Dev.Obs
open scoped ENNReal NNReal

/-- independence of the subtree `T_j` from the pair (root degree, subtree `T_j'`), `j ≠ j'`. -/
lemma indep_subtree_pair (d : ℝ) {j j' : ℕ} (h : j ≠ j') :
    IndepFun (fun K : Offspring => subtree K j) (fun K : Offspring => (K [], subtree K j')) (gwLaw d) := by
  have hi := (iIndep_coord d)
  rw [iIndepFun_iff_iIndep] at hi
  have hdisj : Disjoint (Set.range (fun w : List ℕ => w ++ [j]))
      ({[]} ∪ Set.range (fun w : List ℕ => w ++ [j'])) := by
    rw [Set.disjoint_left]
    rintro w ⟨x, rfl⟩ hw
    rcases hw with hw | ⟨y, hy⟩
    · simp at hw
    · have := congrArg List.getLast? hy
      simp at this
      exact h this.symm
  have hI := indep_iSup_of_disjoint (fun i => (measurable_pi_apply (X := fun _ : List ℕ => ℕ) i).comap_le) hi hdisj
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hI ?_) ?_
  · show MeasurableSpace.comap (fun K : Offspring => subtree K j) MeasurableSpace.pi ≤ _
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun w => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂_of_le (w ++ [j]) ⟨w, rfl⟩ le_rfl
  · show MeasurableSpace.comap (fun K : Offspring => (K [], subtree K j')) (MeasurableSpace.prod _ _) ≤ _
    rw [MeasurableSpace.comap_prodMk]
    refine sup_le ?_ ?_
    · exact le_iSup₂_of_le ([] : List ℕ) (Or.inl rfl) le_rfl
    · show MeasurableSpace.comap (fun K : Offspring => subtree K j') MeasurableSpace.pi ≤ _
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun w => ?_
      rw [MeasurableSpace.comap_comp]
      exact le_iSup₂_of_le (w ++ [j']) (Or.inr ⟨w, rfl⟩) le_rfl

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

noncomputable def Y (g : Offspring → ℂ) (j : ℕ) (K : Offspring) : ℂ :=
  if j < K [] then g (subtree K j) else 0

noncomputable def q (d : ℝ) (j : ℕ) : ℝ :=
  ∫ K, (if j < K [] then (1 : ℝ) else 0) ∂(gwLaw d)

lemma mp_subtree (d : ℝ) (j : ℕ) :
    MeasurePreserving (fun K : Offspring => subtree K j) (gwLaw d) (gwLaw d) :=
  ⟨measurable_subtree j, law_subtree d j⟩

lemma measurableSet_lt (j : ℕ) : MeasurableSet {K : Offspring | j < K []} :=
  (measurable_eval []) measurableSet_Ioi

lemma measurable_Y (g : Offspring → ℂ) (hg : Measurable g) (j : ℕ) : Measurable (Y g j) :=
  Measurable.ite (measurableSet_lt j) (hg.comp (measurable_subtree j)) measurable_const

lemma memLp_Y (d : ℝ) (g : Offspring → ℂ) (hg : Measurable g) (hL : MemLp g 2 (gwLaw d)) (j : ℕ) :
    MemLp (Y g j) 2 (gwLaw d) := by
  have h1 : MemLp (g ∘ fun K : Offspring => subtree K j) 2 (gwLaw d) :=
    hL.comp_measurePreserving (mp_subtree d j)
  refine h1.mono (measurable_Y g hg j).aestronglyMeasurable (Filter.Eventually.of_forall fun K => ?_)
  unfold Y
  split_ifs <;> simp

lemma integral_comp_subtree (d : ℝ) (j : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (g : Offspring → E) (hg : Measurable g) :
    ∫ K, g (subtree K j) ∂(gwLaw d) = ∫ T, g T ∂(gwLaw d) := by
  have := integral_map (μ := gwLaw d) (φ := fun K : Offspring => subtree K j)
    (measurable_subtree j).aemeasurable (f := g)
    (by rw [law_subtree]; exact hg.aestronglyMeasurable)
  rw [law_subtree] at this
  exact this.symm

lemma cross (d : ℝ) (g : Offspring → ℂ) (hg : Measurable g) (h0 : ∫ K, g K ∂(gwLaw d) = 0)
    {j N : ℕ} (hjN : j < N) :
    ∫ K, (starRingEnd ℂ) (Y g j K) * Y g N K ∂(gwLaw d) = 0 := by
  classical
  let Zf : ℕ × Offspring → ℂ := fun p => (if j < p.1 ∧ N < p.1 then (1 : ℂ) else 0) * g p.2
  have hZf : Measurable Zf := by
    refine Measurable.mul ?_ (hg.comp measurable_snd)
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (MeasurableSet.of_discrete (s := {n : ℕ | j < n ∧ N < n})).preimage measurable_fst
  let Xf : Offspring → ℂ := fun T => (starRingEnd ℂ) (g T)
  have hXf : Measurable Xf := Complex.continuous_conj.measurable.comp hg
  have hind := (indep_subtree_pair d (Nat.ne_of_lt hjN)).comp hXf hZf
  have hpt : ∀ K : Offspring, (starRingEnd ℂ) (Y g j K) * Y g N K =
      (Xf ∘ fun K => subtree K j) K * (Zf ∘ fun K => (K [], subtree K N)) K := by
    intro K
    simp only [Function.comp, Y, Xf, Zf]
    by_cases h1 : j < K []
    · by_cases h2 : N < K []
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  rw [show (fun K : Offspring => (starRingEnd ℂ) (Y g j K) * Y g N K) = fun K => (Xf ∘ fun K : Offspring => subtree K j) K * (Zf ∘ fun K : Offspring => (K [], subtree K N)) K from funext hpt]
  have hm1 : AEStronglyMeasurable (Xf ∘ fun K : Offspring => subtree K j) (gwLaw d) :=
    (hXf.comp (measurable_subtree j)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (Zf ∘ fun K : Offspring => (K [], subtree K N)) (gwLaw d) :=
    (hZf.comp ((measurable_eval []).prodMk (measurable_subtree N))).aestronglyMeasurable
  have := hind.integral_fun_mul_eq_mul_integral hm1 hm2
  rw [this]
  have hX0 : ∫ K, (Xf ∘ fun K : Offspring => subtree K j) K ∂(gwLaw d) = 0 := by
    simp only [Function.comp, Xf]
    rw [integral_conj, integral_comp_subtree d j g hg, h0]; simp
  rw [hX0, zero_mul]



lemma diag (d : ℝ) (g : Offspring → ℂ) (hg : Measurable g) (N : ℕ) :
    ∫ K, ‖Y g N K‖ ^ 2 ∂(gwLaw d) = q d N * ∫ K, ‖g K‖ ^ 2 ∂(gwLaw d) := by
  classical
  let φ : ℕ → ℝ := fun n => if N < n then 1 else 0
  let ψ : Offspring → ℝ := fun T => ‖g T‖ ^ 2
  have hind := (indep_root_subtree d N).comp (measurable_from_top (f := φ)) (hg.norm.pow_const 2)
  have hpt : ∀ K : Offspring, ‖Y g N K‖ ^ 2 =
      (φ ∘ fun K : Offspring => K []) K * (ψ ∘ fun K : Offspring => subtree K N) K := by
    intro K
    simp only [Function.comp, Y, φ, ψ]
    split_ifs <;> simp
  rw [show (fun K : Offspring => ‖Y g N K‖ ^ 2) = fun K => (φ ∘ fun K : Offspring => K []) K *
    (ψ ∘ fun K : Offspring => subtree K N) K from funext hpt]
  rw [hind.integral_fun_mul_eq_mul_integral
    ((measurable_from_top (f := φ)).comp (measurable_eval [])).aestronglyMeasurable
    ((hg.norm.pow_const 2).comp (measurable_subtree N)).aestronglyMeasurable]
  congr 1
  exact integral_comp_subtree d N (fun T => ‖g T‖ ^ 2) (hg.norm.pow_const 2)

end BetheKS.Dev.Var
end

section
set_option autoImplicit false

namespace BetheKS.Dev.Var

open MeasureTheory ProbabilityTheory
open BetheKS.Dev.Obs
open scoped ENNReal NNReal

noncomputable def S (g : Offspring → ℂ) (N : ℕ) (K : Offspring) : ℂ :=
  ∑ j ∈ Finset.range N, Y g j K

lemma norm_add_sq' (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * ((starRingEnd ℂ) a * b).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma memLp_S (d : ℝ) (g : Offspring → ℂ) (hg : Measurable g) (hL : MemLp g 2 (gwLaw d)) (N : ℕ) :
    MemLp (S g N) 2 (gwLaw d) := by
  have := memLp_finsetSum (Finset.range N) (f := fun j => Y g j) (fun j _ => memLp_Y d g hg hL j)
  convert this using 1
  funext K; simp [S]

lemma memLp_conj {d : ℝ} {f : Offspring → ℂ} (hf : MemLp f 2 (gwLaw d)) :
    MemLp (fun K => (starRingEnd ℂ) (f K)) 2 (gwLaw d) :=
  hf.mono (Complex.continuous_conj.comp_aestronglyMeasurable hf.1) (Filter.Eventually.of_forall fun K => by simp)

lemma int_S (d : ℝ) (g : Offspring → ℂ) (hg : Measurable g) (hL : MemLp g 2 (gwLaw d))
    (h0 : ∫ K, g K ∂(gwLaw d) = 0) (N : ℕ) :
    ∫ K, ‖S g N K‖ ^ 2 ∂(gwLaw d) = (∑ j ∈ Finset.range N, q d j) * ∫ K, ‖g K‖ ^ 2 ∂(gwLaw d) := by
  induction N with
  | zero => simp [S]
  | succ N ih =>
    have hS := memLp_S d g hg hL N
    have hY := memLp_Y d g hg hL N
    have i1 : Integrable (fun K => ‖S g N K‖ ^ 2) (gwLaw d) := hS.norm.integrable_sq
    have i2 : Integrable (fun K => ‖Y g N K‖ ^ 2) (gwLaw d) := hY.norm.integrable_sq
    have i3 : Integrable (fun K => (starRingEnd ℂ) (S g N K) * Y g N K) (gwLaw d) := by
      exact (memLp_conj hS).integrable_mul hY
    have hstep : ∀ K, ‖S g (N + 1) K‖ ^ 2 = ‖S g N K‖ ^ 2 + ‖Y g N K‖ ^ 2 +
        2 * ((starRingEnd ℂ) (S g N K) * Y g N K).re := by
      intro K
      simp only [S, Finset.sum_range_succ]
      exact norm_add_sq' _ _
    have hcross : ∫ K, (starRingEnd ℂ) (S g N K) * Y g N K ∂(gwLaw d) = 0 := by
      have : ∀ K, (starRingEnd ℂ) (S g N K) * Y g N K =
          ∑ j ∈ Finset.range N, (starRingEnd ℂ) (Y g j K) * Y g N K := by
        intro K; simp [S, map_sum, Finset.sum_mul]
      simp only [this]
      rw [integral_finset_sum]
      · exact Finset.sum_eq_zero (fun j hj => cross d g hg h0 (Finset.mem_range.mp hj))
      · intro j hj
        exact (memLp_conj (memLp_Y d g hg hL j)).integrable_mul hY
    simp only [hstep]
    have i12 : Integrable (fun K => ‖S g N K‖ ^ 2 + ‖Y g N K‖ ^ 2) (gwLaw d) := i1.add i2
    have i4 : Integrable (fun K => 2 * ((starRingEnd ℂ) (S g N K) * Y g N K).re) (gwLaw d) :=
      i3.re.const_mul 2
    have hre : ∫ K, ((starRingEnd ℂ) (S g N K) * Y g N K).re ∂(gwLaw d) = 0 := by
      have h := integral_re i3
      rw [hcross] at h
      simpa using h
    rw [integral_add i12 i4, integral_add i1 i2, integral_const_mul, hre, ih,
      diag d g hg N, Finset.sum_range_succ]
    ring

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

lemma sum_q_le (d : ℝ) (hd : 0 ≤ d) (N : ℕ) : ∑ j ∈ Finset.range N, q d j ≤ d := by
  classical
  have hs : ∀ j : ℕ, q d j = ((gwLaw d) {K : Offspring | j < K []}).toReal := by
    intro j
    unfold q
    have : (fun K : Offspring => if j < K [] then (1 : ℝ) else 0) =
        Set.indicator {K : Offspring | j < K []} (fun _ => (1 : ℝ)) := by
      funext K; simp [Set.indicator]
    rw [this, integral_indicator_const _ (measurableSet_lt j)]
    simp [measureReal_def]
  have hE : ∑ j ∈ Finset.range N, (gwLaw d) {K : Offspring | j < K []} ≤ (d.toNNReal : ℝ≥0∞) := by
    have h1 : ∀ j : ℕ, (gwLaw d) {K : Offspring | j < K []} =
        ∫⁻ K, Set.indicator {K : Offspring | j < K []} (fun _ => (1 : ℝ≥0∞)) K ∂(gwLaw d) := by
      intro j; rw [lintegral_indicator_const (measurableSet_lt j)]; simp
    simp only [h1]
    rw [← lintegral_finset_sum _ (fun j _ => (measurable_const.indicator (measurableSet_lt j)))]
    rw [← lintegral_root d]
    refine lintegral_mono (fun K => ?_)
    simp only [Set.indicator, Set.mem_setOf_eq]
    rw [Finset.sum_boole]
    have : (Finset.filter (fun j => j < K []) (Finset.range N)).card ≤ K [] := by
      calc _ ≤ (Finset.range (K [])).card := Finset.card_le_card (fun j hj => by
              simp at hj ⊢; exact hj.2)
        _ = K [] := Finset.card_range _
    exact_mod_cast this
  have hfin : ∀ j ∈ Finset.range N, (gwLaw d) {K : Offspring | j < K []} ≠ ∞ := fun j _ => measure_ne_top _ _
  simp only [hs]
  rw [← ENNReal.toReal_sum hfin]
  have : (∑ j ∈ Finset.range N, (gwLaw d) {K : Offspring | j < K []}).toReal ≤ ((d.toNNReal : ℝ≥0∞)).toReal :=
    ENNReal.toReal_mono ENNReal.coe_ne_top hE
  simpa [Real.coe_toNNReal _ hd] using this

end BetheKS.Dev.Var
end

section
set_option autoImplicit false

namespace BetheKS.Dev.Var

open MeasureTheory ProbabilityTheory Filter
open BetheKS.Dev.Obs
open scoped ENNReal NNReal

lemma enorm_sq_eq (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]

lemma S_eventually (g : Offspring → ℂ) (K : Offspring) :
    ∀ N, K [] ≤ N → S g N K = ∑ j ∈ Finset.range (K []), g (subtree K j) := by
  intro N hN
  unfold S Y
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  congr 1
  ext j; simp; intro h; omega

lemma lint_Sfull (d : ℝ) (hd : 0 ≤ d) (g : Offspring → ℂ) (hg : Measurable g)
    (hL : MemLp g 2 (gwLaw d)) (h0 : ∫ K, g K ∂(gwLaw d) = 0) :
    ∫⁻ K, ‖∑ j ∈ Finset.range (K []), g (subtree K j)‖ₑ ^ 2 ∂(gwLaw d) ≤
      ENNReal.ofReal d * ∫⁻ K, ‖g K‖ₑ ^ 2 ∂(gwLaw d) := by
  have hmS : ∀ N, Measurable (fun K => ‖S g N K‖ₑ ^ 2) := fun N =>
    ((Finset.measurable_sum _ (fun j _ => measurable_Y g hg j)).enorm.pow_const 2)
  have hlim : ∀ K : Offspring, liminf (fun N => ‖S g N K‖ₑ ^ 2) atTop =
      ‖∑ j ∈ Finset.range (K []), g (subtree K j)‖ₑ ^ 2 := by
    intro K
    refine Tendsto.liminf_eq (tendsto_atTop_of_eventually_const (i₀ := K []) ?_)
    intro N hN
    rw [S_eventually g K N hN]
  have hI : ∫⁻ K, ‖g K‖ₑ ^ 2 ∂(gwLaw d) = ENNReal.ofReal (∫ K, ‖g K‖ ^ 2 ∂(gwLaw d)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hL.norm.integrable_sq (Filter.Eventually.of_forall fun _ => by positivity)]
    simp only [enorm_sq_eq]
  have hN : ∀ N, ∫⁻ K, ‖S g N K‖ₑ ^ 2 ∂(gwLaw d) ≤ ENNReal.ofReal d * ∫⁻ K, ‖g K‖ₑ ^ 2 ∂(gwLaw d) := by
    intro N
    have h1 : ∫⁻ K, ‖S g N K‖ₑ ^ 2 ∂(gwLaw d) = ENNReal.ofReal (∫ K, ‖S g N K‖ ^ 2 ∂(gwLaw d)) := by
      rw [ofReal_integral_eq_lintegral_ofReal (memLp_S d g hg hL N).norm.integrable_sq
        (Filter.Eventually.of_forall fun _ => by positivity)]
      simp only [enorm_sq_eq]
    rw [h1, int_S d g hg hL h0 N, hI, ← ENNReal.ofReal_mul hd]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (sum_q_le d hd N) (integral_nonneg fun _ => by positivity)
  calc ∫⁻ K, ‖∑ j ∈ Finset.range (K []), g (subtree K j)‖ₑ ^ 2 ∂(gwLaw d)
      = ∫⁻ K, liminf (fun N => ‖S g N K‖ₑ ^ 2) atTop ∂(gwLaw d) := by simp only [hlim]
    _ ≤ liminf (fun N => ∫⁻ K, ‖S g N K‖ₑ ^ 2 ∂(gwLaw d)) atTop := lintegral_liminf_le hmS
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hN)

end BetheKS.Dev.Var
end

section
set_option autoImplicit false

namespace BetheKS.Dev.Var

open MeasureTheory ProbabilityTheory Filter
open BetheKS.Dev.Obs
open scoped ENNReal NNReal

lemma pointwise_hat (t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) (h : Offspring → ℂ) (K : Offspring) :
    ‖Lop t δ h K‖ₑ ≤ ENNReal.ofReal (cD t δ) * ‖∑ j ∈ Finset.range (K []), h (subtree K j)‖ₑ := by
  have hg := treeGamma_bounds t δ ht hδ K
  unfold Lop
  rw [enorm_mul]
  gcongr
  have hc : ‖((treeGamma t δ K : ℝ) : ℂ)‖ₑ = ‖treeGamma t δ K‖ₑ := by
    rw [enorm_eq_nnnorm, enorm_eq_nnnorm]; congr 1; exact NNReal.eq (by simp)
  rw [hc, Real.enorm_eq_ofReal hg.1]
  exact ENNReal.ofReal_le_ofReal hg.2

lemma hat_bound (d t δ : ℝ) (hd : 1 < d) (ht : 0 < t) (hδ : 0 < δ) (h : Offspring → ℂ)
    (hh : AEStronglyMeasurable h (gwLaw d)) (hL : MemLp h 2 (gwLaw d))
    (h0 : ∫ K, h K ∂(gwLaw d) = 0) :
    eLpNorm (Lop t δ h) 2 (gwLaw d) ≤ ENNReal.ofReal (Real.sqrt d * cD t δ) * eLpNorm h 2 (gwLaw d) := by
  set h' := hh.mk h with hh'
  have hm : Measurable h' := hh.stronglyMeasurable_mk.measurable
  have hae : h =ᵐ[gwLaw d] h' := hh.ae_eq_mk
  have hL' : MemLp h' 2 (gwLaw d) := hL.ae_eq hae
  have h0' : ∫ K, h' K ∂(gwLaw d) = 0 := by rw [← integral_congr_ae hae]; exact h0
  rw [eLpNorm_congr_ae (Lop_congr d t δ hae), eLpNorm_congr_ae hae]
  rw [eLpNorm_two, eLpNorm_two]
  have hmain : ∫⁻ K, ‖Lop t δ h' K‖ₑ ^ 2 ∂(gwLaw d) ≤
      ENNReal.ofReal (Real.sqrt d * cD t δ) ^ 2 * ∫⁻ K, ‖h' K‖ₑ ^ 2 ∂(gwLaw d) := by
   calc ∫⁻ K, ‖Lop t δ h' K‖ₑ ^ 2 ∂(gwLaw d)
        ≤ ∫⁻ K, ENNReal.ofReal (cD t δ) ^ 2 * ‖∑ j ∈ Finset.range (K []), h' (subtree K j)‖ₑ ^ 2 ∂(gwLaw d) := by
          refine lintegral_mono (fun K => ?_)
          rw [← mul_pow]
          exact pow_le_pow_left' (pointwise_hat t δ ht hδ h' K) 2
      _ = ENNReal.ofReal (cD t δ) ^ 2 * ∫⁻ K, ‖∑ j ∈ Finset.range (K []), h' (subtree K j)‖ₑ ^ 2 ∂(gwLaw d) :=
          lintegral_const_mul' _ _ (by simp)
      _ ≤ ENNReal.ofReal (cD t δ) ^ 2 * (ENNReal.ofReal d * ∫⁻ K, ‖h' K‖ₑ ^ 2 ∂(gwLaw d)) := by
          gcongr
          exact lint_Sfull d (by linarith) h' hm hL' h0'
      _ = ENNReal.ofReal (Real.sqrt d * cD t δ) ^ 2 * ∫⁻ K, ‖h' K‖ₑ ^ 2 ∂(gwLaw d) := by
          have hc : 0 ≤ cD t δ := by unfold cD; positivity
          rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
            Real.sq_sqrt (by linarith)]
          ring
  refine le_trans (ENNReal.rpow_le_rpow hmain (by norm_num)) ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

end BetheKS.Dev.Var
end

section
set_option autoImplicit false

open MeasureTheory

namespace BetheKS

theorem chk_sec4_hatL_norm (d t δ : ℝ) (hd : 1 < d) (ht : Real.sqrt d ≤ t) (hδ : 0 < δ) :
    (∀ f : Lp ℂ 2 (gwLaw d),
      ‖transferOp d t δ (f - Lp.const 2 (gwLaw d) (∫ K, (f : Offspring → ℂ) K ∂gwLaw d))‖ ≤
        Real.sqrt d * cDelta t δ * ‖f‖) ∧
    Real.sqrt d * cDelta t δ < 1 := by
  have ht0 : 0 < t := lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith)) ht
  have hcd : cDelta t δ = Dev.Obs.cD t δ := rfl
  refine ⟨fun f => ?_, ?_⟩
  · have hex := observation_4_2 d t δ hd ht hδ
    have key : ∀ f : Lp ℂ 2 (gwLaw d), (transferOp d t δ f : Offspring → ℂ) =ᵐ[gwLaw d]
        Dev.Obs.Lop t δ (f : Offspring → ℂ) := by
      intro f
      unfold transferOp
      rw [dif_pos hex]
      exact hex.choose_spec f
    set m : ℂ := ∫ K, (f : Offspring → ℂ) K ∂gwLaw d with hm
    set c : Lp ℂ 2 (gwLaw d) := Lp.const 2 (gwLaw d) m with hc
    set g : Lp ℂ 2 (gwLaw d) := f - c with hg
    have hgae : (g : Offspring → ℂ) =ᵐ[gwLaw d] fun K => (f : Offspring → ℂ) K - m := by
      filter_upwards [Lp.coeFn_sub f c, Lp.coeFn_const (p := 2) (μ := gwLaw d) (c := m)] with K h1 h2
      rw [h1]; simp [hc, h2]
    have hint : ∫ K, (g : Offspring → ℂ) K ∂gwLaw d = 0 := by
      rw [integral_congr_ae hgae, integral_sub ((Lp.memLp f).integrable (by norm_num)) (integrable_const _)]
      simp [hm]
    -- operator bound
    have hb := Dev.Var.hat_bound d t δ hd ht0 hδ (g : Offspring → ℂ) (Lp.aestronglyMeasurable g)
      (Lp.memLp g) hint
    have h1 : ‖transferOp d t δ g‖ ≤ Real.sqrt d * cDelta t δ * ‖g‖ := by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (key g)]
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (Lp.memLp g).eLpNorm_lt_top.ne) hb
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by rw [← hcd]; unfold cDelta; positivity)] at this
      rw [hcd]; exact this
    -- ‖g‖ ≤ ‖f‖
    have h2 : ‖g‖ ≤ ‖f‖ := by
      have hinner : inner ℂ g c = 0 := by
        rw [L2.inner_def]
        have : ∀ᵐ K ∂(gwLaw d), inner ℂ ((g : Offspring → ℂ) K) ((c : Offspring → ℂ) K) =
            m * (starRingEnd ℂ) ((g : Offspring → ℂ) K) := by
          filter_upwards [Lp.coeFn_const (p := 2) (μ := gwLaw d) (c := m)] with K h2
          rw [show ((c : Offspring → ℂ) K) = m from by simp [hc, h2]]
          simp [mul_comm]
        rw [integral_congr_ae this, integral_const_mul, integral_conj, hint]; simp
      have hfgc : f = g + c := by simp [hg]
      have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero g c hinner
      rw [← hfgc] at this
      nlinarith [norm_nonneg g, norm_nonneg c, norm_nonneg f, sq_nonneg ‖c‖]
    calc ‖transferOp d t δ (f - Lp.const 2 (gwLaw d) (∫ K, (f : Offspring → ℂ) K ∂gwLaw d))‖
        = ‖transferOp d t δ g‖ := rfl
      _ ≤ Real.sqrt d * cDelta t δ * ‖g‖ := h1
      _ ≤ Real.sqrt d * cDelta t δ * ‖f‖ :=
        mul_le_mul_of_nonneg_left h2 (by unfold cDelta; positivity)
  · unfold cDelta
    have hs : Real.sqrt d * t ≤ t ^ 2 := by nlinarith [Real.sqrt_nonneg d]
    rw [← mul_div_assoc, div_lt_one (by positivity)]
    nlinarith

end BetheKS
end

theorem solution : type_of% @BetheKS.chk_sec4_hatL_norm := @BetheKS.chk_sec4_hatL_norm
