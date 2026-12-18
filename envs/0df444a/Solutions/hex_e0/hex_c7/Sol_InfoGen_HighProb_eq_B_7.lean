-- Prove2me | solution 1 for InfoGen.HighProb.eq_B_7
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T00:34:01.882661+00:00
-- url     : https://prove2.me/submissions/467d08fd-549c-404e-bf27-76ea6782ab14

import Mathlib
import Definitions.hex_61.hex_ee.Def_InfoGen_HighProb_Setting

open MeasureTheory ProbabilityTheory InformationTheory LearnStability.Characterization
open scoped ENNReal NNReal
open InfoGen.HighProb
noncomputable section
open InfoGen.Expected Real
namespace KLTransfer

lemma young (x y : ℝ) (hx : 0 ≤ x) :
    |x*y| ≤ |x*log x| + exp (1*y) + exp (-1*y) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    simp
    positivity
  have a (s : ℝ) : x*s ≤ x*log x + exp s := by
    have u := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s-log x)) hx
    rw [exp_sub,exp_log h,div_mul_cancel₀ _ h.ne'] at u
    linarith
  rw [one_mul,neg_one_mul]
  exact abs_le.mpr ⟨by linarith [a (-y),le_abs_self (x*log x),exp_pos y],
    by linarith [a y,le_abs_self (x*log x),exp_pos (-y)]⟩

lemma optimize (d v I : ℝ) (hv : 0 ≤ v) (h : ∀ t : ℝ, t*d ≤ I+v*t^2/2) :
    |d| ≤ √(2*v*I) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  rcases hv.eq_or_lt with e|e
  · by_cases hd : d = 0
    · simp [hd,← e]
    have r := h ((I+1)/d)
    rw [div_mul_cancel₀ _ hd, ← e] at r
    linarith
  have r := h (d/v)
  field_simp at r
  nlinarith

lemma maximum {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {v : ℝ≥0} {m : ℕ} (hm : 0 < m)
    (f : Fin m → Ω → ℝ) (hf : ∀ i, Measurable (f i)) (hs : ∀ i, HasSubgaussianMGF (f i) v Q)
    (ε : ℝ) (hk : klDiv P Q ≤ ENNReal.ofReal ε) (heps : 0 ≤ ε) :
    (∫⁻ z, ⨆ i, ENNReal.ofReal |f i z| ∂P) ≤
      ENNReal.ofReal (√(2*(v:ℝ)*(ε+log (2*m)))) := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let g := fun z => ⨆ i, |f i z|
  have gm : Measurable g := Measurable.iSup fun i => (hf i).abs
  have ge (z i) : |f i z| ≤ g z := le_ciSup (Set.finite_range (fun j => |f j z|)).bddAbove i
  have gn (z) : 0 ≤ g z := (abs_nonneg _).trans (ge z ⟨0,hm⟩)
  have aux (t : ℝ) :
      Integrable (fun z => exp (t*g z)) Q ∧
      (∫ z,exp (t*g z) ∂Q) ≤ exp (log (2*m)+(v:ℝ)*t^2/2) := by
    let a := fun i z => exp (t*f i z)+exp ((-t)*f i z)
    have ai (i) : Integrable (a i) Q := ((hs i).integrable_exp_mul t).add ((hs i).integrable_exp_mul (-t))
    have major (z) : exp (t*g z) ≤ ∑ i, a i z := by
      obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => |f i z|) Finset.univ_nonempty
      have eq : g z = |f i z| := le_antisymm (ciSup_le fun j => hi j (Finset.mem_univ _)) (ge z i)
      refine le_trans ?_ (Finset.single_le_sum (f:=fun j => a j z)
        (fun j _ => add_nonneg (exp_pos _).le (exp_pos _).le) (Finset.mem_univ i))
      rw [eq]
      unfold a
      rcases le_total 0 (f i z) with h|h
      · rw [abs_of_nonneg h];exact le_add_of_nonneg_right (exp_pos _).le
      · rw [abs_of_nonpos h,mul_neg,neg_mul];exact le_add_of_nonneg_left (exp_pos _).le
    have sumI := integrable_finsetSum Finset.univ (fun i _ => ai i)
    have gi : Integrable (fun z => exp (t*g z)) Q := by
      apply sumI.mono' (by fun_prop)
      exact ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)];exact major z
    refine ⟨gi,(integral_mono gi sumI major).trans ?_⟩
    rw [integral_finsetSum _ (fun i _ => ai i),exp_add,exp_log (by positivity)]
    refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => show (∫ z,a i z ∂Q) ≤
      exp ((v:ℝ)*t^2/2)+exp ((v:ℝ)*t^2/2) from ?_)).trans_eq ?_
    · unfold a
      rw [integral_add ((hs i).integrable_exp_mul t) ((hs i).integrable_exp_mul (-t))]
      exact add_le_add ((hs i).mgf_le _) (by simpa only [mgf,neg_sq] using (hs i).mgf_le (-t))
    · simp;ring
  have hK := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk
  obtain ⟨ac,hi⟩ := klDiv_ne_top_iff.mp hK
  have gi : Integrable g P := by
    rw [← integrable_toReal_rnDeriv_mul_iff ac] at hi ⊢
    apply ((hi.abs.add (aux 1).1).add (aux (-1)).1).mono'
    · exact (Measure.measurable_rnDeriv P Q).ennreal_toReal.aestronglyMeasurable.mul gm.aestronglyMeasurable
    apply ae_of_all
    intro z
    rw [Real.norm_eq_abs]
    exact young _ _ ENNReal.toReal_nonneg
  refine le_trans (b:=∫⁻ z, ENNReal.ofReal (g z) ∂P)
    (lintegral_mono (fun z => iSup_le fun i => ENNReal.ofReal_le_ofReal (ge z i))) ?_
  rw [← ofReal_integral_eq_lintegral_ofReal gi (ae_of_all _ gn)]
  apply ENNReal.ofReal_le_ofReal
  refine (le_abs_self _).trans (optimize _ _ _ v.coe_nonneg ?_)
  intro t
  have he := (aux t).1
  let G := Q.tilted (fun z => t * g z)
  let : IsProbabilityMeasure G := isProbabilityMeasure_tilted he
  have ag : P ≪ G := ac.trans (absolutelyContinuous_tilted he)
  have r := integral_llr_tilted_right ac (gi.const_mul t) he hi
  rw [← toReal_klDiv_of_measure_eq ag (by simp),← toReal_klDiv_of_measure_eq ac (by simp),
    integral_const_mul] at r
  have hm := (Real.log_le_iff_le_exp (integral_exp_pos he)).mpr (aux t).2
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hk
  rw [ENNReal.toReal_ofReal heps] at hb
  linarith [show 0 ≤ (klDiv P G).toReal from ENNReal.toReal_nonneg]
end KLTransfer
open KLTransfer

open scoped ProbabilityTheory
namespace RiskLaw
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {n : ℕ}
def obs (ℓ : W → Z → ℝ) (p : (Fin n → Z) × W) := (empRiskVec ℓ p.1,p.2)
lemma om (ℓ : W → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable (obs (n:=n) ℓ) := by
  refine Measurable.prodMk (measurable_pi_lambda _ fun w => ?_) measurable_snd
  change Measurable (fun p : (Fin n → Z) × W => (∑ j, ℓ w (p.1 j))/n)
  apply Measurable.div_const
  exact Finset.measurable_sum _ fun j _ =>
    hℓ.comp (measurable_const.prodMk ((measurable_pi_apply j).comp measurable_fst))
end RiskLaw
open RiskLaw
namespace Mixture
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {n : ℕ}
lemma push {μ : Measure Z} {F : Z → W} {g : W → ℝ} {v : ℝ≥0}
    (hm : Measurable F) (hg : Measurable g)
    (h : HasSubgaussianMGF (g ∘ F) v μ) : HasSubgaussianMGF g v (μ.map F) := by
  constructor
  · intro t
    rw [integrable_map_measure ((show Measurable (fun z => exp (t*g z)) from (measurable_const.mul hg).exp).aestronglyMeasurable) hm.aemeasurable]
    exact h.integrable_exp_mul t
  · intro t
    rw [mgf_map hm.aemeasurable ((show Measurable (fun z => exp (t*g z)) from (measurable_const.mul hg).exp).aestronglyMeasurable)]
    exact h.mgf_le t

lemma mix (μ : Measure Z) [IsProbabilityMeasure μ] (ν : Measure W) [IsProbabilityMeasure ν]
    (f : Z × W → ℝ) (hm : Measurable f) (c : ℝ≥0)
    (hs : ∀ w, HasSubgaussianMGF (fun z => f (z,w)) c μ) :
    HasSubgaussianMGF f c (μ.prod ν) := by
  have hi (t : ℝ) : Integrable (fun p => exp (t*f p)) (μ.prod ν) := by
    have he : Measurable (fun p => exp (t * f p)) := (measurable_const.mul hm).exp
    rw [integrable_prod_iff' he.aestronglyMeasurable]
    refine ⟨ae_of_all _ (fun w => (hs w).integrable_exp_mul t),?_⟩
    apply Integrable.of_bound (StronglyMeasurable.integral_prod_left'
      he.stronglyMeasurable.norm).aestronglyMeasurable (exp (c*t^2/2))
    apply ae_of_all
    intro w
    simp only [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    rw [abs_of_nonneg (integral_nonneg fun _ => (exp_pos _).le)]
    exact (hs w).mgf_le t
  refine ⟨hi,fun t => ?_⟩
  unfold mgf
  rw [integral_prod_symm _ (hi t)]
  have he := (integrable_prod_iff' (hi t).aestronglyMeasurable).mp (hi t) |>.2
  simp only [Real.norm_eq_abs,abs_of_pos (exp_pos _)] at he
  exact (integral_mono he (integrable_const _) (fun w => (hs w).mgf_le t)).trans_eq (by simp)

lemma single (μ : Measure Z) [IsProbabilityMeasure μ] (hn : 0 < n) (f : Z → ℝ)
    (hf : Measurable f) (σ : ℝ≥0) (h : HasSubgaussianMGF (fun z => f z - ∫ v,f v ∂μ) (σ^2) μ) :
    let F := fun s : Fin n → Z => (∑ i, f (s i))/n - ∫ z,f z ∂μ
    HasSubgaussianMGF F (σ^2/n) (sampleLaw μ n) ∧ (∫ s, F s ∂sampleLaw μ n) = 0 := by
  let g := fun z => f z - ∫ v, f v ∂μ
  have hm : Measurable g := hf.sub measurable_const
  have sub (i : Fin n) : HasSubgaussianMGF (fun s : Fin n → Z => g (s i)) (σ^2) (sampleLaw μ n) := by
    have p := measurePreserving_eval (fun _ : Fin n => μ) i
    exact HasSubgaussianMGF.of_map p.measurable.aemeasurable
      (X:=g) (by rw [show Measure.map (fun s : Fin n → Z => s i) (sampleLaw μ n) = μ from p.map_eq]; exact h)
  have a := HasSubgaussianMGF.sum_of_iIndepFun (s:=Finset.univ)
    (iIndepFun_pi (μ:=fun _ : Fin n => μ) (X:=fun _ => g) (fun _ => hm.aemeasurable))
    (c:=fun _ => σ^2) (fun i _ => sub i)
  have eq (s : Fin n → Z) : (∑ i, f (s i))/n - (∫ z,f z ∂μ) =
      (n:ℝ)⁻¹ * ∑ i, g (s i) := by
    simp [g,Finset.sum_sub_distrib]
    field_simp
  simp only [eq]
  constructor
  · convert a.const_mul ((n:ℝ)⁻¹) using 1
    · apply NNReal.eq
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_pow]
      change (σ:ℝ)^2/n = ((n:ℝ)⁻¹)^2 * ((n:ℝ)*(σ:ℝ)^2)
      field_simp
    · rfl
  · have fi : Integrable f μ := by
      refine (h.integrable.add (integrable_const (∫ v, f v ∂μ))).congr (ae_of_all _ fun z => ?_)
      exact sub_add_cancel _ _
    have ez : (∫ z,g z ∂μ) = 0 := by
      unfold g
      rw [integral_sub fi (integrable_const _)]
      simp
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => (sub i).integrable)]
    have ea (i : Fin n) : (∫ s,g (s i) ∂sampleLaw μ n) = 0 :=
      (integral_comp_eval (μ:=fun _ : Fin n => μ) (i:=i) (f:=g) hm.aestronglyMeasurable).trans ez
    simp [ea]
lemma riskMeas (ℓ : W → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable (Function.uncurry (empRisk (m:=n) ℓ)) := by
  change Measurable (fun p : (Fin n → Z) × W => (∑ i, ℓ p.2 (p.1 i)) / n)
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  exact hℓ.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))


end Mixture
open Mixture
namespace GapLaw
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
  [Countable W] [MeasurableSingletonClass W]

def gap (ℓ : W → Z → ℝ) (μ : Measure Z) (v : (W → ℝ) × W) := v.1 v.2 - risk ℓ μ v.2
lemma meas (ℓ : W → Z → ℝ) (μ : Measure Z) : Measurable (gap ℓ μ) := by
  apply measurable_from_prod_countable_left
  intro w
  change Measurable (fun v : W → ℝ => v w - risk ℓ μ w)
  exact (measurable_pi_apply w).sub measurable_const

lemma law (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (ℓ : W → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ))
    (κ : Kernel (Fin n → Z) W) [IsMarkovKernel κ]
    (σ : ℝ≥0) (hσ : ∀ w, HasSubgaussianMGF (fun z => ℓ w z - risk ℓ μ w) (σ ^ 2) μ) :
    let R := (sampleLaw μ n ⊗ₘ κ).map (obs ℓ)
    HasSubgaussianMGF (gap ℓ μ) (σ^2/n) (R.fst.prod R.snd) := by
  let D := sampleLaw μ n
  have dp : IsProbabilityMeasure D := by unfold D sampleLaw;infer_instance
  let J := D ⊗ₘ κ
  have jp : IsProbabilityMeasure J := by unfold J;infer_instance
  let R := J.map (obs ℓ)
  have fm := om (n:=n) ℓ hℓ
  have rp : IsProbabilityMeasure R := Measure.isProbabilityMeasure_map fm.aemeasurable
  let v := empRiskVec (n:=n) ℓ
  have vm : Measurable v := by
    refine measurable_pi_lambda _ fun w => ?_
    exact (Mixture.riskMeas ℓ hℓ).comp measurable_prodMk_right
  have fst : R.fst = D.map v := by
    change (J.map (obs ℓ)).map Prod.fst = _
    rw [Measure.map_map measurable_fst fm]
    change J.map (v ∘ Prod.fst) = _
    rw [← Measure.map_map vm measurable_fst]
    change (D ⊗ₘ κ).fst.map v = _
    rw [Measure.fst_compProd]
  change HasSubgaussianMGF _ _ (R.fst.prod R.snd)
  rw [fst]
  have : IsProbabilityMeasure (D.map v) := Measure.isProbabilityMeasure_map vm.aemeasurable
  apply Mixture.mix _ _ _ (meas ℓ μ)
  intro w
  apply Mixture.push vm ((meas ℓ μ).comp measurable_prodMk_right)
  exact (Mixture.single μ hn (ℓ w) (hℓ.comp measurable_prodMk_left) σ (hσ w)).1
end GapLaw
open GapLaw
open scoped ProbabilityTheory
open InfoGen.Expected
namespace ParallelInfo
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

lemma pair (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (R S : Measure Y) [IsProbabilityMeasure R] [IsProbabilityMeasure S] :
    klDiv (P.prod R) (Q.prod S) ≤ klDiv P Q + klDiv R S := by
  have a := klDiv_compProd_eq_add P Q (Kernel.const X R) (Kernel.const X S)
  have b := klDiv_compProd_left R S (Kernel.const Y P)
  simp only [Measure.compProd_const] at a b
  rw [a]
  apply add_le_add le_rfl
  simpa only [Measure.prod_swap,b] using klDiv_map_le (R.prod P) (S.prod P) measurable_swap

def copies (P : Measure X) (m : ℕ) := Measure.pi (fun _ : Fin m => P)

instance (P : Measure X) [IsProbabilityMeasure P] (m : ℕ) :
    IsProbabilityMeasure (copies P m) := by unfold copies;infer_instance

lemma tensor (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (m : ℕ) :
    klDiv (copies P m) (copies Q m) ≤ m * klDiv P Q := by
  induction m with
  | zero =>
    have h : copies P 0 = copies Q 0 := by
      unfold copies
      apply Measure.pi_eq
      intro s _
      rw [Measure.pi_pi];simp
    rw [h,klDiv_eq_zero_iff.mpr rfl]
    exact bot_le
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => X) 0
    have h (R : Measure X) [IsProbabilityMeasure R] :
        (R.prod (copies R m)).map e.symm = copies R (m+1) :=
      (MeasurePreserving.symm e (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => R) 0)).map_eq
    rw [← h P,← h Q]
    refine (klDiv_map_le _ _ e.symm.measurable).trans ((pair _ _ _ _).trans ?_)
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add ih le_rfl

def join (m : ℕ) (p : (Fin m → X) × (Fin m → Y)) := fun i => (p.1 i,p.2 i)
def splitRows (m : ℕ) (p : Fin m → X × Y) := ((fun i => (p i).1),fun i => (p i).2)

lemma unpair (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (m : ℕ) :
    (copies (P.prod Q) m).map (splitRows m) = (copies P m).prod (copies Q m) := by
  have jm : Measurable (join (X:=X) (Y:=Y) m) := by unfold join; fun_prop
  have sm : Measurable (splitRows (X:=X) (Y:=Y) m) := by unfold splitRows;fun_prop
  have eq : copies (P.prod Q) m = ((copies P m).prod (copies Q m)).map (join m) := by
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply jm (MeasurableSet.univ_pi hs), Measure.prod_apply ((MeasurableSet.univ_pi hs).preimage jm)]
    let F := fun i x => Q (Prod.mk x ⁻¹' s i)
    have fm (i) : Measurable (F i) := measurable_measure_prodMk_left (hs i)
    have eq (x : Fin m → X) : copies Q m (Prod.mk x ⁻¹' (join m ⁻¹' Set.univ.pi s)) =
        ∏ i, F i (x i) := by
      rw [show Prod.mk x ⁻¹' (join m ⁻¹' Set.univ.pi s) = Set.univ.pi (fun i => Prod.mk (x i) ⁻¹' s i) by
        ext y; simp [Set.mem_pi,join],copies,Measure.pi_pi]
    simp_rw [eq]
    rw [copies,lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun i (x : Fin m → X) => F i (x i))
      (iIndepFun_pi (μ:=fun _ : Fin m => P) (X:=F) (fun i => (fm i).aemeasurable))
      (fun i => (fm i).comp (measurable_pi_apply i))]
    apply Finset.prod_congr rfl
    intro i _
    rw [Measure.prod_apply (hs i)]
    have pr := measurePreserving_eval (fun _ : Fin m => P) i
    exact (lintegral_map (fm i) pr.measurable).symm.trans (by rw [pr.map_eq])
  rw [eq,Measure.map_map sm jm]
  exact Measure.map_id

lemma applyCopies (P : Measure X) [IsProbabilityMeasure P] (f : X → Y)
    (hf : Measurable f) (m : ℕ) :
    (copies P m).map (fun x i => f (x i)) = copies (P.map f) m := by
  have : IsProbabilityMeasure (P.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  exact Measure.pi_map_pi (μ:=fun _ : Fin m => P) (f:=fun _ => f) (fun _ => hf.aemeasurable)

lemma splitKL (R : Measure (X × Y)) [IsProbabilityMeasure R] (m : ℕ) :
    mutualInfo ((copies R m).map (splitRows m)) ≤ m * mutualInfo R := by
  have sm : Measurable (splitRows (X:=X) (Y:=Y) m) := by unfold splitRows;fun_prop
  have fst : ((copies R m).map (splitRows m)).fst = copies R.fst m := by
    rw [Measure.fst,Measure.map_map measurable_fst sm]
    exact applyCopies R Prod.fst measurable_fst m
  have snd : ((copies R m).map (splitRows m)).snd = copies R.snd m := by
    rw [Measure.snd,Measure.map_map measurable_snd sm]
    exact applyCopies R Prod.snd measurable_snd m
  unfold mutualInfo
  rw [fst,snd,← unpair]
  exact (klDiv_map_le _ _ sm).trans (tensor _ _ m)

end ParallelInfo
open ParallelInfo

theorem solution {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    [Countable W] [MeasurableSingletonClass W]
    (μ : Measure Z) [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n)
    (ℓ : W → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ)) (hℓ0 : ∀ w z, 0 ≤ ℓ w z)
    (κ : Kernel (Fin n → Z) W) [IsMarkovKernel κ]
    (σ : ℝ≥0) (hσ : ∀ w, HasSubgaussianMGF (fun z => ℓ w z - risk ℓ μ w) (σ ^ 2) μ)
    (m : ℕ) (hm : 0 < m)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε : lambdaInfo ℓ μ κ ≤ ENNReal.ofReal ε) :
    ∫⁻ p, (⨆ t, ENNReal.ofReal |empRisk ℓ (p t).1 (p t).2 - risk ℓ μ (p t).2|)
        ∂(parallelLaw μ κ m) ≤
      ENNReal.ofReal (Real.sqrt (2 * (σ : ℝ) ^ 2 / n * (m * ε + Real.log (2 * m)))) := by
  let D := sampleLaw μ n
  have dp : IsProbabilityMeasure D := by unfold D sampleLaw;infer_instance
  let J := D ⊗ₘ κ
  have jp : IsProbabilityMeasure J := by unfold J;infer_instance
  let R := J.map (obs ℓ)
  have fm := om (n:=n) ℓ hℓ
  have rp : IsProbabilityMeasure R := Measure.isProbabilityMeasure_map fm.aemeasurable
  have sub : HasSubgaussianMGF (gap ℓ μ) (σ^2/n) (R.fst.prod R.snd) := law μ hn ℓ hℓ κ σ hσ
  let Q := R.fst.prod R.snd
  have qp : IsProbabilityMeasure Q := by unfold Q;infer_instance
  let f := fun i (z : Fin m → (W → ℝ) × W) => gap ℓ μ (z i)
  have fm' (i) : Measurable (f i) := (GapLaw.meas ℓ μ).comp (measurable_pi_apply i)
  have sg (i) : HasSubgaussianMGF (f i) (σ^2/n) (copies Q m) := by
    have pr := measurePreserving_eval (fun _ : Fin m => Q) i
    apply HasSubgaussianMGF.of_map (X:=gap ℓ μ) (Y:=Function.eval i) pr.measurable.aemeasurable
    rw [copies,pr.map_eq]
    exact sub
  have hk : klDiv (copies R m) (copies Q m) ≤ ENNReal.ofReal (m*ε) := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
    exact (tensor R Q m).trans (mul_le_mul_of_nonneg_left hε bot_le)
  have h := KLTransfer.maximum hm f fm' sg _ hk (by positivity)
  have mm : Measurable (fun z => ⨆ i, ENNReal.ofReal |f i z|) :=
    Measurable.iSup fun i => (fm' i).abs.ennreal_ofReal
  have mv : Measurable (fun x : Fin m → (Fin n → Z) × W => fun i => obs ℓ (x i)) := by
    exact measurable_pi_lambda _ (fun i => fm.comp (measurable_pi_apply i))
  rw [show copies R m = _ from (applyCopies J (obs ℓ) fm m).symm,lintegral_map mm mv,
    NNReal.coe_div,NNReal.coe_pow,NNReal.coe_natCast] at h
  rw [mul_div_assoc]
  exact h

end
