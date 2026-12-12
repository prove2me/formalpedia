-- Prove2me | solution 1 for ExPostPrivacy.conditional_mgf_product
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:12:04.784357+00:00
-- url     : https://prove2.me/submissions/16847a49-79e7-476f-9b92-dd40cf4b7b53

import Definitions.hex_28.hex_07.Def_ExPostPrivacy_Martingales
open MeasureTheory ProbabilityTheory PrivInfoHier.Main ExPostPrivacy
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section
variable {X R Y : Type} [MeasurableSpace R] [MeasurableSpace Y]

private theorem first_law (P : Process X R Y) (A : RequestStrategy R Y) (x : X) :
    (interLaw P A x).map (fun w => w 0) = roundKernel P A x 0 isEmptyElim := by
  let m := roundKernel P A x 0 isEmptyElim
  let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) => R × Y)
  have hh : (interLaw P A x).map (Preorder.frestrictLe 0) = m.map e.symm := by
    unfold interLaw Kernel.trajMeasure
    rw [Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp]
  have he : e ∘ (Preorder.frestrictLe 0 : Path R Y → _) = fun w => w 0 := by
    funext w
    change w (default : Finset.Iic (0 : ℕ)).val = _
    congr 1
  rw [← he, ← Measure.map_map e.measurable (by fun_prop), hh]
  exact e.symm.map_symm_map

private def roundAvg (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (n : ℕ) (F : Path R Y → ℝ≥0∞) (w : Path R Y) :=
  ∫⁻ z, F (Function.update w n z) ∂roundKernel P A x n (fun i => w i.val)

private theorem round_disintegrate (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (n : ℕ) {F : Path R Y → ℝ≥0∞} (hF : Measurable F)
    (hdep : ∀ w w', (∀ i, i ≤ n → w i = w' i) → F w = F w') :
    (∫⁻ w, F w ∂interLaw P A x) =
      ∫⁻ w, roundAvg P A x n F w ∂interLaw P A x := by
  let μ := interLaw P A x
  have hμ : IsProbabilityMeasure μ := by unfold μ interLaw; infer_instance
  cases n with
  | zero =>
    let G := fun z : R × Y => F (fun _ => z)
    have hG : Measurable G := hF.comp (measurable_pi_lambda _ fun _ => measurable_id)
    have hG' : F = fun w => G (w 0) := funext fun w => hdep w _ (fun i hi => by
      rw [Nat.eq_zero_of_le_zero hi])
    have hK (w : Path R Y) : roundAvg P A x 0 F w =
        ∫⁻ z, G z ∂roundKernel P A x 0 isEmptyElim := by
      unfold roundAvg
      rw [show (fun i : Fin 0 => w i.val) = (isEmptyElim : Hist R Y 0) from Subsingleton.elim _ _]
      apply lintegral_congr
      intro z
      exact hdep _ _ (fun i hi => by rw [Nat.eq_zero_of_le_zero hi, Function.update_self])
    have : IsProbabilityMeasure (interLaw P A x) := hμ
    simp_rw [hK]
    rw [lintegral_const, measure_univ, mul_one, ← first_law P A x,
       lintegral_map hG (measurable_pi_apply 0), hG']
  | succ n =>
    let H := Finset.Iic n → R × Y
    let pre : Path R Y → H := Preorder.frestrictLe n
    have hpre : Measurable pre := measurable_pi_lambda _ fun i => measurable_pi_apply _
    let K := stepKernel P A x n
    have he : (μ.map pre) ⊗ₘ K = μ.map (fun w => (pre w, w (n+1))) :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ => R × Y) (κ := stepKernel P A x)
        (μ₀ := roundKernel P A x 0 isEmptyElim) (a := n)
    let fill := fun (p : H × (R × Y)) i => if hi : i ≤ n then
        p.1 ⟨i,Finset.mem_Iic.mpr hi⟩ else p.2
    have hf : Measurable fill := by
      apply measurable_pi_lambda
      intro i
      by_cases hi : i ≤ n
      · simp only [fill,dif_pos hi]
        exact (measurable_pi_apply _).comp measurable_fst
      · simp only [fill,dif_neg hi]
        exact measurable_snd
    let G := F ∘ fill
    have hG : Measurable G := hF.comp hf
    have hval (w : Path R Y) (z : R × Y) : G (pre w,z) = F (Function.update w (n+1) z) := by
      apply hdep
      intro i hi
      by_cases hl : i ≤ n
      · simp only [fill,dif_pos hl,Function.update_of_ne (show i ≠ n+1 by omega)]
        rfl
      · have : i = n+1 := by omega
        subst i
        simp [fill]
    have hEq := Measure.lintegral_compProd (μ := μ.map pre) (κ := K) hG
    rw [he, lintegral_map hG (hpre.prodMk (measurable_pi_apply _)),
      lintegral_map (Measurable.lintegral_kernel_prod_right' (κ := K) hG) hpre] at hEq
    simp_rw [hval,Function.update_eq_self] at hEq
    exact hEq

omit [MeasurableSpace R] [MeasurableSpace Y] in
private theorem context_update (w : Path R Y) (n : ℕ) (z : R × Y) :
    context n (Function.update w n z) = ((fun i => w i.val),z.1) := by
  apply Prod.ext
  · exact funext fun i => Function.update_of_ne i.isLt.ne _ _
  · simp [context]

end

theorem solution {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (l : (n : ℕ) → Hist R Y n × R → Y → ℝ)
    (hl : ∀ n, Measurable (Function.uncurry (l n)))
    (hs : ∀ n h, (∫⁻ y, ENNReal.ofReal (Real.exp (l n h y)) ∂(P.rule n h).law x) ≤ 1) :
    let ν := interLaw P A x
    let M := fun (n : ℕ) (w : Path R Y) =>
      Real.exp (∑ i ∈ Finset.range n, l i (context i w) (w i).2)
    ∀ n, Integrable (M n) ν ∧
      ∀ S : Set (Hist R Y n), MeasurableSet S →
        let E := {w : Path R Y | (fun i : Fin n => w i.val) ∈ S}
        (∫ w in E, M (n+1) w ∂ν) ≤ ∫ w in E, M n w ∂ν := by
  intro ν M
  have hν : IsProbabilityMeasure ν := by unfold ν interLaw; infer_instance
  let L := fun n w => ENNReal.ofReal (M n w)
  have hM (n : ℕ) : Measurable (M n) := by
    apply Measurable.exp
    apply Finset.measurable_fun_sum
    intro i _
    have hc : Measurable (context (R := R) (Y := Y) i) :=
      (measurable_pi_lambda _ (fun j => measurable_pi_apply j.val)).prodMk (measurable_pi_apply i).fst
    exact (hl i).comp (hc.prodMk (measurable_pi_apply i).snd)
  have hL (n : ℕ) : Measurable (L n) := (hM n).ennreal_ofReal
  have hdep (n : ℕ) (w v : Path R Y) (he : ∀ i, i < n → w i = v i) :
      L n w = L n v := by
    unfold L M
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    have hc : context i w = context i v :=
      Prod.ext (funext fun j => he j.val (j.isLt.trans h)) (congrArg Prod.fst (he i h))
    rw [hc,he i h]
  have hstep (n : ℕ) (S : Set (Hist R Y n)) (hS : MeasurableSet S) :
      let E := {w : Path R Y | (fun i : Fin n => w i.val) ∈ S}
      (∫⁻ w in E, L (n+1) w ∂ν) ≤ ∫⁻ w in E, L n w ∂ν := by
    intro E
    have hE : MeasurableSet E :=
      measurable_pi_lambda _ (fun i : Fin n => measurable_pi_apply i.val) hS
    have hm := (hL (n+1)).indicator hE
    have hprefix (w v : Path R Y) (he : ∀ i, i < n → w i = v i) :
        w ∈ E ↔ v ∈ E := by
      have hh : (fun j : Fin n => w j.val) = fun j : Fin n => v j.val :=
        funext fun j => he j.val j.isLt
      simp only [E,Set.mem_ofPred_eq,hh]
    have hd : ∀ w v, (∀ i, i ≤ n → w i = v i) →
        E.indicator (L (n+1)) w = E.indicator (L (n+1)) v := by
      intro w v he
      have hp := hprefix w v (fun i hi => he i hi.le)
      have h := hdep (n+1) w v (fun i hi => he i (Nat.le_of_lt_succ hi))
      by_cases hw : w ∈ E
      · simp [hw,hp.mp hw,h]
      · simp [hw,mt hp.mpr hw]
    rw [← lintegral_indicator hE, ← lintegral_indicator hE,
      round_disintegrate P A x n hm hd]
    apply lintegral_mono
    intro w
    have he (z : R × Y) : Function.update w n z ∈ E ↔ w ∈ E :=
      hprefix _ _ (fun _i hi => Function.update_of_ne hi.ne _ _)
    by_cases hw : w ∈ E
    · have hnew (z : R × Y) : E.indicator (L (n+1)) (Function.update w n z) =
          L n w * ENNReal.ofReal (Real.exp (l n ((fun i => w i.val),z.1) z.2)) := by
        rw [Set.indicator_of_mem ((he z).mpr hw)]
        have hz := hdep n (Function.update w n z) w (fun _i hi => Function.update_of_ne hi.ne _ _)
        unfold L M at hz ⊢
        rw [Finset.sum_range_succ, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
          hz,context_update,Function.update_self]
      rw [Set.indicator_of_mem hw]
      have := A.isMarkov n
      unfold roundAvg roundKernel
      rw [Kernel.lintegral_compProd _ _ _
        (f := fun z => E.indicator (L (n+1)) (Function.update w n z))
        (hm.comp (measurable_update w))]
      simp_rw [hnew]
      refine le_trans ?_ (show
        (∫⁻ _r, L n w ∂A.kernel n (fun i => w i.val)) ≤ L n w by simp)
      apply lintegral_mono
      intro r
      dsimp only
      rw [lintegral_const_mul' (L n w)
        (fun y => ENNReal.ofReal (Real.exp (l n ((fun i => w i.val),r) y))) ENNReal.ofReal_ne_top]
      exact (mul_le_mul_right (hs n ((fun i => w i.val),r)) _).trans_eq (mul_one _)
    · have hr (z : R × Y) := mt (he z).mp hw
      unfold roundAvg
      simp [hw,hr]
  have hbound (n : ℕ) : (∫⁻ w, L n w ∂ν) ≤ 1 := by
    induction n with
    | zero => simp [L,M]
    | succ n ih =>
      have h := hstep n Set.univ MeasurableSet.univ
      simp only [Set.mem_univ,Set.ofPred_true,Measure.restrict_univ] at h
      exact h.trans ih
  have hnn (n : ℕ) (μ : Measure (Path R Y)) : 0 ≤ᵐ[μ] M n :=
    Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le)
  intro n
  refine ⟨⟨(hM n).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (hnn n ν)).mpr
    (lt_of_le_of_lt (hbound n) ENNReal.one_lt_top)⟩,?_⟩
  intro S hS E
  rw [integral_eq_lintegral_of_nonneg_ae (hnn (n+1) _) (hM _).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (hnn n _) (hM _).aestronglyMeasurable]
  apply ENNReal.toReal_mono _ (hstep n S hS)
  exact ne_top_of_le_ne_top ENNReal.one_ne_top ((setLIntegral_le_lintegral E _).trans (hbound n))
