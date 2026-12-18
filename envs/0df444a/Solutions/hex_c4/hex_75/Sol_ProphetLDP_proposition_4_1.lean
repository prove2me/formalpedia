-- Prove2me | solution 1 for ProphetLDP.proposition_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:38:47.347483+00:00
-- url     : https://prove2.me/submissions/a9e83df8-076f-4c3c-b582-46718c491f20

import Theorems.hex_80.hex_9f.Thm_ProphetLDP_proposition_4_3
import Theorems.hex_c9.hex_b9.Thm_ProphetLDP_firstTrue_reward
import Theorems.hex_bf.hex_23.Thm_ProphetLDP_firstTrue_isStoppingRule
open MeasureTheory ProbabilityTheory ProphetLDP
open scoped NNReal ENNReal
private def shift {n : ℕ} (t : WithTop (Fin (n+1))) : WithTop (Fin n) :=
  t.elim ⊤ (Fin.cases ⊤ (fun j => ↑j))

private lemma shift_hit {n : ℕ} (t : WithTop (Fin (n+1))) (i : Fin n) :
    shift t = ↑i ↔ t = ↑i.succ := by
  induction t with
  | top => change (⊤ : WithTop (Fin n)) = ↑i ↔ (⊤ : WithTop (Fin (n+1))) = ↑i.succ; simp
  | coe k =>
    cases k using Fin.cases with
    | zero => change (⊤ : WithTop (Fin n)) = ↑i ↔ ((0:Fin (n+1)) : WithTop (Fin (n+1))) = ↑i.succ; simp
    | succ j => change (↑j : WithTop (Fin n)) = ↑i ↔ (↑j.succ : WithTop (Fin (n+1))) = ↑i.succ; simp

private lemma head_event {n : ℕ} {S O : Type*} [MeasurableSpace O] (g : S → O)
    (τ : (Fin (n+1) → S) → WithTop (Fin (n+1)))
    (hτ : IsStoppingRule (fun i ω => g (ω i)) τ) :
    ∃ D : Set O, MeasurableSet D ∧ ∀ ω, τ ω = ↑(0 : Fin (n+1)) ↔ g (ω 0) ∈ D := by
  have he := hτ 0
  have hle : obsUpTo (fun i (ω : Fin (n+1) → S) => g (ω i)) 0 ≤
      MeasurableSpace.comap (fun ω : Fin (n+1) → S => g (ω 0)) inferInstance := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    obtain rfl := nonpos_iff_eq_zero.mp hj
    exact le_rfl
  obtain ⟨D, hD, hd⟩ := hle _ he
  exact ⟨D,hD, fun ω => (Set.ext_iff.mp hd ω).symm⟩

private lemma tail_rule {n : ℕ} {S O : Type*} [MeasurableSpace O] (g : S → O)
    (τ : (Fin (n+1) → S) → WithTop (Fin (n+1)))
    (hτ : IsStoppingRule (fun i ω => g (ω i)) τ) (a : S) :
    IsStoppingRule (fun i ω => g (ω i)) (fun ω : Fin n → S => shift (τ (Fin.cons a ω))) := by
  intro i
  simp only [shift_hit]
  have he := hτ i.succ
  have hm : MeasurableSpace.comap (Fin.cons a) (obsUpTo (fun j (ω : Fin (n+1) → S) => g (ω j)) i.succ)
      ≤ obsUpTo (fun j (ω : Fin n → S) => g (ω j)) i := by
    unfold obsUpTo
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup_le fun j => iSup_le fun hj => ?_
    cases j using Fin.cases with
    | zero =>
      apply Measurable.comap_le
      exact measurable_const (a := g a)
    | succ j => exact le_iSup_of_le j (le_iSup_of_le (Fin.succ_le_succ_iff.mp hj) le_rfl)
  exact hm _ ⟨_,he,rfl⟩

private lemma stop_meas {n : ℕ} {S O : Type*} [MeasurableSpace S] [MeasurableSpace O]
    {g : S → O} (hg : Measurable g) {X : S → ℝ≥0} (hX : Measurable X)
    {τ : (Fin n → S) → WithTop (Fin n)} (hτ : IsStoppingRule (fun i ω => g (ω i)) τ) :
    Measurable (stopped (fun i ω => X (ω i)) τ) := by
  unfold stopped
  apply Finset.measurable_fun_sum
  intro i _
  apply Measurable.ite _ (measurable_coe_nnreal_ennreal.comp (hX.comp (measurable_pi_apply i))) measurable_const
  apply (show obsUpTo (fun j (ω : Fin n → S) => g (ω j)) i ≤ (inferInstance : MeasurableSpace (Fin n → S)) from ?_) _ (hτ i)
  exact iSup_le fun j => iSup_le fun _ => (hg.comp (measurable_pi_apply j)).comap_le

private lemma uncons_pay {n : ℕ} {S : Type*} (X : S → ℝ≥0)
    (τ : (Fin (n+1) → S) → WithTop (Fin (n+1))) (a : S) (u : Fin n → S) :
    stopped (fun j ω => X (ω j)) τ (Fin.cons a u) =
      if τ (Fin.cons a u) = ↑(0 : Fin (n+1)) then (X a : ℝ≥0∞) else
        stopped (fun j ω => X (ω j)) (fun ω => shift (τ (Fin.cons a ω))) u := by
  simp only [stopped,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,shift_hit]
  split <;> simp_all

open Classical in
private theorem bound {n : ℕ} {S O : Type*} [MeasurableSpace S] [MeasurableSpace O]
    {g : S → O} (hg : Measurable g) {X : S → ℝ≥0} (hX : Measurable X)
    (μ : Fin n → Measure S) [∀ i, IsProbabilityMeasure (μ i)]
    (v : ℕ → ℝ≥0∞) (step : ∀ (i : Fin n) (D : Set O), MeasurableSet D →
      (∫⁻ x, if g x ∈ D then (X x : ℝ≥0∞) else v (i.val+1) ∂μ i) ≤ v i.val)
    (τ : (Fin n → S) → WithTop (Fin n)) (hτ : IsStoppingRule (fun j ω => g (ω j)) τ) :
    (∫⁻ ω, stopped (fun j ω => X (ω j)) τ ω ∂Measure.pi μ) ≤ v 0 := by
  induction n generalizing v with
  | zero => simp [stopped]
  | succ n ih =>
    let ν : Fin n → Measure S := fun i => μ i.succ
    haveI (i : Fin n) : IsProbabilityMeasure (ν i) := inferInstanceAs (IsProbabilityMeasure (μ i.succ))
    obtain ⟨D,hD,hstop⟩ := head_event g τ hτ
    let f (p : S × (Fin n → S)) := stopped (fun j ω => X (ω j)) τ (Fin.cons p.1 p.2)
    have hm : Measurable f := by
      apply (stop_meas hg hX hτ).comp
      apply measurable_pi_lambda
      intro i
      cases i using Fin.cases with
      | zero => exact measurable_fst
      | succ j => exact (measurable_pi_apply j).comp measurable_snd
    apply le_trans _ (step 0 D hD)
    calc
      _ = ∫⁻ p, f p ∂(μ 0).prod (Measure.pi ν) := by
        have he := (measurePreserving_piFinSuccAbove μ 0).lintegral_map_equiv f
        simp [f,ν,MeasurableEquiv.piFinSuccAbove,Fin.zero_succAbove] at he ⊢
        convert! he.symm using 1
      _ ≤ _ := by
        rw [lintegral_prod f hm.aemeasurable]
        apply lintegral_mono
        intro a
        simp only [f, uncons_pay, hstop, Fin.cons_zero]
        by_cases ha : g a ∈ D
        · simp [ha]
        · simp only [ha, if_false]
          exact ih ν (fun j => v (j+1)) (fun i => step i.succ) _ (tail_rule g τ hτ a)

private lemma phi_bound (ε : ℝ) (x w : ℝ≥0∞) : phi ε x w ≤ x+w := by
  have he := Real.exp_pos ε
  have h (a : ℝ) (ha : a ≤ 1 + Real.exp ε) :
      ENNReal.ofReal (a/(1+Real.exp ε)) ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal ((div_le_one (by linarith : 0 < 1 + Real.exp ε)).2 ha)
  calc
    phi ε x w ≤ 1 * max x w + 1 * min x w :=
      add_le_add (mul_le_mul_left (h (Real.exp ε) (by linarith)) _) (mul_le_mul_left (h 1 (by linarith)) _)
    _ = x+w := by rcases le_total x w with h|h <;> simp [h, add_comm]

private lemma recursion {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (F : Fin n → Measure ℝ≥0)
    (hF : InClass F) (j : ℕ) :
    Wseq ε F j ≠ ∞ ∧ calW ε F j = Wseq ε F j := by
  by_cases hj : j < n
  · let i : Fin n := ⟨j,hj⟩
    let w := Wseq ε F (j+1)
    obtain ⟨hw, hcal⟩ := recursion ε hε F hF (j+1)
    haveI : IsProbabilityMeasure (F i) := (hF i).1
    have hb : (∫⁻ x, phi ε x w ∂F i) ≤ mean (F i) + w := by
      calc
        _ ≤ ∫⁻ x : ℝ≥0, (x : ℝ≥0∞)+w ∂F i := lintegral_mono fun x => phi_bound ε x w
        _ = _ := by simp [lintegral_add_left measurable_coe_nnreal_ennreal, mean]
    have hp := proposition_4_3 ε hε (F i) (hF i) w.toNNReal
    rw [ENNReal.coe_toNNReal hw] at hp
    rw [Wseq, calW, dif_pos hj, dif_pos hj, hcal]
    exact ⟨(max_lt (max_lt (hF i).2.lt_top hw.lt_top) (hb.trans_lt (ENNReal.add_lt_top.mpr ⟨(hF i).2.lt_top,hw.lt_top⟩))).ne,
      hp.2.1.trans hp.2.2⟩
  · simp [Wseq, calW, hj]
termination_by n-j

private lemma int_input (F : Measure ℝ≥0) (hF : IsValueLaw F) : Integrable (fun x : ℝ≥0 => (x:ℝ)) F := by
  refine ⟨(by fun_prop : Measurable fun x : ℝ≥0 => (x:ℝ)).aestronglyMeasurable,?_⟩
  simpa [HasFiniteIntegral, Real.enorm_eq_ofReal_abs] using hF.2.lt_top

private lemma int_Xpair {Ω : Type*} [MeasurableSpace Ω] (F : Measure ℝ≥0) (hF : IsValueLaw F)
    (Q : Kernel ℝ≥0 Ω) [IsMarkovKernel Q] :
    Integrable (fun z : ℝ≥0 × Ω => (z.1:ℝ)) (F ⊗ₘ Q) := by
  haveI : IsProbabilityMeasure F := hF.1
  have h : MeasurePreserving Prod.fst (F ⊗ₘ Q) F := ⟨measurable_fst,Measure.fst_compProd _ _⟩
  exact h.integrable_comp_of_integrable (int_input F hF)


open Classical in
private lemma bit_reward {Ω : Type} [MeasurableSpace Ω] (D : Set Ω) (hD : MeasurableSet D) (w : ℝ≥0) (F : Measure ℝ≥0) (hF : IsValueLaw F) (Q : Kernel ℝ≥0 Ω) [IsMarkovKernel Q] :
    (∫⁻ x, ∫⁻ b : Ω, if b ∈ D then (x : ℝ≥0∞) else w ∂Q x ∂F) ≤
      ∫⁻ z, max (w : ℝ≥0∞) (ENNReal.ofReal (posteriorMean F Q z)) ∂(F ⊗ₘ Q) := by
  classical
  haveI : IsProbabilityMeasure F := hF.1
  let μ := F ⊗ₘ Q
  let m := MeasurableSpace.comap (Prod.snd : ℝ≥0 × Ω → Ω) inferInstance
  letI : MeasurableSpace (ℝ≥0 × Ω) := Prod.instMeasurableSpace
  let B := {z : ℝ≥0 × Ω | z.2 ∈ D}
  have hB : MeasurableSet[m] B := ⟨D,hD,rfl⟩
  have hm : m ≤ Prod.instMeasurableSpace := measurable_snd.comap_le
  have h0 : 0 ≤ᵐ[μ] (fun z : ℝ≥0 × Ω => (z.1:ℝ)) := ae_of_all _ fun z => z.1.2
  let Y := posteriorMean F Q
  have hY : Integrable Y μ := integrable_condExp
  have hY0 : 0 ≤ᵐ[μ] Y := condExp_nonneg h0
  have he : (∫⁻ z in B, (z.1 : ℝ≥0∞) ∂μ) = ∫⁻ z in B, ENNReal.ofReal (Y z) ∂μ := by
    have hx := ofReal_integral_eq_lintegral_ofReal (int_Xpair F hF Q).integrableOn (ae_restrict_of_ae h0 (s := B))
    have hy := ofReal_integral_eq_lintegral_ofReal (hY.integrableOn (s := B)) (ae_restrict_of_ae hY0)
    rw [← hy]
    erw [setIntegral_condExp hm (int_Xpair F hF Q) hB]
    simpa using hx.symm
  let g (z : ℝ≥0 × Ω) := if z.2 ∈ D then (z.1:ℝ≥0∞) else w
  have hg : Measurable g := Measurable.ite (hm _ hB) (measurable_coe_nnreal_ennreal.comp measurable_fst) measurable_const
  change (∫⁻ x, ∫⁻ b, g (x,b) ∂Q x ∂F) ≤ _
  rw [← Measure.lintegral_compProd hg]
  change (∫⁻ z, B.piecewise (fun z => (z.1 : ℝ≥0∞)) (fun _ => (w:ℝ≥0∞)) z ∂μ) ≤ _
  rw [lintegral_piecewise (hm _ hB), he, ← lintegral_piecewise (hm _ hB)]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ B <;> simp [Set.piecewise,hz,Y]



theorem solution (ε : ℝ) (he : 0 ≤ ε) {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : InClass F) :
    W ε F = calW ε F 0 := by
  classical
  rw [(recursion ε he F hF 0).2]
  let Q := fun i : Fin n => R ε (F i) (Wseq ε F (i.val+1))
  let τ := firstTrue (fun i (ω : Fin n → ℝ≥0 × Bool) => (ω i).2)
  have hQ : ∀ i, IsLDP ε (Q i) := by
    intro i
    have h := (proposition_4_3 ε he (F i) (hF i) (Wseq ε F (i.val+1)).toNNReal).1
    rwa [ENNReal.coe_toNNReal (recursion ε he F hF _).1] at h
  have hτ : IsStoppingRule (fun i (ω : Fin n → ℝ≥0 × Bool) => (ω i).2) τ := firstTrue_isStoppingRule _
  have hpay : stopValue F Q τ = Wseq ε F 0 := firstTrue_reward ε he F hF
  unfold W Wvec
  apply le_antisymm
  · refine iSup_le fun Ω => iSup_le fun m => iSup_le fun K => iSup_le fun hK => iSup_le fun T => iSup_le fun hT => ?_
    haveI (i : Fin n) : IsMarkovKernel (K i) := (hK i).1
    haveI (i : Fin n) : IsProbabilityMeasure (F i) := (hF i).1
    apply bound (g := Prod.snd) measurable_snd (X := Prod.fst) measurable_fst
      (fun i => F i ⊗ₘ K i) (Wseq ε F) _ T hT
    intro i D hD
    let w := (Wseq ε F (i.val+1)).toNNReal
    have hw : (w:ℝ≥0∞) = Wseq ε F (i.val+1) := ENNReal.coe_toNNReal (recursion ε he F hF _).1
    rw [← hw]
    rw [Measure.lintegral_compProd (f := fun z : ℝ≥0 × Ω => if z.2 ∈ D then (z.1:ℝ≥0∞) else w)
      (Measurable.ite (measurable_snd hD) (measurable_coe_nnreal_ennreal.comp measurable_fst) measurable_const)]
    have hopt := proposition_4_3 ε he (F i) (hF i) w
    calc
      _ ≤ J (F i) (K i) w := by simpa [J,max_comm] using bit_reward D hD w (F i) (hF i) (K i)
      _ ≤ oneStepSup ε (F i) w := le_iSup_of_le Ω (le_iSup_of_le m (le_iSup_of_le (K i) (le_iSup_of_le (hK i) le_rfl)))
      _ = _ := by rw [hopt.2.1,hopt.2.2,hw]; conv_rhs => rw [Wseq,dif_pos i.isLt]
  · exact le_iSup_of_le Bool (le_iSup_of_le _ (le_iSup_of_le Q (le_iSup_of_le hQ
      (le_iSup_of_le τ (le_iSup_of_le hτ hpay.ge)))))
