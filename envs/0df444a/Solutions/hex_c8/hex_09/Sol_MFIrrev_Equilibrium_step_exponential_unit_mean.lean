-- Prove2me | solution 1 for MFIrrev.Equilibrium.step_exponential_unit_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:47:21.533237+00:00
-- url     : https://prove2.me/submissions/265fbcde-c603-48dc-951a-2b323fa5f026

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrevSTEP
open MFIrrev.Equilibrium

section General
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- `X ⊥ Y` and `(X,Y) ⊥ Z` give `X ⊥ (Y,Z)` (σ-algebra form). -/
lemma indep_triple [IsProbabilityMeasure μ] {mX mY mZ : MeasurableSpace Ω}
    (hX : mX ≤ mΩ) (hY : mY ≤ mΩ) (hZ : mZ ≤ mΩ)
    (h1 : Indep mX mY μ) (h2 : Indep (mX ⊔ mY) mZ μ) : Indep mX (mY ⊔ mZ) μ := by
  set p2 : Set (Set Ω) := {T | ∃ G H, MeasurableSet[mY] G ∧ MeasurableSet[mZ] H ∧ T = G ∩ H}
    with hp2
  have hpi2 : IsPiSystem p2 := by
    rintro _ ⟨G, H, hG, hH, rfl⟩ _ ⟨G', H', hG', hH', rfl⟩ _
    exact ⟨G ∩ G', H ∩ H', hG.inter hG', hH.inter hH', by ext; simp; tauto⟩
  have hgen2 : mY ⊔ mZ = MeasurableSpace.generateFrom p2 := by
    apply le_antisymm
    · refine sup_le (fun G hG => ?_) (fun H hH => ?_)
      · exact MeasurableSpace.measurableSet_generateFrom ⟨G, univ, hG, MeasurableSet.univ, by simp⟩
      · exact MeasurableSpace.measurableSet_generateFrom ⟨univ, H, MeasurableSet.univ, hH, by simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨G, H, hG, hH, rfl⟩
      exact (le_sup_left (a := mY) (b := mZ) _ hG).inter (le_sup_right (a := mY) (b := mZ) _ hH)
  refine IndepSets.indep hX (sup_le hY hZ) (@MeasurableSpace.isPiSystem_measurableSet Ω mX) hpi2
    (@MeasurableSpace.generateFrom_measurableSet Ω mX).symm hgen2 ?_
  rw [IndepSets_iff]
  rintro E _ hE ⟨G, H, hG, hH, rfl⟩
  have hEG : MeasurableSet[mX ⊔ mY] (E ∩ G) :=
    (le_sup_left (a := mX) (b := mY) _ hE).inter (le_sup_right (a := mX) (b := mY) _ hG)
  have hG' : MeasurableSet[mX ⊔ mY] G := le_sup_right (a := mX) (b := mY) _ hG
  rw [← Set.inter_assoc, (Indep_iff _ _ _).1 h2 _ _ hEG hH, (Indep_iff _ _ _).1 h1 _ _ hE hG,
    (Indep_iff _ _ _).1 h2 _ _ hG' hH, mul_assoc]

/-- the σ-algebra of null sets is trivial -/
lemma nullSets_trivial [IsProbabilityMeasure μ] (M : Set Ω)
    (hM : MeasurableSet[MeasurableSpace.generateFrom {A | MeasurableSet[mΩ] A ∧ μ A = 0}] M) :
    MeasurableSet[mΩ] M ∧ (μ M = 0 ∨ μ Mᶜ = 0) := by
  induction M, hM using MeasurableSpace.generateFrom_induction with
  | hC t ht => exact ⟨ht.1, Or.inl ht.2⟩
  | empty => exact ⟨MeasurableSet.empty, Or.inl measure_empty⟩
  | compl t _ ih => exact ⟨ih.1.compl, ih.2.symm.imp id (by rw [compl_compl]; exact id)⟩
  | iUnion f _ ih =>
    refine ⟨MeasurableSet.iUnion fun n => (ih n).1, ?_⟩
    by_cases h : ∃ n, μ (f n)ᶜ = 0
    · obtain ⟨n, hn⟩ := h
      right
      exact measure_mono_null (compl_subset_compl.2 (subset_iUnion f n)) hn
    · push Not at h
      left
      exact measure_iUnion_null fun n => ((ih n).2.resolve_right (h n))

lemma indep_nullSets [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ) :
    Indep m (MeasurableSpace.generateFrom {A | MeasurableSet[mΩ] A ∧ μ A = 0}) μ := by
  rw [Indep_iff]
  intro E M hE hM
  obtain ⟨hMm, h | h⟩ := nullSets_trivial (mΩ := mΩ) M hM
  · rw [h, mul_zero]; exact measure_mono_null Set.inter_subset_right h
  · have h1 : μ M = 1 := by
      rw [← prob_compl_eq_zero_iff hMm]; exact h
    rw [measure_inter_conull h, h1, mul_one]

/-- conditioning on an event of the second σ-algebra preserves independence -/
lemma indep_cond [IsProbabilityMeasure μ] {m1 m2 : MeasurableSpace Ω} (h1 : m1 ≤ mΩ)
    (h2 : m2 ≤ mΩ) (h : Indep m1 m2 μ) {A : Set Ω} (hA : MeasurableSet[m2] A) (hA0 : μ A ≠ 0) :
    Indep m1 m2 (μ[|A]) ∧ ∀ E, MeasurableSet[m1] E → μ[E|A] = μ E := by
  have hAm : MeasurableSet[mΩ] A := h2 _ hA
  have hfin : μ A ≠ ⊤ := measure_ne_top _ _
  have hE : ∀ E, MeasurableSet[m1] E → μ[E|A] = μ E := by
    intro E hE
    rw [cond_apply hAm, Set.inter_comm, (Indep_iff _ _ _).1 h _ _ hE hA, mul_comm (μ E),
      ← mul_assoc, ENNReal.inv_mul_cancel hA0 hfin, one_mul]
  refine ⟨?_, hE⟩
  rw [Indep_iff]
  intro E G hEm hGm
  rw [hE E hEm, cond_apply hAm, cond_apply hAm]
  have : A ∩ (E ∩ G) = E ∩ (G ∩ A) := by ext; simp; tauto
  rw [this, (Indep_iff _ _ _).1 h _ _ hEm (hGm.inter hA), Set.inter_comm G A]
  ring

end General


lemma comap_comp_le {α β γ : Type*} [mβ : MeasurableSpace β] [mγ : MeasurableSpace γ]
    (F : α → β) (g : β → γ) (hg : Measurable g) :
    MeasurableSpace.comap (g ∘ F) mγ ≤ MeasurableSpace.comap F mβ := by
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hg.comap_le

section Setting
variable {m : Params} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {S : Setting Ω}

lemma B_meas (hS : IsSetting m P S) (r : ℝ≥0) : Measurable (S.B r) := by
  haveI : P.IsComplete := hS.2.1
  exact aemeasurable_iff_measurable.1 (hS.2.2.1.toIsPreBrownianReal.aemeasurable r)

lemma eps_meas (hS : IsSetting m P S) (r : ℝ≥0) : Measurable (S.ε r) :=
  (hS.2.2.2.1.1 r).mono (S.ℱ.le r) le_rfl

lemma B_adapted (hS : IsSetting m P S) (r : ℝ≥0) : Measurable[S.ℱ r] (S.B r) := by
  refine Measurable.of_comap_le ?_
  rw [hS.2.2.2.2.2.2.1 r]
  exact le_sup_of_le_left (le_iSup₂_of_le (f := fun s (_ : s ≤ r) =>
    MeasurableSpace.comap (S.B s) inferInstance ⊔ MeasurableSpace.comap (S.ε s) inferInstance)
    r le_rfl le_sup_left)

/-- σ-algebra of the increment -/
def mXd (S : Setting Ω) (s u : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => S.B u ω - S.B s ω) inferInstance
/-- σ-algebra of the Brownian past -/
def mYd (S : Setting Ω) (s : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (r : Iic s) => S.B r ω) inferInstance
/-- σ-algebra of the chain path -/
def mZd (S : Setting Ω) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (r : ℝ≥0) => S.ε r ω) inferInstance
/-- null sets -/
def nullD (P : Measure Ω) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {A | MeasurableSet[mΩ] A ∧ P A = 0}

/-- the Brownian increment after `s` is independent of `𝓕_s` -/
lemma incr_indep (hS : IsSetting m P S) {s u : ℝ≥0} (hsu : s ≤ u) :
    Indep (mXd S s u) (S.ℱ s) P := by
  haveI : IsProbabilityMeasure P := hS.1
  have hB := hS.2.2.1
  have hind := hS.2.2.2.2.2.1
  have hF := hS.2.2.2.2.2.2.1
  have Bm := B_meas hS
  have εm := eps_meas hS
  have Dm : Measurable (fun ω => S.B u ω - S.B s ω) := (Bm u).sub (Bm s)
  have Ym : Measurable (fun ω (r : Iic s) => S.B r ω) := measurable_pi_lambda _ fun r => Bm r
  have Em : Measurable (fun ω (r : ℝ≥0) => S.ε r ω) := measurable_pi_lambda _ fun r => εm r
  have hX : mXd S s u ≤ mΩ := Dm.comap_le
  have hYle : mYd S s ≤ mΩ := Ym.comap_le
  have hZle : mZd S ≤ mΩ := Em.comap_le
  -- `D ⊥ Y` by the weak Markov property
  have h1 : Indep (mXd S s u) (mYd S s) P := by
    have hsh := hB.toIsPreBrownianReal.indepFun_shift s
    rw [IndepFun_iff_Indep] at hsh
    refine indep_of_indep_of_le_left hsh ?_
    have : (fun ω => S.B u ω - S.B s ω) = fun ω =>
        (fun ω t => S.B (s + t) ω - S.B s ω) ω (u - s) := by
      funext ω; simp only [add_tsub_cancel_of_le hsu]
    unfold mXd
    rw [this]
    exact comap_comp_le (fun ω t => S.B (s + t) ω - S.B s ω) (fun f : ℝ≥0 → ℝ => f (u - s))
      (measurable_pi_apply _)
  -- `(D, Y) ⊥ ε`, since `B ⊥ ε`
  have h2 : Indep (mXd S s u ⊔ mYd S s) (mZd S) P := by
    rw [IndepFun_iff_Indep] at hind
    refine indep_of_indep_of_le_left hind (sup_le ?_ ?_)
    · exact comap_comp_le (fun ω (t : ℝ≥0) => S.B t ω) (fun f : ℝ≥0 → ℝ => f u - f s)
        ((measurable_pi_apply u).sub (measurable_pi_apply s))
    · exact comap_comp_le (fun ω (t : ℝ≥0) => S.B t ω) (fun (f : ℝ≥0 → ℝ) (r : Iic s) => f r)
        (measurable_pi_lambda _ fun r => measurable_pi_apply (r : ℝ≥0))
  have hT := indep_triple hX hYle hZle h1 h2
  have hNle : nullD P ≤ mΩ := MeasurableSpace.generateFrom_le fun A hA => hA.1
  have hT2 := indep_triple hX (sup_le hYle hZle) hNle hT
    (indep_nullSets (μ := P) _ (sup_le hX (sup_le hYle hZle)))
  refine indep_of_indep_of_le_right hT2 ?_
  rw [hF s]
  refine sup_le (iSup₂_le fun r hr => sup_le ?_ ?_) le_sup_right
  · refine le_trans ?_ (le_sup_left (a := mYd S s ⊔ mZd S))
    refine le_trans ?_ (le_sup_left (a := mYd S s))
    exact comap_comp_le (fun ω (r' : Iic s) => S.B r' ω) (fun f : Iic s → ℝ => f ⟨r, hr⟩)
      (measurable_pi_apply _)
  · refine le_trans ?_ (le_sup_left (a := mYd S s ⊔ mZd S))
    refine le_trans ?_ (le_sup_right (a := mYd S s))
    exact comap_comp_le (fun ω (r' : ℝ≥0) => S.ε r' ω) (fun f : ℝ≥0 → Fin 2 => f r)
      (measurable_pi_apply _)


/-- Gaussian exponential identity -/
lemma gauss_exp (c : ℝ) (v : ℝ≥0) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (c * x - 1 / 2 * c ^ 2 * v)) ∂(gaussianReal 0 v) = 1 := by
  have hi : Integrable (fun x => Real.exp (c * x) * Real.exp (-(1 / 2 * c ^ 2 * v)))
      (gaussianReal 0 v) := (integrable_exp_mul_gaussianReal c).mul_const _
  have e : ∀ x, Real.exp (c * x - 1 / 2 * c ^ 2 * v)
      = Real.exp (c * x) * Real.exp (-(1 / 2 * c ^ 2 * v)) := fun x => by
    rw [← Real.exp_add]; ring_nf
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => by positivity),
    integral_mul_const]
  have hm : ∫ x, Real.exp (c * x) ∂(gaussianReal 0 v) = Real.exp (0 * c + v * c ^ 2 / 2) := by
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) c
    rw [← this]; rfl
  rw [hm, ← Real.exp_add]
  have : 0 * c + (v : ℝ) * c ^ 2 / 2 + -(1 / 2 * c ^ 2 * v) = 0 := by ring
  rw [this, Real.exp_zero, ENNReal.ofReal_one]

/-- the conditioning event -/
lemma A_meas (hS : IsSetting m P S) (i : Fin 2) (s : ℝ≥0) :
    MeasurableSet[S.ℱ s] (S.ε 0 ⁻¹' {i}) :=
  S.ℱ.mono (zero_le : (0 : ℝ≥0) ≤ s) _ ((hS.2.2.2.1.1 0) (measurableSet_singleton i))

lemma incr_indep_cond (hS : IsSetting m P S) (i : Fin 2) {s u : ℝ≥0} (hsu : s ≤ u) :
    Indep (mXd S s u) (S.ℱ s) (Pcond P S i) ∧
      (Pcond P S i).map (fun ω => S.B u ω - S.B s ω) = gaussianReal 0 (nndist (u : ℝ) s) := by
  have : IsProbabilityMeasure P := hS.1
  have hD : Measurable (fun ω => S.B u ω - S.B s ω) := (B_meas hS u).sub (B_meas hS s)
  obtain ⟨h1, h2⟩ := indep_cond hD.comap_le (S.ℱ.le s) (incr_indep hS hsu) (A_meas hS i s)
    (hS.2.2.2.2.1 i).ne'
  refine ⟨h1, ?_⟩
  have hlaw := (hS.2.2.1.toIsPreBrownianReal.hasLaw_sub u s).map_eq
  refine Eq.trans ?_ hlaw
  ext E hE
  rw [Measure.map_apply hD hE, show S.B u - S.B s = fun ω => S.B u ω - S.B s ω from rfl,
    Measure.map_apply hD hE]
  exact h2 _ ⟨E, hE, rfl⟩

end Setting


section Main
variable {m : Params} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {S : Setting Ω}

/-- dyadic grid point -/
noncomputable def tk (t : ℝ≥0) (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) * t / (2 : ℝ≥0) ^ n

lemma tk_mono (t : ℝ≥0) (n : ℕ) {k j : ℕ} (h : k ≤ j) : tk t n k ≤ tk t n j := by
  unfold tk; gcongr

lemma tk_succ (t : ℝ≥0) (n k : ℕ) : tk t n (k + 1) = ((k : ℝ≥0) + 1) * t / (2 : ℝ≥0) ^ n := by
  unfold tk; push_cast; rfl

lemma tk_nndist (t : ℝ≥0) (n k : ℕ) :
    ((nndist (tk t n (k + 1) : ℝ) (tk t n k) : ℝ≥0) : ℝ) = (t : ℝ) / 2 ^ n := by
  rw [coe_nndist, Real.dist_eq]
  have e : (tk t n (k + 1) : ℝ) - tk t n k = (t : ℝ) / 2 ^ n := by
    unfold tk; push_cast; ring
  rw [e, abs_of_nonneg (by positivity)]

/-- increments -/
noncomputable def Dk (S : Setting Ω) (t : ℝ≥0) (n k : ℕ) (ω : Ω) : ℝ :=
  S.B (tk t n (k + 1)) ω - S.B (tk t n k) ω

/-- partial log-exponential -/
noncomputable def Lf (S : Setting Ω) (t : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range j, (a k ω * Dk S t n k ω - 1 / 2 * a k ω ^ 2 * ((t : ℝ) / 2 ^ n))

lemma Lf_meas (hS : IsSetting m P S) (t : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ)
    (ha : ∀ k : ℕ, k < 2 ^ n → Measurable[S.ℱ ((k : ℝ≥0) * t / (2 : ℝ≥0) ^ n)] (a k))
    (j : ℕ) (hj : j ≤ 2 ^ n) : Measurable[S.ℱ (tk t n j)] (Lf S t n a j) := by
  unfold Lf
  refine Finset.measurable_sum _ fun k hk => ?_
  have hkj : k < j := Finset.mem_range.1 hk
  have hak : Measurable[S.ℱ (tk t n j)] (a k) :=
    (ha k (lt_of_lt_of_le hkj hj)).mono (S.ℱ.mono (tk_mono t n hkj.le)) le_rfl
  have hD : Measurable[S.ℱ (tk t n j)] (Dk S t n k) := by
    unfold Dk
    exact ((B_adapted hS _).mono (S.ℱ.mono (tk_mono t n hkj)) le_rfl).sub
      ((B_adapted hS _).mono (S.ℱ.mono (tk_mono t n hkj.le)) le_rfl)
  exact (hak.mul hD).sub ((hak.pow_const 2).const_mul _ |>.mul_const _)

lemma step_ind (hS : IsSetting m P S) (i : Fin 2) (t : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ)
    (ha : ∀ k : ℕ, k < 2 ^ n → Measurable[S.ℱ ((k : ℝ≥0) * t / (2 : ℝ≥0) ^ n)] (a k)) :
    ∀ j, j ≤ 2 ^ n → ∫⁻ ω, ENNReal.ofReal (Real.exp (Lf S t n a j ω)) ∂(Pcond P S i) = 1 := by
  haveI : IsProbabilityMeasure P := hS.1
  haveI : IsProbabilityMeasure (Pcond P S i) := cond_isProbabilityMeasure (hS.2.2.2.2.1 i).ne'
  intro j
  induction j with
  | zero => intro _; simp [Lf]
  | succ j ih =>
    intro hj
    have hj' : j < 2 ^ n := hj
    obtain ⟨hInd, hLaw⟩ := incr_indep_cond hS i (tk_mono t n (Nat.le_succ j))
    set W : Ω → ℝ × ℝ := fun ω => (Lf S t n a j ω, a j ω) with hWdef
    have hWm : Measurable[S.ℱ (tk t n j)] W := (Lf_meas hS t n a ha j hj'.le).prodMk (ha j hj')
    have hW : Measurable W := hWm.mono (S.ℱ.le _) le_rfl
    have hDm : Measurable (Dk S t n j) := (B_meas hS _).sub (B_meas hS _)
    have hIF : IndepFun W (Dk S t n j) (Pcond P S i) := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left hInd.symm hWm.comap_le
    have hprod := (indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable hDm.aemeasurable).1 hIF
    set G : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp p.1.1) *
      ENNReal.ofReal (Real.exp (p.1.2 * p.2 - 1 / 2 * p.1.2 ^ 2 * ((t : ℝ) / 2 ^ n))) with hG
    have hGm : Measurable G := by
      simp only [hG]
      fun_prop
    have hpt : ∀ ω, ENNReal.ofReal (Real.exp (Lf S t n a (j + 1) ω)) = G (W ω, Dk S t n j ω) := by
      intro ω
      simp only [hG, hWdef, Lf, Finset.sum_range_succ]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      try (congr 2; ring)
    haveI : IsProbabilityMeasure ((Pcond P S i).map (Dk S t n j)) :=
      Measure.isProbabilityMeasure_map hDm.aemeasurable
    haveI : IsProbabilityMeasure ((Pcond P S i).map W) := Measure.isProbabilityMeasure_map hW.aemeasurable
    have hv : ((t : ℝ) / 2 ^ n) = ((nndist (tk t n (j + 1) : ℝ) (tk t n j) : ℝ≥0) : ℝ) :=
      (tk_nndist t n j).symm
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (Lf S t n a (j + 1) ω)) ∂(Pcond P S i)
        = ∫⁻ ω, G ((fun ω => (W ω, Dk S t n j ω)) ω) ∂(Pcond P S i) := lintegral_congr hpt
      _ = ∫⁻ p, G p ∂((Pcond P S i).map (fun ω => (W ω, Dk S t n j ω))) :=
          (lintegral_map hGm (hW.prodMk hDm)).symm
      _ = ∫⁻ p, G p ∂(((Pcond P S i).map W).prod ((Pcond P S i).map (Dk S t n j))) := by
          rw [hprod]
      _ = ∫⁻ w, ∫⁻ d, G (w, d) ∂((Pcond P S i).map (Dk S t n j)) ∂((Pcond P S i).map W) :=
          lintegral_prod _ hGm.aemeasurable
      _ = ∫⁻ w, ENNReal.ofReal (Real.exp w.1) ∂((Pcond P S i).map W) := by
          apply lintegral_congr
          intro w
          simp only [hG]
          rw [lintegral_const_mul _ (by fun_prop), show (Dk S t n j) =
            fun ω => S.B (tk t n (j + 1)) ω - S.B (tk t n j) ω from rfl, hLaw, hv,
            gauss_exp, mul_one]
      _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (W ω).1) ∂(Pcond P S i) :=
          lintegral_map (by fun_prop) hW
      _ = 1 := ih hj'.le

end Main

end MFIrrevSTEP

open MeasureTheory ProbabilityTheory Filter Set MFIrrev.Equilibrium in
theorem solution (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) (i : Fin 2) (t : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ)
    (ha : ∀ k : ℕ, k < 2 ^ n → Measurable[S.ℱ ((k : ℝ≥0) * t / (2 : ℝ≥0) ^ n)] (a k)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (EthierKurtz.itoStepSum S.B t n a ω
      - (1 / 2) * ∑ k ∈ Finset.range (2 ^ n), a k ω ^ 2 * ((t : ℝ) / 2 ^ n))) ∂(Pcond P S i) = 1 := by
  have e : ∀ ω, EthierKurtz.itoStepSum S.B t n a ω
      - (1 / 2) * ∑ k ∈ Finset.range (2 ^ n), a k ω ^ 2 * ((t : ℝ) / 2 ^ n)
      = MFIrrevSTEP.Lf S t n a (2 ^ n) ω := by
    intro ω
    unfold EthierKurtz.itoStepSum MFIrrevSTEP.Lf MFIrrevSTEP.Dk
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MFIrrevSTEP.tk_succ]
    unfold MFIrrevSTEP.tk
    ring
  simp_rw [e]
  exact MFIrrevSTEP.step_ind hS i t n a ha (2 ^ n) le_rfl
