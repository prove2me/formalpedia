-- Prove2me | solution 2 for AgnGaussTomo.theorem_3_8
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-09T02:08:12.921937+00:00
-- url     : https://prove2.me/submissions/0b056701-f91e-4218-ac0e-960c5e9321f2

import Mathlib
import Definitions.hex_14.hex_bc.Def_AgnGaussTomo_grouped
import Definitions.hex_a1.hex_37.Def_AgnGaussTomo_opNorm
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
import Definitions.hex_93.hex_6a.Def_AgnGaussTomo_Succeeds
import Theorems.hex_3a.hex_e6.Thm_AgnGaussTomo_robust_iterative_seed_calibration
import Theorems.hex_a7.hex_7d.Thm_AgnGaussTomo_countable_gaussian_oracle
import Theorems.hex_13.hex_05.Thm_AgnGaussTomo_calibrated_pure_reconstruction
import Theorems.hex_ac.hex_9d.Thm_AgnGaussTomo_fockPOVM_tv_le_traceDist
import Theorems.hex_e3.hex_3a.Thm_BosonicResources_gaussian_measurement_law
import Theorems.hex_40.hex_70.Thm_BosonicLearn_traceDist_triangle
import Definitions.hex_37.hex_38.Def_OptGaussTomo_boseGauss
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_fa.hex_94.Def_AgnGaussTomo_IsGaussianPOVM
import Definitions.hex_8e.hex_cb.Def_AgnGaussTomo_LL
import Theorems.hex_ab.hex_81.Thm_AgnGaussTomo_adaptive_protocol_composition
import Theorems.hex_6f.hex_e9.Thm_AgnGaussTomo_proposition_3_15
import Theorems.hex_37.hex_26.Thm_AgnGaussTomo_pure_gaussian_continuation
import Theorems.hex_f2.hex_ed.Thm_AgnGaussTomo_pure_reference_infidelity_estimates
import Theorems.hex_66.hex_7d.Thm_AgnGaussTomo_trace_dist_pure_reference
import Theorems.hex_18.hex_18.Thm_BosonicResources_pure_covariance_realization

section
open Matrix BosonicLearn
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)

namespace AgnGaussTomo.GroupedCalibration
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Write a positive covariance and its inverse in the same orthonormal eigenbasis. -/
private theorem inverse_coordinates (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    ∃ (e : Matrix ι ι ℝ ≃⋆ₐ[ℝ] Matrix ι ι ℝ) (a : ι → ℝ),
      (∀ i, 0 < a i) ∧ e A = diagonal a ∧ e A⁻¹ = diagonal (fun i => (a i)⁻¹) ∧
      (∀ X, opNorm (e X) = opNorm X) ∧ (∀ X, (e X).PosSemidef ↔ X.PosSemidef) := by
  let u := hA.isHermitian.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) (star u)
  let a := hA.isHermitian.eigenvalues
  have ha (i) : 0 < a i := hA.eigenvalues_pos i
  have hdiag : e A = diagonal a := by
    simpa [e,u,a] using hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨e, a, ha, hdiag, ?_, ?_, ?_⟩
  · have hL : e A * e A⁻¹ = 1 := by
      rw [← map_mul, A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA.isUnit), map_one]
    have hR : e A * diagonal (fun i => (a i)⁻¹) = 1 := by
      rw [hdiag, diagonal_mul_diagonal]; simp [(ha _).ne']
    exact Matrix.right_inv_eq_right_inv hL hR
  · intro X
    change ‖e X‖ = ‖X‖
    simp only [e, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  · intro X
    rw [← Matrix.nonneg_iff_posSemidef, ← Matrix.nonneg_iff_posSemidef]
    exact ⟨fun h => by simpa using map_nonneg e.symm h, fun h => map_nonneg e h⟩

/-- A positive covariance dominates the identity after scaling by the inverse norm. -/
private theorem identity_le_invNorm_smul (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    1 ≤ opNorm A⁻¹ • A := by
  obtain ⟨e,a,ha,hA',hi,hn,hp⟩ := inverse_coordinates A hA
  apply le_iff.mpr
  apply (hp _).mp
  rw [map_sub, map_smul, map_one, hA']
  have hnorm : opNorm A⁻¹ = ‖fun i => (a i)⁻¹‖ := by
    rw [← hn A⁻¹, hi]; exact l2_opNorm_diagonal _
  rw [← diagonal_one (n := ι), ← diagonal_smul, diagonal_sub]
  apply PosSemidef.diagonal
  intro i
  have h := norm_le_pi_norm (fun j => (a j)⁻¹) i
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ha _)), ← hnorm] at h
  simpa [Pi.smul_apply, smul_eq_mul] using
    (sub_nonneg.mpr ((inv_le_iff_one_le_mul₀ (ha i)).mp h))

private def groupEquiv (n : ℕ) : (Fin n ⊕ Fin n) ≃ InterleavedQuadrature (Fin n) where
  toFun := groupIdx
  invFun i := if i.2 = 0 then Sum.inl i.1 else Sum.inr i.1
  left_inv i := by cases i <;> rfl
  right_inv i := by rcases i with ⟨j,k⟩; fin_cases k <;> rfl

theorem grouped_gaussian {n : ℕ} (π : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n))
    (hp : GaussianAt π.coefficients m V) :
    IsGaussianState π (m ∘ groupIdx) ((1 / 2 : ℝ) • grouped V) := by
  let e := groupEquiv n
  change GaussianAt π.coefficients (fun i => m (e (e.symm i)))
    (fun i j => 2 * ((1/2 : ℝ) * V (e (e.symm i)) (e (e.symm j))))
  simpa only [Equiv.apply_symm_apply, ← mul_assoc, one_div, mul_inv_cancel₀ (two_ne_zero' ℝ),
    one_mul] using hp

/-- In grouped coordinates, the inverse-norm promise makes the vacuum seed an
admissible initial seed for the adaptive calibration procedure. -/
theorem vacuum_seed_bound {n : ℕ} (π : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n))
    (hg : GaussianAt π.coefficients m V) (κ : ℝ) (hκ : opNorm V⁻¹ ≤ κ) :
    (κ • ((1/2 : ℝ) • grouped V) - (1/2 : ℝ) • 1).PosSemidef := by
  let e := groupEquiv n
  have hS := (BosonicResources.gaussian_overlap π π _ _ _ _
    (grouped_gaussian π m V hg) (grouped_gaussian π m V hg)).1
  have hX : (grouped V).PosDef := by
    simpa only [smul_smul, show (2 : ℝ) * (1/2) = 1 by norm_num, one_smul]
      using hS.smul (show 0 < (2 : ℝ) by norm_num)
  have hV : V.PosDef := by
    change (V.submatrix e e).PosDef at hX
    simpa using hX.submatrix e.symm.injective
  have hs : 1 ≤ κ • V := (identity_le_invNorm_smul V hV).trans
    (smul_le_smul_of_nonneg_right hκ hV.posSemidef.nonneg)
  have ht := (Matrix.le_iff.mp hs).submatrix e
  change (κ • V.submatrix e e - (1 : OscillatorCovariance (Fin n)).submatrix e e).PosSemidef at ht
  rw [Matrix.submatrix_one_equiv] at ht
  change (κ • ((1/2 : ℝ) • V.submatrix e e) - (1/2 : ℝ) • 1).PosSemidef
  convert ht.smul (show 0 ≤ (1/2 : ℝ) by norm_num) using 1
  module

end
end AgnGaussTomo.GroupedCalibration

/-! The conditional product law for a frozen final readout follows the published
adaptive calibration certificate. The final readout may depend on all calibration outcomes. -/

section
open MeasureTheory ProbabilityTheory BosonicLearn
open scoped ENNReal

namespace AgnGaussTomo.RobustReadout

abbrev Hist (O : Type) (N : ℕ) := Fin N → O

def takeHist {O : Type} {L t : ℕ} (h : L ≤ t) (x : Hist O t) : Hist O L :=
  fun i => x (Fin.castLE h i)

def lastHist {O : Type} (L M : ℕ) (x : Hist O (L+M)) : Hist O M :=
  fun i => x (Fin.natAdd L i)

lemma measurable_take {O : Type} [MeasurableSpace O] {L t : ℕ} (h : L ≤ t) :
    Measurable (takeHist (O := O) h) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

lemma measurable_last {O : Type} [MeasurableSpace O] (L M : ℕ) :
    Measurable (lastHist (O := O) L M) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

def snocHist {O : Type} {t : ℕ} (p : Hist O t × O) : Hist O (t+1) :=
  Fin.snoc (α := fun _ => O) p.1 p.2

lemma measurable_snoc {O : Type} [MeasurableSpace O] (t : ℕ) : Measurable (snocHist (O := O) (t := t)) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [snocHist] using (measurable_snd : Measurable (Prod.snd : Hist O t × O → O))
  · simp only [snocHist,Fin.snoc_castSucc]
    exact ((measurable_pi_apply (X := fun _ : Fin t => O) j).comp measurable_fst)

private lemma take_snoc {O : Type} (L k : ℕ) (b : Hist O (L+k)) (o : O) :
    takeHist (Nat.le_add_right L (k+1)) (snocHist (b,o)) = takeHist (Nat.le_add_right L k) b := by
  funext i
  change Fin.snoc (α := fun _ => O) b o (Fin.castSucc (Fin.castLE (Nat.le_add_right L k) i)) = _
  exact Fin.snoc_castSucc (α := fun _ => O) o _ _

private lemma last_snoc {O : Type} (L k : ℕ) (b : Hist O (L+k)) (o : O) :
    lastHist L (k+1) (snocHist (b,o)) = snocHist (lastHist L k b, o) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.snoc (α := fun _ => O) b o (Fin.last (L+k)) = Fin.snoc (α := fun _ => O) _ _ (Fin.last k)
    simp
  · change Fin.snoc (α := fun _ => O) b o (Fin.castSucc (Fin.natAdd L j)) = Fin.snoc (α := fun _ => O) _ _ (Fin.castSucc j)
    simp only [Fin.snoc_castSucc]
    rfl

lemma seq_probability {O : Type} [MeasurableSpace O] {N : ℕ}
    (κ : (t : Fin N) → Kernel (Hist O t) O) (hκ : ∀ t, IsMarkovKernel (κ t))
    (t : ℕ) (ht : t ≤ N) : IsProbabilityMeasure (sequentialLaw κ t ht) := by
  induction t with
  | zero => dsimp [sequentialLaw]; infer_instance
  | succ t ih =>
    have := ih (Nat.le_of_succ_le ht)
    have := hκ ⟨t,ht⟩
    exact Measure.isProbabilityMeasure_map (measurable_snoc t).aemeasurable

private lemma snoc_pi {O : Type} [MeasurableSpace O] (P : Measure O) [IsProbabilityMeasure P]
    (k : ℕ) (f : Hist O (k+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ b, ∫⁻ o, f (snocHist (b,o)) ∂P ∂Measure.pi (fun _ : Fin k => P)) =
    ∫⁻ x, f x ∂Measure.pi (fun _ : Fin (k+1) => P) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => O) (Fin.last k)
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => P) (Fin.last k)).symm
  have hm : ((P.prod (Measure.pi (fun _ : Fin k => P))).map e.symm) = _ := h.map_eq
  rw [← hm,lintegral_map hf e.symm.measurable]
  calc
    _ = ∫⁻ p, f (snocHist (p.2,p.1)) ∂(P.prod (Measure.pi fun _ : Fin k => P)) :=
      (lintegral_prod_symm' _ ((hf.comp (measurable_snoc k)).comp measurable_swap)).symm
    _ = _ := by
      apply lintegral_congr
      intro u
      simp [e,snocHist,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

/-- The law of a repeated final measurement is an iid statistical experiment conditional on its prefix. -/
theorem integral_repeated {O : Type} [MeasurableSpace O] {N : ℕ}
    (κ : (t : Fin N) → Kernel (Hist O t) O) (hκ : ∀ t, IsMarkovKernel (κ t))
    (L : ℕ) (hL : L ≤ N) (K : Kernel (Hist O L) O) [IsMarkovKernel K]
    (hpost : ∀ (t : Fin N) (h : L ≤ t) (x : Hist O t), κ t x = K (takeHist h x))
    (k : ℕ) (hk : L+k ≤ N) (f : Hist O L × Hist O k → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (takeHist (Nat.le_add_right L k) x,lastHist L k x) ∂sequentialLaw κ (L+k) hk) =
    ∫⁻ h, (∫⁻ y, f (h,y) ∂Measure.pi (fun _ : Fin k => K h)) ∂sequentialLaw κ L hL := by
  induction k with
  | zero =>
    apply lintegral_congr
    intro h
    rw [Measure.pi_of_empty (fun _ : Fin 0 => K h) (lastHist L 0 h), lintegral_dirac']
    · rfl
    · exact hf.comp measurable_prodMk_left
  | succ k ih =>
    let g (p : Hist O L × Hist O k) := ∫⁻ o, f (p.1,snocHist (p.2,o)) ∂K p.1
    have hinner : Measurable (fun p : (Hist O L × Hist O k) × O => f (p.1.1, snocHist (p.1.2,p.2))) :=
      hf.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snoc k).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hg : Measurable g := hinner.lintegral_kernel_prod_right' (κ := K.comap Prod.fst measurable_fst)
    have := seq_probability κ hκ (L+k) (by omega)
    have := hκ ⟨L+k,hk⟩
    have hb : Measurable (fun x : Hist O (L+(k+1)) => f (takeHist (Nat.le_add_right L (k+1)) x,lastHist L (k+1) x)) :=
      hf.comp ((measurable_take _).prodMk (measurable_last _ _))
    change (∫⁻ x, f _ ∂((sequentialLaw κ (L+k) _ ⊗ₘ κ ⟨L+k,hk⟩).map snocHist)) = _
    refine (lintegral_map hb (measurable_snoc (L+k))).trans ?_
    refine (Measure.lintegral_compProd (hb.comp (measurable_snoc (L+k)))).trans ?_
    simp only [Function.comp_apply, hpost ⟨L+k,hk⟩ (Nat.le_add_right L k)]
    refine Eq.trans (b := ∫⁻ x, g (takeHist (Nat.le_add_right L k) x,lastHist L k x) ∂sequentialLaw κ (L+k) (by omega)) ?_ ?_
    · apply lintegral_congr
      intro x
      apply lintegral_congr
      intro o
      rw [take_snoc L k x o,last_snoc L k x o]
    rw [ih (by omega) g hg]
    apply lintegral_congr
    intro h
    exact snoc_pi (K h) k (fun y => f (h,y)) (hf.comp measurable_prodMk_left)
end AgnGaussTomo.RobustReadout
end

section
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal

namespace AgnGaussTomo.RobustReadout

/-- Retain the prefix of a scheme and repeat its last measurement using that prefix. -/
noncomputable def repeatReadout {O : Type} [MeasurableSpace O] {n L : ℕ}
    (R : AdaptiveScheme n (L+1) O) (M : ℕ) : AdaptiveScheme n (L+M) O where
  povm t x := if h : (t:ℕ) < L then R.povm ⟨t,Nat.lt_succ_of_lt h⟩ x
    else R.povm (Fin.last L) (takeHist (le_of_not_gt h) x)
  round ρ t := if h : (t:ℕ) < L then R.round ρ ⟨t,Nat.lt_succ_of_lt h⟩
    else (R.round ρ (Fin.last L)).comap (takeHist (le_of_not_gt h)) (measurable_take _)
  round_markov ρ t := by
    split
    · exact R.round_markov ρ _
    · have := R.round_markov ρ (Fin.last L)
      infer_instance
  round_born ρ hρ t x := by
    split
    · exact R.round_born ρ hρ _ _
    · simp only [Kernel.comap_apply]
      exact R.round_born ρ hρ _ _

private lemma prefix_eq {O : Type} [MeasurableSpace O] {n L : ℕ}
    (R : AdaptiveScheme n (L+1) O) (M : ℕ) (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (t : ℕ) (ht : t ≤ L) :
    sequentialLaw ((repeatReadout R M).round ρ) t (ht.trans (Nat.le_add_right L M)) =
    sequentialLaw (R.round ρ) t (ht.trans (Nat.le_succ L)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [sequentialLaw]
    rw [ih (Nat.le_of_succ_le ht)]
    simp only [repeatReadout, dif_pos (show t<L by omega)]

theorem repeated_integral {O : Type} [MeasurableSpace O] {n L : ℕ}
    (R : AdaptiveScheme n (L+1) O) (M : ℕ) (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (f : Hist O L × Hist O M → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (takeHist (Nat.le_add_right L M) x,lastHist L M x) ∂transcriptLaw (repeatReadout R M) ρ) =
    ∫⁻ h, (∫⁻ y, f (h,y) ∂Measure.pi (fun _ : Fin M => R.round ρ (Fin.last L) h))
      ∂sequentialLaw (R.round ρ) L (Nat.le_succ L) := by
  have := R.round_markov ρ (Fin.last L)
  rw [← prefix_eq R M ρ L le_rfl]
  apply integral_repeated ((repeatReadout R M).round ρ) ((repeatReadout R M).round_markov ρ)
    L (Nat.le_add_right L M) (R.round ρ (Fin.last L)) _ M le_rfl f hf
  intro t ht x
  simp only [repeatReadout,dif_neg (not_lt.mpr ht),Kernel.comap_apply]

end AgnGaussTomo.RobustReadout
end

namespace AgnGaussTomo.RobustReadout
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal
noncomputable section

/-- Collect a fresh batch from the last calibrated device. The success set of the decoder
can depend on the (countably many) devices and on the unknown input state. -/
theorem finish_batch {n L M : ℕ} {O Y : Type} [MeasurableSpace O] [MeasurableSpace Y]
    (R : AdaptiveScheme n (L+1) O) (ρ : State (Occupation (Fin n)))
    (idx : Hist O L → ℕ) (mi : Measurable idx) (read : O → Y) (mr : Measurable read)
    (law : ℕ → Measure Y) (hlaw : ∀ h,
      ((R.povm (Fin.last L) h).law ρ.coefficients).map read = law (idx h))
    (A : Set ℕ) (g : ℕ → Hist Y M → Prop) (d : ℝ) (_hd : 0 ≤ d) (hd' : d ≤ 1)
    (hp : ENNReal.ofReal (1-d) ≤ sequentialLaw (R.round ρ.coefficients) L (Nat.le_succ L) (idx ⁻¹' A))
    (hq : ∀ j ∈ A, ∃ E : Set (Hist Y M), MeasurableSet E ∧
      ENNReal.ofReal (1-d) ≤ (Measure.pi fun _ : Fin M => law j) E ∧ ∀ y ∈ E, g j y) :
    Succeeds (repeatReadout R M) ρ.coefficients
      (fun x => g (idx (takeHist (Nat.le_add_right L M) x)) (fun i => read (lastHist L M x i))) (2*d) := by
  classical
  have wit (j : ℕ) : ∃ E : Set (Hist Y M), MeasurableSet E ∧ (∀ y ∈ E, g j y) ∧
      (j ∈ A → ENNReal.ofReal (1-d) ≤ (Measure.pi fun _ : Fin M => law j) E) := by
    by_cases hj : j ∈ A
    · obtain ⟨E,me,pe,ge⟩ := hq j hj
      exact ⟨E,me,ge,fun _ => pe⟩
    · exact ⟨∅,MeasurableSet.empty,by simp,fun h => (hj h).elim⟩
  choose E me ge pe using wit
  let batch (x : Hist O M) := fun i => read (x i)
  have mb : Measurable batch := measurable_pi_lambda _ fun i => mr.comp (measurable_pi_apply i)
  let D : Set (Hist O L × Hist O M) := {p | batch p.2 ∈ E (idx p.1)}
  have md : MeasurableSet D := by
    have he : D = ⋃ j : ℕ, (idx ⁻¹' {j}) ×ˢ (batch ⁻¹' E j) := by ext p; simp [D,Set.mem_prod]
    rw [he]
    exact MeasurableSet.iUnion fun j => (mi (measurableSet_singleton j)).prod (mb (me j))
  let cut (x : Hist O (L+M)) := (takeHist (Nat.le_add_right L M) x,lastHist L M x)
  have mc : Measurable cut := (measurable_take _).prodMk (measurable_last _ _)
  refine ⟨cut ⁻¹' D,mc md,fun x hx => ge _ _ hx,?_⟩
  let f := D.indicator (fun _ => (1 : ℝ≥0∞))
  have mf : Measurable f := measurable_const.indicator md
  have ind : (cut ⁻¹' D).indicator (1 : Hist O (L+M) → ℝ≥0∞) = fun x => f (cut x) := by
    funext x
    by_cases hx : cut x ∈ D <;> simp [f,Set.indicator,hx]
  rw [← lintegral_indicator_one (mc md),ind]
  change _ ≤ ∫⁻ x, f (takeHist _ x,lastHist L M x) ∂transcriptLaw (repeatReadout R M) ρ.coefficients
  rw [repeated_integral R M ρ.coefficients f mf]
  let μ := sequentialLaw (R.round ρ.coefficients) L (Nat.le_succ L)
  have ma := mi (Set.to_countable A).measurableSet
  calc
    _ ≤ ENNReal.ofReal ((1-d)*(1-d)) := ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg d])
    _ = ENNReal.ofReal (1-d) * ENNReal.ofReal (1-d) := ENNReal.ofReal_mul (by linarith)
    _ ≤ ENNReal.ofReal (1-d) * μ (idx ⁻¹' A) := by gcongr
    _ = ∫⁻ h, (idx ⁻¹' A).indicator (fun _ => ENNReal.ofReal (1-d)) h ∂μ :=
      (lintegral_indicator_const ma _).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro h
      by_cases hh : h ∈ idx ⁻¹' A
      · rw [Set.indicator_of_mem hh]
        have hei : (fun y => f (h,y)) = (batch ⁻¹' E (idx h)).indicator (fun _ => (1 : ℝ≥0∞)) := by
          funext y
          by_cases hy : batch y ∈ E (idx h) <;> simp [f,D,Set.indicator,hy]
        change _ ≤ ∫⁻ y, f (h,y) ∂Measure.pi (fun _ : Fin M => R.round ρ.coefficients (Fin.last L) h)
        rw [hei,lintegral_indicator_const (mb (me _)) _,one_mul,R.round_born _ ρ.density]
        let := (R.povm (Fin.last L) h).law_prob _ ρ.density
        rw [← Measure.map_apply mb (me _),Measure.pi_map_pi (f := fun _ : Fin M => read) (fun _ => mr.aemeasurable),hlaw]
        exact pe _ hh
      · simp [Set.indicator_of_notMem hh]

end
end AgnGaussTomo.RobustReadout

namespace AgnGaussTomo.RobustReadout
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal
noncomputable section

abbrev Lab (n : ℕ) := (Fin n ⊕ Fin n → ℝ) × ℝ
abbrev Sample (n : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin n)
abbrev Cov (n : ℕ) := Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ
abbrev Density (n : ℕ) := State (Occupation (Fin n))


end
end AgnGaussTomo.RobustReadout

namespace AgnGaussTomo.IndexedPureBatch
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open Matrix MeasureTheory ProbabilityTheory MarkovChainCLT BosonicLearn BosonicResources
open scoped ENNReal Matrix MatrixOrder InnerProductSpace
noncomputable section
private abbrev G (n : ℕ) := Fin n ⊕ Fin n
private abbrev Obs (n : ℕ) := EuclideanSpace ℝ (G n)

private lemma quadratic_reindex {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (S : Matrix ι ι ℝ) (z : ι → ℝ) :
    (z ∘ e) ⬝ᵥ ((S.submatrix e e) *ᵥ (z ∘ e)) = z ⬝ᵥ (S *ᵥ z) := by
  rw [Matrix.submatrix_mulVec_equiv]
  have he : (z ∘ e) ∘ e.symm = z := by ext i; simp
  rw [he, comp_equiv_dotProduct_comp_equiv]

private lemma gaussian_coordinate_change {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (hS : S.PosDef) :
    (multivariateGaussian μ S).map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) =
      multivariateGaussian (WithLp.toLp 2 (μ.ofLp ∘ e.symm)) (S.submatrix e.symm e.symm) := by
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hcoord (x : EuclideanSpace ℝ ι) : (L x).ofLp = x.ofLp ∘ e.symm := rfl
  apply Measure.ext_of_charFun
  funext t
  obtain ⟨v, rfl⟩ := L.surjective t
  have hmap : charFun ((multivariateGaussian μ S).map L) (L v) = charFun (multivariateGaussian μ S) v := by
    rw [charFun_apply, charFun_apply, integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
    simp only [L.inner_map_map]
  rw [hmap, charFun_multivariateGaussian hS.posSemidef,
      charFun_multivariateGaussian (hS.posSemidef.submatrix e.symm)]
  change Complex.exp (↑(inner ℝ v μ) * Complex.I - ↑(v.ofLp ⬝ᵥ S *ᵥ v.ofLp)/ 2) =
    Complex.exp (↑(inner ℝ (L v) (L μ)) * Complex.I -
       ↑((L v).ofLp ⬝ᵥ S.submatrix e.symm e.symm *ᵥ (L v).ofLp)/2)
  rw [L.inner_map_map, hcoord, quadratic_reindex]

private lemma tv_map_contraction {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) (hf : Measurable f) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν := by
  unfold tvDist
  apply csSup_le
  · exact ⟨_, ∅, MeasurableSet.empty, rfl⟩
  · rintro _ ⟨s,hs,rfl⟩
    rw [Measure.map_apply hf hs, Measure.map_apply hf hs]
    refine le_csSup ?_ ⟨f ⁻¹' s,hf hs,rfl⟩
    refine ⟨1, ?_⟩
    rintro _ ⟨A,_,rfl⟩
    change |μ.real A - ν.real A| ≤ 1
    rw [abs_le]
    have hμ : μ.real A ≤ 1 := measureReal_le_one
    have hν : ν.real A ≤ 1 := measureReal_le_one
    constructor <;> linarith [measureReal_nonneg (μ := μ) (s := A),measureReal_nonneg (μ := ν) (s := A)]

/-- The robust final batch for a pure Gaussian reference after calibration. The estimator
uses the precision η to determine its sample size, uniformly over contamination o. -/
theorem _root_.AgnGaussTomo.indexed_pure_batch (n : ℕ) (hn : 1≤n)
    (δ η : ℝ) (hδ : 0<δ) (hδ1 : δ<1) (hη : 0<η) (hη1 : η≤1) :
    ∃ (B : ℕ) (pick : (Fin B → EuclideanSpace ℝ (Fin n ⊕ Fin n)) → ℕ)
      (est : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ →
        ℕ → State (Occupation (Fin n))),
      (B:ℝ) ≤ 32768*((n+n:ℕ):ℝ)^2*Real.log (Real.exp 1+(n+n:ℕ)+1/δ+1/η)/η^2 ∧
      Measurable pick ∧ (∀ W x, est W x ∈ OptGaussTomo.bosePure n) ∧
      ∀ (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
        (P : FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
        (ρ π : State (Occupation (Fin n))) (m : Fin n ⊕ Fin n → ℝ)
        (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (o : ℝ),
        IsGaussianMeasurement P W → IsGaussianState π m S → IsPure π → ((2:ℝ) • S-W).PosSemidef →
        traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal o → 0≤o → 4*o+15*η ≤ 1/1800 →
        ∃ E : Set (Fin B → EuclideanSpace ℝ (Fin n ⊕ Fin n)), MeasurableSet E ∧
          ENNReal.ofReal (1-δ) ≤ (Measure.pi fun _ : Fin B => P.law ρ.coefficients) E ∧
          ∀ x ∈ E, traceDist ρ.coefficients (est W (pick x)).coefficients ≤ ENNReal.ofReal (1801*o+6750*η) := by
  classical
  obtain ⟨B,select,a,U,cost,ms,hU,stat⟩ := countable_gaussian_oracle (n+n) (by omega) δ η hδ hδ1 hη hη1
  obtain ⟨decode,pure,accurate⟩ := calibrated_pure_reconstruction n η hη
  let e : (Fin n ⊕ Fin n) ≃ Fin (n+n) := finSumFinEquiv
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  let f (x : Fin B → Obs n) := fun i => L (x i)
  have hf : Measurable f := measurable_pi_lambda _ fun i => L.continuous.measurable.comp (measurable_pi_apply i)
  let fitted (j : ℕ) := multivariateGaussian (a j) (U j)
  let Q (j : ℕ) : ProbabilityMeasure (Obs n) :=
    ⟨(fitted j).map L.symm, Measure.isProbabilityMeasure_map L.symm.continuous.measurable.aemeasurable⟩
  refine ⟨B,select ∘ f,fun W j => decode W (Q j),cost,ms.comp hf,fun W j => pure W _,?_⟩
  intro W P ρ π m S o hP hπ pπ hcal hcl ho small
  let law := P.law ρ.coefficients
  let _ : IsProbabilityMeasure law := P.law_prob _ ρ.density
  let _ : IsProbabilityMeasure (P.law π.coefficients) := P.law_prob _ π.density
  let _ : IsProbabilityMeasure (law.map L) := Measure.isProbabilityMeasure_map L.continuous.measurable.aemeasurable
  let sample : ProbabilityMeasure (EuclideanSpace ℝ (Fin (n+n))) := ⟨law.map L, inferInstance⟩
  obtain ⟨E,mE,mass,good⟩ := stat sample
  have hs := (gaussian_overlap _ _ _ _ _ _ hπ hπ).1
  have hgp := hP.choose_spec.1 (0 : Obs n)
  have hW := (gaussian_overlap _ _ _ _ _ _ hgp hgp).1
  have hC := hs.add hW
  have coord : (P.law π.coefficients).map L =
      multivariateGaussian (WithLp.toLp 2 (m ∘ e.symm)) ((S+W).submatrix e.symm e.symm) := by
    rw [gaussian_measurement_law P W hP π m S hπ,gaussian_coordinate_change e _ _ hC]
  have htv : tvDist (sample : Measure _) ((P.law π.coefficients).map L) ≤ o := by
    apply (tv_map_contraction L L.continuous.measurable law (P.law π.coefficients)).trans
    exact (ENNReal.ofReal_le_ofReal_iff ho).mp ((fockPOVM_tv_le_traceDist P ρ π).trans hcl)
  refine ⟨f ⁻¹' E,hf mE,?_,?_⟩
  · rw [← Measure.map_apply hf mE]
    change ENNReal.ofReal (1-δ) ≤ ((Measure.pi fun _ : Fin B => law).map f) E
    rw [Measure.pi_map_pi (f:=fun _ : Fin B => L) (fun _ => L.continuous.measurable.aemeasurable)]
    exact mass
  · intro x hx
    have fit := good (f x) hx (WithLp.toLp 2 (m ∘ e.symm)) _ (hC.submatrix e.symm.injective)
    rw [←coord] at fit
    let _ : IsProbabilityMeasure ((P.law π.coefficients).map L) :=
      Measure.isProbabilityMeasure_map L.continuous.measurable.aemeasurable
    have pull := tv_map_contraction L.symm L.symm.continuous.measurable (fitted (select (f x))) ((P.law π.coefficients).map L)
    have undo : ((P.law π.coefficients).map L).map L.symm = P.law π.coefficients := by
      rw [Measure.map_map L.symm.continuous.measurable L.continuous.measurable]
      have id' : (L.symm ∘ L) = id := by funext z; simp
      rw [id',Measure.map_id]
    rw [undo] at pull
    have bound : tvDist (Q (select (f x)) : Measure (Obs n)) (P.law π.coefficients) ≤ 2*o+7*η :=
      pull.trans (fit.trans (by linarith only [htv]))
    rw [gaussian_measurement_law P W hP π m S hπ] at bound
    have pair := accurate W (Q (select (f x))) π m S (2*o+7*η) hπ pπ hW.posSemidef hcal (by positivity) (by linarith) bound
    have total := (traceDist_triangle ρ.coefficients π.coefficients (decode W (Q (select (f x)))).coefficients).trans (add_le_add hcl pair)
    rw [← ENNReal.ofReal_add ho (by positivity)] at total
    exact total.trans (ENNReal.ofReal_le_ofReal (by ring_nf; rfl))
end
end AgnGaussTomo.IndexedPureBatch

namespace AgnGaussTomo
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)
open RobustReadout
open scoped ENNReal

/-- A measurable countable classical transcript summary for choosing the subsequent
quantum experiment. Both the calibration device and the fitted Gaussian have an integer index. -/
theorem indexed_pure_warm_start (n : ℕ) (hn : 1 ≤ n) (κ δ η : ℝ) (hκ : 1≤κ) (hδ : 0<δ)
    (hδ' : δ<1) (hη : 0<η) (hη' : η≤1) :
    ∃ (K B M : ℕ) (S : AdaptiveScheme n (B*K+M) (Lab n))
      (pick : Hist (Lab n) (B*K+M) → ℕ) (state : ℕ → Density n),
      (K:ℝ) ≤ 5 * LL κ ∧
      (B:ℝ) ≤ 32768*((n+n:ℕ):ℝ)^2*Real.log (Real.exp 1+(n+n:ℕ)+((K:ℝ)+1)/(δ/2)+20000)*20000^2 ∧
      (M:ℝ) ≤ 32768*((n+n:ℕ):ℝ)^2*Real.log (Real.exp 1+(n+n:ℕ)+1/(δ/2)+1/η)/η^2 ∧
      AgnGaussTomo.IsGaussianScheme S ∧ Measurable pick ∧ (∀ k, state k ∈ OptGaussTomo.bosePure n) ∧
      ∀ (ρ π : Density n) (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n)) (o : ℝ),
        π ∈ OptGaussTomo.bosePure n → GaussianAt π.coefficients m V → opNorm V⁻¹ ≤ κ →
        traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal o → 0≤o → o≤1/20000 → 4*o+15*η≤1/1800 →
        Succeeds S ρ.coefficients (fun x => traceDist ρ.coefficients (state (pick x)).coefficients ≤
          ENNReal.ofReal (1801*o+6750*η)) δ := by
  classical
  obtain ⟨K,B,R,idx,w,P,hK,hB,hR,mi,hP,hmap,hcal⟩ :=
    robust_iterative_seed_calibration n hn κ (δ/2) hκ (by positivity) (by linarith)
  obtain ⟨M,select,decode,hM,ms,hout,hdec⟩ :=
    indexed_pure_batch n hn (δ/2) η (by positivity) (by linarith) hη hη'
  let read (v : Lab n) : Sample n := WithLp.toLp 2 v.1
  have mr : Measurable read := (PiLp.continuous_toLp 2 _).measurable.comp measurable_fst
  let split (x : Hist (Lab n) (B*K+M)) : ℕ × ℕ :=
    (idx (takeHist (Nat.le_add_right (B*K) M) x), select (fun i => read (lastHist (B*K) M x i)))
  have msplit : Measurable split := (mi.comp (measurable_take _)).prodMk (ms.comp
    (measurable_pi_lambda _ fun i => mr.comp ((measurable_pi_apply i).comp (measurable_last _ _))))
  let pack := Nat.pairEquiv
  let pick := pack ∘ split
  let state (i : ℕ) := decode (w (pack.symm i).1) (pack.symm i).2
  refine ⟨K,B,M,repeatReadout R M,pick,state,hK,hB,hM,?_,(measurable_of_countable _).comp msplit,
    fun _ => hout _ _,?_⟩
  · intro t x
    dsimp only [repeatReadout]; split <;> exact hR _ _
  intro ρ π m V o hp hg hv hcl ho hsmall hprec
  have hπ := GroupedCalibration.grouped_gaussian π m V hg
  have hinit := GroupedCalibration.vacuum_seed_bound π m V hg κ hv
  let A : Set ℕ := {j | ((2:ℝ) • ((1/2:ℝ) • grouped V)-w j).PosSemidef}
  have h := finish_batch (M := M) R ρ idx mi read mr (fun j => (P j).law ρ.coefficients) (hmap ρ)
    A (fun j y => traceDist ρ.coefficients (decode (w j) (select y)).coefficients ≤ ENNReal.ofReal (1801*o+6750*η))
    (δ/2) (by positivity) (by linarith)
    (hcal ρ π _ _ hπ hinit (hcl.trans (ENNReal.ofReal_le_ofReal hsmall)))
    (fun j hj => hdec (w j) (P j) ρ π _ _ o (hP j) hπ hp.2 hj hcl ho hprec)
  simpa only [state,pick,Function.comp_apply,Equiv.symm_apply_apply,split,show 2*(δ/2)=δ by ring] using h

end AgnGaussTomo

open MeasureTheory BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)
open scoped ENNReal
end

namespace AgnGaussTomo.Relabel
open MeasureTheory ProbabilityTheory BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal
noncomputable section

abbrev Hist (O : Type) (N : ℕ) := Fin N → O

def coordinates {A B : Type} (f : A → B) (t : ℕ) (x : Hist A t) : Hist B t := f ∘ x

lemma measurable_coordinates {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {f : A → B}
    (hf : Measurable f) (t : ℕ) : Measurable (coordinates f t) :=
  measurable_pi_lambda _ fun i => hf.comp (measurable_pi_apply i)

/-- Relabel all outcomes of a POVM by a measurable function. -/
private def pushPOVM {I A B : Type} [DecidableEq I] [MeasurableSpace A] [MeasurableSpace B]
    (P : FockPOVM I A) (f : A → B) (hf : Measurable f) : FockPOVM I B where
  effect E := P.effect (f ⁻¹' E)
  effect_form E hE := P.effect_form _ (hf hE)
  effect_univ := by simpa using P.effect_univ
  law ρ := (P.law ρ).map f
  law_prob ρ h := by
    have := P.law_prob ρ h
    exact Measure.isProbabilityMeasure_map hf.aemeasurable
  law_born ρ h E hE := by rw [Measure.map_apply hf hE]; exact P.law_born ρ h _ (hf hE)

def scheme {n N : ℕ} {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (S : AdaptiveScheme n N A) (f : A → B) (g : B → A) (hf : Measurable f) (hg : Measurable g) :
    AdaptiveScheme n N B where
  povm t x := pushPOVM (S.povm t (coordinates g t x)) f hf
  round ρ t := ((S.round ρ t).comap (coordinates g t) (measurable_coordinates hg t)).map f
  round_markov ρ t := by
    have := S.round_markov ρ t
    exact Kernel.IsMarkovKernel.map _ hf
  round_born ρ h t x := by
    rw [Kernel.map_apply _ hf,Kernel.comap_apply,S.round_born _ h]
    rfl

private def snoc {A : Type} {t : ℕ} (p : Hist A t × A) : Hist A (t+1) := Fin.snoc (α:=fun _ => A) p.1 p.2

private lemma msn {A : Type} [MeasurableSpace A] (k : ℕ) : Measurable (snoc (A:=A) (t:=k)) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [snoc] using (measurable_snd : Measurable (Prod.snd : Hist A k × A → A))
  · simp only [snoc, Fin.snoc_castSucc]
    exact (measurable_pi_apply (X := fun _ : Fin k => A) j).comp measurable_fst

private lemma prob {A : Type} [MeasurableSpace A] {N : ℕ}
    (K : (i : Fin N) → Kernel (Hist A i) A) (hK : ∀ i, IsMarkovKernel (K i))
    (t : ℕ) (ht : t ≤ N) : IsProbabilityMeasure (sequentialLaw K t ht) := by
  induction t with
  | zero => dsimp [sequentialLaw]; infer_instance
  | succ t ih =>
    have := ih (Nat.le_of_succ_le ht)
    have := hK ⟨t,ht⟩
    exact Measure.isProbabilityMeasure_map (msn t).aemeasurable

private lemma step {A : Type} [MeasurableSpace A] {N : ℕ}
    (K : (i : Fin N) → Kernel (Hist A i) A) (hK : ∀ i, IsMarkovKernel (K i)) (t : ℕ) (ht : t<N)
    (F : Hist A (t+1) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F x ∂sequentialLaw K (t+1) ht) =
      ∫⁻ x, ∫⁻ y, F (snoc (x,y)) ∂K ⟨t,ht⟩ x ∂sequentialLaw K t ht.le := by
  have := prob K hK t ht.le
  have := hK ⟨t,ht⟩
  change (∫⁻ p, F p ∂((sequentialLaw K t _ ⊗ₘ K ⟨t,ht⟩).map snoc)) = _
  exact (lintegral_map hF (msn t)).trans (Measure.lintegral_compProd (hF.comp (msn t)))

private lemma coord_snoc {A B : Type} (g : B → A) {t : ℕ} (p : Hist B t) (o : B) :
    coordinates g (t+1) (snoc (p,o)) = snoc (coordinates g t p,g o) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [coordinates,snoc]

theorem integral {n N : ℕ} {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (S : AdaptiveScheme n N A) (f : A → B) (g : B → A) (hf : Measurable f) (hg : Measurable g)
    (hgf : Function.LeftInverse g f) (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (t : ℕ) (ht : t≤N) (F : Hist A t → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F (coordinates g t x) ∂sequentialLaw ((scheme S f g hf hg).round ρ) t ht) =
      ∫⁻ x, F x ∂sequentialLaw (S.round ρ) t ht := by
  induction t with
  | zero =>
    simp only [sequentialLaw]
    rw [lintegral_dirac',lintegral_dirac']
    · exact congrArg F (Subsingleton.elim _ _)
    · exact hF
    · exact hF.comp (measurable_coordinates hg 0)
  | succ t ih =>
    let R := scheme S f g hf hg
    let G (x : Hist A t) := ∫⁻ y, F (snoc (x,y)) ∂S.round ρ ⟨t,ht⟩ x
    have := S.round_markov ρ ⟨t,ht⟩
    have mG : Measurable G := (hF.comp (msn t)).lintegral_kernel_prod_right' (κ:=S.round ρ ⟨t,ht⟩)
    refine (step (R.round ρ) (R.round_markov ρ) t ht _ (hF.comp (measurable_coordinates hg _))).trans ?_
    rw [step (S.round ρ) (S.round_markov ρ) t ht F hF]
    refine Eq.trans ?_ (ih (Nat.le_of_succ_le ht) G mG)
    apply lintegral_congr
    intro x
    change (∫⁻ y, F (coordinates g _ (snoc (x,y))) ∂(R.round ρ ⟨t,ht⟩ x)) = _
    simp only [R,scheme,Kernel.map_apply _ hf,Kernel.comap_apply,coord_snoc]
    have m1 : Measurable (fun y => F (snoc (coordinates g t x,g y))) :=
      hF.comp ((msn t).comp (measurable_const.prodMk hg))
    rw [lintegral_map m1 hf]
    apply lintegral_congr
    intro a
    exact congrArg (fun z => F (snoc (coordinates g t x,z))) (hgf a)

theorem succeeds {n N : ℕ} {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (S : AdaptiveScheme n N A) (f : A → B) (g : B → A) (hf : Measurable f) (hg : Measurable g)
    (hgf : Function.LeftInverse g f) (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (P : Hist A N → Prop) (δ : ℝ) (h : Succeeds S ρ P δ) :
    Succeeds (scheme S f g hf hg) ρ (fun x => P (coordinates g N x)) δ := by
  classical
  obtain ⟨E,me,ge,mass⟩ := h
  have mc := measurable_coordinates hg N
  refine ⟨coordinates g N ⁻¹' E,mc me,fun x hx => ge _ hx,?_⟩
  have hi : ((coordinates g N ⁻¹' E).indicator (1 : Hist B N → ℝ≥0∞)) =
      fun x => E.indicator (1 : Hist A N → ℝ≥0∞) (coordinates g N x) := by
    funext x
    by_cases hx : coordinates g N x ∈ E <;> simp [Set.indicator,hx]
  rw [← lintegral_indicator_one (mc me),hi]
  refine mass.trans_eq ?_
  rw [← lintegral_indicator_one me]
  exact (integral S f g hf hg hgf ρ N le_rfl _ (measurable_one.indicator me)).symm

/-- Two successive experiments may use different measurable outcome spaces.
This construction also covers an empty second alphabet, which forces zero rounds. -/
theorem two_experiments {n L M : ℕ} {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    [Nonempty A] (S : AdaptiveScheme n L A) (T : ℕ → AdaptiveScheme n M B)
    (idx : Hist A L → ℕ) (mi : Measurable idx) :
    ∃ (O : Type) (_ : MeasurableSpace O) (R : AdaptiveScheme n (L+M) O)
      (first : Hist O (L+M) → Hist A L) (last : Hist O (L+M) → Hist B M),
      ∀ (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
        (P : Hist A L → Prop) (Q : ℕ → Hist B M → Prop) (α β : ℝ),
        0≤α → α≤1 → 0≤β → β<1 → Succeeds S ρ P α →
        (∀ x, P x → Succeeds (T (idx x)) ρ (Q (idx x)) β) →
        Succeeds R ρ (fun x => P (first x) ∧ Q (idx (first x)) (last x)) (α+β) := by
  classical
  by_cases hb : Nonempty B
  · let a₀ := Classical.choice (inferInstance : Nonempty A)
    let b₀ := Classical.choice hb
    let f (a : A) := (a,b₀)
    let g (b : B) := (a₀,b)
    have mf : Measurable f := measurable_id.prodMk measurable_const
    have mg : Measurable g := measurable_const.prodMk measurable_id
    let S' := scheme S f Prod.fst mf measurable_fst
    let T' (j : ℕ) := scheme (T j) g Prod.snd mg measurable_snd
    let key := idx ∘ coordinates (@Prod.fst A B) L
    obtain ⟨R,hR⟩ := adaptive_protocol_composition S' T' key (mi.comp (measurable_coordinates measurable_fst _))
    let first (x : Hist (A×B) (L+M)) := fun i : Fin L => (x (Fin.castAdd M i)).1
    let last (x : Hist (A×B) (L+M)) := fun j : Fin M => (x (Fin.natAdd L j)).2
    refine ⟨A×B,inferInstance,R,first,last,?_⟩
    intro ρ P Q α β hα hα1 hβ hβ1 hp hq
    apply hR ρ (fun h => P (coordinates Prod.fst L h)) (fun j h => Q j (coordinates Prod.snd M h))
      α β hα hα1 hβ hβ1.le
    · exact succeeds _ _ _ mf measurable_fst (fun _ => rfl) ρ _ _ hp
    · intro h hh
      exact succeeds _ _ _ mg measurable_snd (fun _ => rfl) ρ _ _ (hq _ hh)
  · have : IsEmpty B := not_nonempty_iff.mp hb
    have hzero : M = 0 := by
      by_contra h
      let j : Fin M := ⟨0,Nat.pos_of_ne_zero h⟩
      let μ := (T 0).round 0 j (fun k => (Fin.elim0 k))
      have hm := ((T 0).round_markov 0 j).isProbabilityMeasure (fun k => Fin.elim0 k)
      have bad : μ Set.univ = 1 := hm.measure_univ
      have hempty : (Set.univ : Set B) = ∅ := Set.ext fun z => isEmptyElim z
      simpa only [hempty,measure_empty,zero_ne_one] using bad
    subst M
    let empty : Hist B 0 := fun i => i.elim0
    refine ⟨A,inferInstance,S,id,fun _ => empty,?_⟩
    intro ρ P Q α β hα hα1 hβ hβ1 hp hq
    obtain ⟨E,me,ge,he⟩ := hp
    refine ⟨E,me,?_,(ENNReal.ofReal_le_ofReal (show 1-(α+β) ≤ 1-α by linarith)).trans he⟩
    intro x hx
    obtain ⟨E',me',ge',he'⟩ := hq x (ge x hx)
    have ne : E'.Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty] at he'
      exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (by linarith : 0<1-β))) he'
    obtain ⟨y,hy⟩ := ne
    exact ⟨ge x hx,(Subsingleton.elim y empty) ▸ ge' y hy⟩

end
end AgnGaussTomo.Relabel

namespace AgnGaussTomo
open Real

set_option maxHeartbeats 600000

/-- Combine a fixed-accuracy warm start with an accuracy-dependent refinement.
The universal constant is chosen before the number of modes, squeezing,
confidence, and requested accuracy. -/
theorem root_copy_budget (c η : ℝ) (hc : 0 < c) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n K B M F : ℕ) (ε δ κ : ℝ),
      0 < ε → ε ≤ 1 → 0 < δ → δ < 1/2 →
      (K : ℝ) ≤ 5 * LL κ →
      (B : ℝ) ≤ 32768 * ((n+n : ℕ) : ℝ)^2 *
        log (exp 1 + (n+n : ℕ) + ((K : ℝ)+1)/(δ/2/2) + 20000) * 20000^2 →
      (M : ℝ) ≤ 32768 * ((n+n : ℕ) : ℝ)^2 *
        log (exp 1 + (n+n : ℕ) + 1/(δ/2/2) + 1/η) / η^2 →
      (F : ℝ) ≤ c * (n : ℝ)^2 / ε * log (1/(δ/2)) *
        log (exp 1 + n + 1/ε + 1/(δ/2))^c →
      ((B*K+M+F : ℕ) : ℝ) ≤ C * (n : ℝ)^2 * (LL κ * log (1/δ)^5 + 1/ε) *
        log (exp 1 + n + 1/ε + 1/δ + LL κ)^C := by
  let a := 20040 + 1/η
  let b := 32 * (32768 * 4 * (a+2) * 20000^2 * 5)
  let m := 32768 * 4 * (a+2) / η^2
  let f := c * 2 * (2:ℝ)^c
  let C := max (c+1) (b+m+f)
  have hC1 : c+1 ≤ C := le_max_left _ _
  have hC2 : b+m+f ≤ C := le_max_right _ _
  refine ⟨C,by linarith,?_⟩
  intro n K B M F ε δ κ hε hε1 hδ hδ1 hK hB hM hF
  let H := exp 1 + n + 1/ε + 1/δ + LL κ
  let L := log H
  let w := LL κ * log (1/δ)^5 + 1/ε
  have hn : 0 ≤ (n:ℝ) := by positivity
  have he := exp_pos (1:ℝ)
  have hLκ : 1 ≤ LL κ := le_max_left _ _
  have hu : 0 < 1/ε := by positivity
  have hv : 0 < 1/δ := by positivity
  have ht : 0 < 1/η := by positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hH : exp 1 ≤ H := by dsimp [H]; linarith
  have hH1 : 1 ≤ H := (one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hH
  have hL : 1 ≤ L := by simpa [L] using log_le_log he hH
  have hL0 : 0 ≤ L := by linarith
  have hQ : H ≤ H^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hH1) (show 0 ≤ H by linarith)]
  have hvH : 1/δ ≤ H := by dsimp [H]; linarith
  have hhead : exp 1 + ((n+n : ℕ) : ℝ) ≤ 2*H := by push_cast; dsimp [H]; linarith
  have htH : 1/η ≤ (1/η)*H^2 := by
    simpa using mul_le_mul_of_nonneg_left (hH1.trans hQ) ht.le
  have hg (x : ℝ) (hx : 0 < x) (hb : x ≤ a*H^2) : log x ≤ (a+2)*L := by
    have h := log_le_log hx hb
    rw [log_mul ha.ne' (by positivity : H^2 ≠ 0),log_pow H] at h
    have h' := mul_le_mul_of_nonneg_left hL ha.le
    dsimp [L] at *
    linarith only [h,h', log_le_self ha.le]
  have hKH : (K:ℝ)+1 ≤ 6*H := by dsimp [H]; linarith
  have hprod : ((K:ℝ)+1)/(δ/2/2) ≤ 24*H^2 := by
    rw [show ((K:ℝ)+1)/(δ/2/2) = 4*(((K:ℝ)+1)*(1/δ)) by ring]
    nlinarith only [mul_le_mul hKH hvH hv.le (by linarith : 0 ≤ 6*H)]
  have hlogB := hg (exp 1 + (n+n : ℕ) + ((K:ℝ)+1)/(δ/2/2) + 20000) (by positivity) (by
    dsimp [a]; linarith only [hhead,hprod,hQ,hH1,htH,ht])
  have hde : 1/(δ/2/2) = 4*(1/δ) := by ring
  have hlogM := hg (exp 1 + (n+n : ℕ) + 1/(δ/2/2) + 1/η) (by positivity) (by
    rw [hde]; dsimp [a]; linarith only [hhead,hvH,hQ,hH1,htH])
  have hδ2 : 2 ≤ 1/δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hhalf : (1/2:ℝ) ≤ log (1/δ) :=
    (by linarith [log_two_gt_d9] : (1/2:ℝ) ≤ log 2).trans (log_le_log (by norm_num) hδ2)
  have hfifth : (1/32:ℝ) ≤ log (1/δ)^5 := by
    calc (1/32:ℝ) = (1/2:ℝ)^5 := by norm_num
         _ ≤ _ := pow_le_pow_left₀ (by norm_num) hhalf 5
  have hwε : 1/ε ≤ w := by
    apply le_add_of_nonneg_left
    exact mul_nonneg (by linarith only [hLκ]) (by linarith only [hfifth])
  have hw1 : 1 ≤ w := ((le_div_iff₀ hε).mpr (by linarith)).trans hwε
  have hw0 : 0 ≤ w := by linarith
  have hwκ : LL κ ≤ 32*w := by
    dsimp [w]; linarith only [mul_le_mul_of_nonneg_left hfifth (show 0≤LL κ by linarith), hu]
  have hpow : L ≤ L^C := by
    simpa using rpow_le_rpow_of_exponent_le hL (by linarith : (1:ℝ) ≤ C)
  have hb : (B:ℝ)*K ≤ b * (n:ℝ)^2 * w * L^C := by
    calc (B:ℝ)*K ≤ (32768 * ((n+n : ℕ) : ℝ)^2 * ((a+2)*L) * 20000^2) * (5 * LL κ) := by
           apply mul_le_mul (hB.trans ?_) hK (by positivity) (by positivity)
           gcongr
         _ = (32768*4*(a+2)*20000^2*5) * (n:ℝ)^2 * LL κ * L := by push_cast; ring
         _ ≤ (32768*4*(a+2)*20000^2*5) * (n:ℝ)^2 * (32*w) * L^C := by gcongr
         _ = _ := by dsimp [b]; ring
  have hm : (M:ℝ) ≤ m * (n:ℝ)^2 * w * L^C := by
    calc (M:ℝ) ≤ 32768 * ((n+n : ℕ) : ℝ)^2 * ((a+2)*L) / η^2 := hM.trans (by gcongr)
         _ = m * (n:ℝ)^2 * 1 * L := by dsimp [m]; push_cast; ring
         _ ≤ _ := by dsimp [m]; gcongr
  have hs : 1/(δ/2) = 2*(1/δ) := by ring
  have hlogδ : log (1/(δ/2)) ≤ 2*L := by
    rw [hs,log_mul (by norm_num) hv.ne']
    linarith only [log_le_log (by norm_num : (0:ℝ)<2) hδ2, log_le_log hv hvH, show L = log H from rfl]
  have harg : log (exp 1+n+1/ε+1/(δ/2)) ≤ 2*L := by
    rw [hs]
    calc _ ≤ log (2*H) := log_le_log (by positivity) (by dsimp [H]; linarith)
         _ = log 2 + L := log_mul (by norm_num) (by positivity)
         _ ≤ _ := by
           linarith only [log_le_log (by norm_num : (0:ℝ)<2) (hδ2.trans hvH), show L = log H from rfl]
  have harg0 : 0 ≤ log (exp 1+n+1/ε+1/(δ/2)) := by
    apply log_nonneg
    linarith [one_le_exp (by norm_num : (0:ℝ) ≤ 1), show 0 ≤ 1/(δ/2) by positivity]
  have hδ0 : 0 ≤ log (1/(δ/2)) := log_nonneg (by rw [hs]; linarith)
  have hfc : (F:ℝ) ≤ f * (n:ℝ)^2 * w * L^C := by
    calc (F:ℝ) ≤ c * (n:ℝ)^2 / ε * (2*L) * (2*L)^c := hF.trans (by gcongr)
         _ = f * (n:ℝ)^2 * (1/ε) * L^(c+1) := by
           rw [mul_rpow (by norm_num) hL0, rpow_add (by linarith : 0 < L), rpow_one]
           dsimp [f]; ring
         _ ≤ _ := by dsimp [f]; gcongr
  push_cast
  change (B:ℝ)*K+M+F ≤ C * n^2 * w * L^C
  calc _ ≤ (b+m+f) * (n:ℝ)^2 * w * L^C := by linarith only [hb,hm,hfc]
       _ ≤ _ := by gcongr

end AgnGaussTomo

open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)
open QAlgorithms.Papers.Independent.Dependency50.P33 (rankOne)
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources Matrix AgnGaussTomo
open scoped ENNReal
namespace AgnGaussTomo.GlobalRefinement
noncomputable section
private lemma a_pure_gaussian (n : ℕ) : ∃ σ : State (Occupation (Fin n)), σ ∈ OptGaussTomo.bosePure n := by
  let V := (1/2:ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
  obtain ⟨σ,h,p⟩ := pure_covariance_realization V (PosDef.one.smul (by norm_num)) (by
    dsimp only; simp [V,smul_smul]; norm_num)
  exact ⟨σ,⟨_,_,h⟩,p⟩

private lemma zero_mode_eq (σ τ : State (Occupation (Fin 0))) :
    σ.coefficients = τ.coefficients := by
  have huniq : ∀ u v : Occupation (Fin 0), u = v := fun u v => funext fun i => i.elim0
  have hval : ∀ (τ : State (Occupation (Fin 0))) (u v : Occupation (Fin 0)),
      τ.coefficients u v = 1 := by
    intro τ u v
    have hd := τ.density
    rw [huniq v u]
    have him : (τ.coefficients u u).im = 0 := by
      classical
      have h := (hd.2.1 {u} (fun _ => 1)).1
      simpa using h
    have hre : (τ.coefficients u u).re = 1 := by
      have h := hd.2.2.2
      rw [tsum_eq_single u (fun i hi => absurd (huniq i u) hi)] at h
      exact h
    exact Complex.ext (by simp [hre]) (by simp [him])
  ext i j
  rw [hval σ i j,hval τ i j]


private def emptyScheme (n : ℕ) : AdaptiveScheme n 0 Unit where
  povm i := i.elim0
  round _ i := i.elim0
  round_markov _ i := i.elim0
  round_born _ _ i := i.elim0

end
end AgnGaussTomo.GlobalRefinement
open AgnGaussTomo.GlobalRefinement

theorem solution : ∃ optBar : ℝ, 0 < optBar ∧ optBar < 1 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (ε δ κ : ℝ), 0 < ε → 0 < δ → δ < 1 / 2 → 1 ≤ κ →
      ∃ (N : ℕ) (O : Type) (_ : MeasurableSpace O) (S : BosonicLearn.AdaptiveScheme n N O)
        (est : (Fin N → O) → State (Occupation (Fin n))),
        (N : ℝ) ≤ C * (n : ℝ) ^ 2 * (LL κ * Real.log (1 / δ) ^ 5 + 1 / ε) *
          Real.log (Real.exp 1 + n + 1 / ε + 1 / δ + LL κ) ^ C ∧
        (∀ x, est x ∈ OptGaussTomo.bosePure n) ∧
        ∀ (ρ ψ : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ)
          (V : OscillatorCovariance (Fin n)) (opt : ℝ),
          ψ ∈ OptGaussTomo.bosePure n → GaussianAt ψ.coefficients m V → opNorm V⁻¹ ≤ κ →
          infid ρ.coefficients ψ.coefficients ≤ opt → opt ≤ optBar →
          Succeeds S ρ.coefficients
            (fun x => infid ρ.coefficients (est x).coefficients ≤ opt + ε) δ := by
  classical
  obtain ⟨γ,hγ,c,hc,refinement⟩ := proposition_3_15
  let t := min (1/1000000:ℝ) (γ/100000)
  have ht : 0<t := lt_min (by norm_num) (by positivity)
  have ht0 : t ≤ 1/1000000 := min_le_left _ _
  have htγ : t ≤ γ/100000 := min_le_right _ _
  obtain ⟨C,hC,counts⟩ := root_copy_budget c t hc ht
  refine ⟨t^2,by positivity,by nlinarith only [ht,ht0,mul_nonneg ht.le (sub_nonneg.mpr ht0)],C,hC,?_⟩
  intro n ε δ κ hε hδ hδ1 hκ
  by_cases trivial : n=0 ∨ 1≤ε
  · obtain ⟨σ,pσ⟩ := a_pure_gaussian n
    have hLL : 0≤LL κ := (show (0:ℝ)≤1 by norm_num).trans (le_max_left _ _)
    have hD : 0≤Real.log (1/δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
    have hH : 0≤Real.log (Real.exp 1+n+1/ε+1/δ+LL κ) := by
      apply Real.log_nonneg
      linarith only [Real.add_one_le_exp 1,Nat.cast_nonneg (α:=ℝ) n,one_div_pos.mpr hε,one_div_pos.mpr hδ,hLL]
    refine ⟨0,Unit,inferInstance,emptyScheme n,fun _ => σ,?_,fun _ => pσ,?_⟩
    · simp only [Nat.cast_zero]; positivity
    intro ρ ψ m V opt pψ _ _ ho _
    have hr := pure_reference_infidelity_estimates ρ ψ pψ.2
    have hh : infid ρ.coefficients σ.coefficients ≤ opt+ε := by
      rcases trivial with rfl | he
      · rw [zero_mode_eq σ ψ]
        linarith only [ho,hε]
      · exact (pure_reference_infidelity_estimates ρ σ pσ.2).2.1.trans (by linarith only [hr.1,ho,he])
    refine ⟨Set.univ,MeasurableSet.univ,fun _ _ => hh,?_⟩
    simpa [transcriptLaw,sequentialLaw] using (ENNReal.ofReal_le_one.mpr (show 1-δ ≤ 1 by linarith))
  have hn : 1≤n := by omega
  have hε1 : ε<1 := lt_of_not_ge (fun h => trivial (Or.inr h))
  let d := δ/2
  have hd : 0<d := by dsimp [d]; positivity
  have hd1 : d<1/2 := by dsimp [d]; linarith
  obtain ⟨K,B,M,S,idx,centers,hK,hB,hM,hS,mi,pcent,success⟩ :=
    indexed_pure_warm_start n hn κ d t hκ hd (by linarith) ht (by linarith only [ht0])
  obtain ⟨F,Y,mY,S₀,est₀,hF,pout,hvac⟩ := refinement n ε d hε hε1 hd hd1
  choose T output poutput transfer using fun j => pure_gaussian_continuation (centers j) (pcent j) S₀ est₀ pout
  obtain ⟨O,mO,R,first,last,join⟩ := Relabel.two_experiments S T idx mi
  refine ⟨B*K+M+F,O,mO,R,fun x => output (idx (first x)) (last x),?_,fun _ => poutput _ _,?_⟩
  · exact counts n K B M F ε δ κ hε hε1.le hδ hδ1 hK hB hM hF
  intro ρ ψ m V opt pψ hg hinv ho hsmall
  have htr : traceDist ρ.coefficients ψ.coefficients ≤ ENNReal.ofReal t := by
    obtain ⟨u,hu,he⟩ := pψ.2
    rw [he] at ho ⊢
    have h := trace_dist_pure_reference ρ u hu
    exact h.trans (ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt ho).trans ((Real.sqrt_le_iff).mpr ⟨ht.le,hsmall⟩)))
  have hclose := success ρ ψ m V t pψ hg hinv htr ht.le (by linarith only [ht0]) (by linarith only [ht0])
  have lower : BddBelow (Set.range (fun π : OptGaussTomo.bosePure n => infid ρ.coefficients π.val.coefficients)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨π,rfl⟩
    exact (pure_reference_infidelity_estimates ρ π.val π.property.2).1
  have hopt : optG ρ ≤ opt := (ciInf_le lower (⟨ψ,pψ⟩ : OptGaussTomo.bosePure n)).trans ho
  let P (x : Fin (B*K+M) → (Fin n ⊕ Fin n → ℝ) × ℝ) :=
    traceDist ρ.coefficients (centers (idx x)).coefficients ≤ ENNReal.ofReal (1801*t+6750*t)
  let Q (j : ℕ) (x : Fin F → Y) := infid ρ.coefficients (output j x).coefficients ≤ optG ρ+ε
  have H := join ρ.coefficients P Q d d hd.le (by linarith) hd.le (by linarith) hclose
    (fun x hx => transfer (idx x) γ ε d hvac ρ (hx.trans (ENNReal.ofReal_le_ofReal (by linarith only [htγ,hγ]))))
  have heq : d+d=δ := by dsimp [d]; ring
  rw [heq] at H
  obtain ⟨E,me,good,mass⟩ := H
  exact ⟨E,me,fun x hx => (good x hx).2.trans (add_le_add_left hopt ε),mass⟩
