-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap20.P04.corollary2
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T08:59:35.985385+00:00
-- url     : https://prove2.me/submissions/2ce8d8aa-4c35-4339-bdfd-a084c025a6dc

import Definitions.hex_54.hex_5c.Def_QAlgorithms_Papers_Independent_Gap20_P04
import Theorems.hex_22.hex_c2.Thm_HarlowTASI_vonNeumannEntropy_kronecker
import Theorems.hex_26.hex_54.Thm_HarlowTASI_vonNeumannEntropy_mul_conjTranspose_comm
import Theorems.hex_cd.hex_df.Thm_HarlowTASI_vonNeumannEntropy_transpose
import Theorems.hex_bb.hex_70.Thm_QAlgorithms_Papers_Independent_Gap48_P20_strongSubadditivity
import Theorems.hex_4f.hex_b1.Thm_QAlgorithms_Arunachalam_vnEntropy_subadditive

/-! The CE block converse compares the two rate coordinates directly. The finite-matrix
conditional entropy concavity argument follows the workspace proof of
`QAlgorithms.Papers.Independent.Information100.P08.formationMarginal`. -/

noncomputable section

open Matrix Polynomial QAlgorithms Real
open QAlgorithms.Papers.Independent.Gap20.P04
open QAlgorithms.Papers.Independent.Claimed50.P24 (Dilation PhysicalDilation Hadamard)
open QAlgorithms.Papers.Independent.Information100.P67
  (IsIsometry receiverChannel complementaryChannel dilationPower)
open scoped Matrix Kronecker ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator Pointwise

namespace HadamardCEProof

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section MatrixEntropy

variable {I J : Type} [Fintype I] [Fintype J]

private theorem entropy_eigenvalues [DecidableEq I] {X : Matrix I I ℂ} (hX : X.IsHermitian) :
    vnEntropy X = ∑ i, -(hX.eigenvalues i * Real.logb 2 (hX.eigenvalues i)) := by
  unfold vnEntropy
  rw [hX.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.star_mul_self_of_mem hX.eigenvectorUnitary.2, one_mul, Matrix.trace_diagonal,
    Complex.re_sum, ← Finset.sum_neg_distrib]
  simp

private theorem entropy_eq_harlow [DecidableEq I] {X : Matrix I I ℂ} (hX : X.IsHermitian) :
    vnEntropy X = HarlowTASI.vonNeumannEntropy X / Real.log 2 := by
  rw [entropy_eigenvalues hX, HarlowTASI.vonNeumannEntropy, dif_pos hX, Finset.sum_div]
  simp only [Real.logb, Real.negMulLog]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem eig_sum [DecidableEq I] {X : Matrix I I ℂ} (hX : X.IsHermitian) :
    ∑ i, hX.eigenvalues i = X.trace.re := by
  symm
  rw [hX.trace_eq_sum_eigenvalues, Complex.re_sum]
  simp

private theorem entropy_nonneg [DecidableEq I] {X : Matrix I I ℂ} (hX : IsDensityMatrix X) :
    0 ≤ vnEntropy X := by
  rw [entropy_eq_harlow hX.1.isHermitian, HarlowTASI.vonNeumannEntropy, dif_pos hX.1.isHermitian]
  refine div_nonneg (Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (hX.1.eigenvalues_nonneg i) ?_)
    (Real.log_nonneg (by norm_num))
  have hs := eig_sum hX.1.isHermitian
  have ht : ∑ j, hX.1.isHermitian.eigenvalues j = 1 := hs.trans (by rw [hX.2, Complex.one_re])
  rw [← ht]
  exact Finset.single_le_sum (fun j _ => hX.1.eigenvalues_nonneg j) (Finset.mem_univ i)

private theorem pureDensity_trace (v : EuclideanSpace ℂ I) :
    (pureDensity v).trace = (‖v‖ ^ 2 : ℝ) := by
  simp only [Matrix.trace, Matrix.diag_apply, pureDensity, Matrix.of_apply,
    Complex.mul_conj, ← Complex.sq_norm, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq]

private theorem pureDensity_density (v : EuclideanSpace ℂ I) (h : ‖v‖ = 1) :
    IsDensityMatrix (pureDensity v) :=
  ⟨Matrix.posSemidef_vecMulVec_self_star v.ofLp, by simp [pureDensity_trace, h]⟩

private theorem traceLeft_trace (X : Matrix (I × J) (I × J) ℂ) :
    (traceLeft X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, traceLeft, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

private theorem traceRight_trace (X : Matrix (I × J) (I × J) ℂ) :
    (traceRight X).trace = X.trace := by
  simp [Matrix.trace, traceRight, Fintype.sum_prod_type]

private theorem traceLeft_psd {X : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef) :
    (traceLeft X).PosSemidef := by
  have he : traceLeft X = ∑ i : I, X.submatrix (fun j => (i, j)) (fun j => (i, j)) := by
    ext j k
    simp [traceLeft, Matrix.sum_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ fun i _ => hX.submatrix _

private theorem traceRight_psd {X : Matrix (I × J) (I × J) ℂ} (hX : X.PosSemidef) :
    (traceRight X).PosSemidef := by
  have he : traceRight X = ∑ j : J, X.submatrix (fun i => (i, j)) (fun i => (i, j)) := by
    ext i k
    simp [traceRight, Matrix.sum_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ fun j _ => hX.submatrix _

private theorem traceLeft_density {X : Matrix (I × J) (I × J) ℂ} (hX : IsDensityMatrix X) :
    IsDensityMatrix (traceLeft X) := ⟨traceLeft_psd hX.1, (traceLeft_trace X).trans hX.2⟩

private theorem traceRight_density {X : Matrix (I × J) (I × J) ℂ} (hX : IsDensityMatrix X) :
    IsDensityMatrix (traceRight X) := ⟨traceRight_psd hX.1, (traceRight_trace X).trans hX.2⟩

private theorem act_density [DecidableEq I] {U : Matrix J I ℂ} (hU : IsIsometry U)
    {X : Matrix I I ℂ} (hX : IsDensityMatrix X) : IsDensityMatrix (U * X * Uᴴ) := by
  constructor
  · exact hX.1.mul_mul_conjTranspose_same U
  · rw [Matrix.trace_mul_cycle, show Uᴴ * U = 1 from hU, one_mul, hX.2]

private theorem receiver_density {B E : Type} [Fintype B] [Fintype E] [DecidableEq I]
    {U : Dilation I B E} (hU : IsIsometry U) {X : Matrix I I ℂ} (hX : IsDensityMatrix X) :
    IsDensityMatrix (receiverChannel U X) := traceRight_density (act_density hU hX)

private theorem complementary_density {B E : Type} [Fintype B] [Fintype E] [DecidableEq I]
    {U : Dilation I B E} (hU : IsIsometry U) {X : Matrix I I ℂ} (hX : IsDensityMatrix X) :
    IsDensityMatrix (complementaryChannel U X) := traceLeft_density (act_density hU hX)

private theorem trace_reindex (e : I ≃ J) (X : Matrix J J ℂ) :
    (X.submatrix e e).trace = X.trace := e.sum_comp fun j => X j j

private theorem entropy_reindex [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (X : Matrix J J ℂ) (hX : X.IsHermitian) : vnEntropy (X.submatrix e e) = vnEntropy X := by
  let φ : Matrix J J ℂ →⋆ₐ[ℂ] Matrix I I ℂ :=
    { (Matrix.reindexAlgEquiv ℂ ℂ e.symm).toAlgHom with
      map_star' := fun _ => (Matrix.conjTranspose_submatrix _ _ _).symm }
  have hc : Continuous φ := continuous_matrix fun i j => continuous_apply_apply (e i) (e j)
  have hφ : IsSelfAdjoint (φ X) := (hX.submatrix e).isSelfAdjoint
  have he := φ.map_cfc (fun x : ℝ => x * Real.logb 2 x) X
    (X.finite_real_spectrum.continuousOn _) hc hX.isSelfAdjoint hφ
  change (cfc (fun x : ℝ => x * Real.logb 2 x) X).submatrix e e =
    cfc (fun x : ℝ => x * Real.logb 2 x) (X.submatrix e e) at he
  rw [vnEntropy, ← he, trace_reindex, vnEntropy]

private theorem entropy_tensor [DecidableEq I] [DecidableEq J]
    {X : Matrix I I ℂ} {Y : Matrix J J ℂ} (hX : IsDensityMatrix X) (hY : IsDensityMatrix Y) :
    vnEntropy (X ⊗ₖ Y) = vnEntropy X + vnEntropy Y := by
  have hXY := hX.1.kronecker hY.1
  rw [entropy_eq_harlow hXY.isHermitian, entropy_eq_harlow hX.1.isHermitian,
    entropy_eq_harlow hY.1.isHermitian, HarlowTASI.vonNeumannEntropy_kronecker _ _
      hX.1.isHermitian hY.1.isHermitian, hX.2, hY.2, Complex.one_re, one_mul, one_mul, add_div]

private theorem purify [DecidableEq I] {X : Matrix I I ℂ} (hX : IsDensityMatrix X) :
    ∃ v : EuclideanSpace ℂ (Fin (Fintype.card I) × I),
      ‖v‖ = 1 ∧ traceLeft (pureDensity v) = X := by
  let S := CFC.sqrt X
  let e := Fintype.equivFin I
  let v : EuclideanSpace ℂ (Fin (Fintype.card I) × I) :=
    WithLp.toLp 2 fun ai => S ai.2 (e.symm ai.1)
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq
  have hg : traceLeft (pureDensity v) = S * Sᴴ := by
    ext i j
    simp only [traceLeft, pureDensity, Matrix.of_apply, v, Matrix.mul_apply,
      Matrix.conjTranspose_apply, starRingEnd_apply]
    exact e.symm.sum_comp (fun a => S i a * star (S j a))
  rw [hS, CFC.sqrt_mul_sqrt_self X hX.1.nonneg] at hg
  have ht := (traceLeft_trace (pureDensity v)).symm.trans (congrArg Matrix.trace hg) |>.trans hX.2
  rw [pureDensity_trace] at ht
  have ht' : ‖v‖ ^ 2 = 1 := by exact_mod_cast ht
  exact ⟨v, by nlinarith [norm_nonneg v], hg⟩

private theorem continuous_pureDensity : Continuous (pureDensity (ι := I)) := by
  apply continuous_matrix
  intro i j
  exact (PiLp.continuous_apply 2 (fun _ : I => ℂ) i).mul
    (Complex.continuous_conj.comp (PiLp.continuous_apply 2 (fun _ : I => ℂ) j))

private def leftTraceLinear : Matrix (I × J) (I × J) ℂ →ₗ[ℝ] Matrix J J ℂ where
  toFun := traceLeft
  map_add' X Y := by ext i j; simp [traceLeft, Finset.sum_add_distrib]
  map_smul' p X := by ext i j; simp [traceLeft, Finset.smul_sum]

private def rightTraceLinear : Matrix (I × J) (I × J) ℂ →ₗ[ℝ] Matrix I I ℂ where
  toFun := traceRight
  map_add' X Y := by ext i j; simp [traceRight, Finset.sum_add_distrib]
  map_smul' p X := by ext i j; simp [traceRight, Finset.smul_sum]

private def conjugateLinear (U : Matrix J I ℂ) : Matrix I I ℂ →ₗ[ℝ] Matrix J J ℂ where
  toFun X := U * X * Uᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' p X := by simp [Matrix.mul_smul, Matrix.smul_mul]

private def receiverLinear {B E : Type} [Fintype B] [Fintype E] (U : Dilation I B E) :
    Matrix I I ℂ →ₗ[ℝ] Matrix B B ℂ := rightTraceLinear.comp (conjugateLinear U)

private def complementaryLinear {B E : Type} [Fintype B] [Fintype E] (U : Dilation I B E) :
    Matrix I I ℂ →ₗ[ℝ] Matrix E E ℂ := leftTraceLinear.comp (conjugateLinear U)

private theorem receiverLinear_apply {B E : Type} [Fintype B] [Fintype E]
    (U : Dilation I B E) (X : Matrix I I ℂ) : receiverLinear U X = receiverChannel U X := rfl

private theorem complementaryLinear_apply {B E : Type} [Fintype B] [Fintype E]
    (U : Dilation I B E) (X : Matrix I I ℂ) : complementaryLinear U X = complementaryChannel U X := rfl

private theorem density_sum (p : J → ℝ) (X : J → Matrix I I ℂ)
    (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1) (hX : ∀ j, IsDensityMatrix (X j)) :
    IsDensityMatrix (∑ j, p j • X j) := by
  refine ⟨Matrix.posSemidef_sum _ (fun j _ => ?_), ?_⟩
  · rw [← Complex.coe_smul]
    exact (hX j).1.smul (show (0 : ℂ) ≤ (p j : ℂ) from by exact_mod_cast hp j)
  · simp only [Matrix.trace_sum, Matrix.trace_smul, (hX _).2, Complex.real_smul, mul_one]
    exact_mod_cast ht

private theorem compact_density [DecidableEq I] :
    IsCompact {X : Matrix I I ℂ | IsDensityMatrix X} := by
  let f : EuclideanSpace ℂ (Fin (Fintype.card I) × I) → Matrix I I ℂ :=
    fun v => traceLeft (pureDensity v)
  have hf : Continuous f :=
    (leftTraceLinear.continuous_of_finiteDimensional (𝕜 := ℝ)).comp continuous_pureDensity
  have he : {X : Matrix I I ℂ | IsDensityMatrix X} = f '' Metric.sphere 0 1 := by
    ext X
    constructor
    · intro hX
      obtain ⟨v, hv, hvX⟩ := purify hX
      exact ⟨v, by simpa [Metric.mem_sphere, dist_zero_right] using hv, hvX⟩
    · rintro ⟨v, hv, rfl⟩
      exact traceLeft_density (pureDensity_density v (by simpa [Metric.mem_sphere, dist_zero_right] using hv))
  rw [he]
  exact (isCompact_sphere _ _).image hf

private theorem continuousOn_entropy [DecidableEq I] :
    ContinuousOn (vnEntropy (ι := I)) {X | IsDensityMatrix X} := by
  have hf : Continuous (fun x : ℝ => x * Real.logb 2 x) := by
    convert Real.continuous_negMulLog.neg.div_const (Real.log 2) using 1
    funext x
    change x * Real.logb 2 x = -Real.negMulLog x / Real.log 2
    simp [Real.logb, Real.negMulLog, mul_div_assoc]
  have hc := continuousOn_cfc (Matrix I I ℂ) (isCompact_Icc (α := ℝ) (a := 0) (b := 1))
    (fun x : ℝ => x * Real.logb 2 x) hf.continuousOn
  have hm : ∀ X : Matrix I I ℂ, IsDensityMatrix X →
      IsSelfAdjoint X ∧ spectrum ℝ X ⊆ Set.Icc 0 1 := by
    intro X hX
    refine ⟨hX.1.isHermitian.isSelfAdjoint, ?_⟩
    rw [hX.1.isHermitian.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    refine ⟨hX.1.eigenvalues_nonneg i, ?_⟩
    have ht : ∑ j, hX.1.isHermitian.eigenvalues j = 1 :=
      (eig_sum hX.1.isHermitian).trans (by rw [hX.2, Complex.one_re])
    rw [← ht]
    exact Finset.single_le_sum (fun j _ => hX.1.eigenvalues_nonneg j) (Finset.mem_univ i)
  have htr : Continuous (fun X : Matrix I I ℂ => -X.trace.re) := by
    exact (Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => continuous_apply_apply i i)).neg
  exact htr.comp_continuousOn (hc.mono fun X hX => hm X hX)

end MatrixEntropy

section Ensembles

variable {I J B E : Type} [Fintype I] [Fintype J] [Fintype B] [Fintype E]
variable [DecidableEq I] [DecidableEq J] [DecidableEq B] [DecidableEq E]

/-- Finite mixed states are sufficient to describe all three ensemble statistics. -/
private structure MixedEnsemble (A : Type) [Fintype A] where
  labels : ℕ
  prob : Fin labels → ℝ
  state : Fin labels → Matrix A A ℂ
  prob_nonneg : ∀ x, 0 ≤ prob x
  prob_sum : ∑ x, prob x = 1
  density : ∀ x, IsDensityMatrix (state x)

private def MixedEnsemble.avg (e : MixedEnsemble I) : Matrix I I ℂ := ∑ x, e.prob x • e.state x

private def MixedEnsemble.expect (e : MixedEnsemble I) (f : Matrix I I ℂ → ℝ) : ℝ :=
  ∑ x, e.prob x * f (e.state x)

private def MixedEnsemble.cost (e : MixedEnsemble I) : ℝ := e.expect vnEntropy

/-- The difference of the information coordinate and the consumption coordinate. -/
private def MixedEnsemble.base (U : Dilation I B E) (e : MixedEnsemble I) : ℝ :=
  vnEntropy (receiverChannel U e.avg) - e.expect (fun X => vnEntropy (complementaryChannel U X))

private theorem MixedEnsemble.avg_density (e : MixedEnsemble I) : IsDensityMatrix e.avg :=
  density_sum _ _ e.prob_nonneg e.prob_sum e.density

private theorem MixedEnsemble.cost_nonneg (e : MixedEnsemble I) : 0 ≤ e.cost := by
  unfold MixedEnsemble.cost MixedEnsemble.expect
  exact Finset.sum_nonneg fun x _ => mul_nonneg (e.prob_nonneg x) (entropy_nonneg (e.density x))

private theorem MixedEnsemble.labels_pos (e : MixedEnsemble I) : 0 < e.labels := by
  by_contra! h
  have he : e.labels = 0 := Nat.eq_zero_of_le_zero h
  have hempty : IsEmpty (Fin e.labels) := he.symm ▸ Fin.isEmpty
  have hp := e.prob_sum
  simp at hp

private def mixedFromPure (e : PurifiedInputFamily I) (h : e.Valid) : MixedEnsemble I where
  labels := e.labels
  prob := e.prob
  state := e.input
  prob_nonneg := h.2.2.1
  prob_sum := h.2.2.2.1
  density x := traceLeft_density (pureDensity_density _ (h.2.2.2.2 x))

private theorem mixedFromPure_avg (e : PurifiedInputFamily I) (h : e.Valid) :
    (mixedFromPure e h).avg = e.average := by
  simp only [MixedEnsemble.avg, mixedFromPure, PurifiedInputFamily.average, Complex.coe_smul]
  rfl

private theorem mixedFromPure_cost (e : PurifiedInputFamily I) (h : e.Valid) :
    (mixedFromPure e h).cost = inputEntropy e := rfl

private theorem mixedFromPure_base (U : Dilation I B E) (e : PurifiedInputFamily I) (h : e.Valid) :
    (mixedFromPure e h).base U = ensembleReceiverEntropy U e - conditionalEnvironmentEntropy U e := by
  unfold MixedEnsemble.base
  rw [mixedFromPure_avg]
  rfl

private theorem realizeMixed [Nonempty I] (e : MixedEnsemble I) :
    ∃ w : PurifiedInputFamily I, ∃ hw : w.Valid, mixedFromPure w hw = e := by
  classical
  choose v hv hmat using fun x => purify (e.density x)
  let w : PurifiedInputFamily I := ⟨e.labels, Fintype.card I, e.prob, v⟩
  have hw : w.Valid := ⟨e.labels_pos, Fintype.card_pos, e.prob_nonneg, e.prob_sum, hv⟩
  refine ⟨w, hw, ?_⟩
  have he : w.input = e.state := funext hmat
  cases e
  simp only [mixedFromPure, w] at he ⊢
  congr

private theorem mem_mixed_values [Nonempty I] (U : Dilation I B E) (lam v : ℝ) :
    v ∈ purifiedValues (ceScore U lam) ↔ ∃ e : MixedEnsemble I, v = (1 - lam) * e.cost + e.base U := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨mixedFromPure w hw, ?_⟩
    rw [mixedFromPure_cost, mixedFromPure_base, ceScore, jointInfo]
    ring
  · rintro ⟨e, rfl⟩
    obtain ⟨w, hw, rfl⟩ := realizeMixed e
    refine ⟨w, hw, ?_⟩
    rw [mixedFromPure_cost, mixedFromPure_base, ceScore, jointInfo]
    ring

private theorem mem_mixed_region [Nonempty I] (U : Dilation I B E) (r : ℝ × ℝ) :
    r ∈ oneCE U ↔ 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ ∃ e : MixedEnsemble I, r.1 ≤ e.cost + e.base U ∧ e.cost ≤ r.2 := by
  constructor
  · rintro ⟨hc, he, w, hw, hj, hi⟩
    refine ⟨hc, he, mixedFromPure w hw, ?_, ?_⟩
    · rw [mixedFromPure_cost, mixedFromPure_base]
      unfold jointInfo at hj
      linarith only [hj]
    · simpa only [mixedFromPure_cost] using hi
  · rintro ⟨hc, he, e, hj, hi⟩
    obtain ⟨w, hw, rfl⟩ := realizeMixed e
    rw [mixedFromPure_cost, mixedFromPure_base] at hj
    refine ⟨hc, he, w, hw, ?_, ?_⟩
    · unfold jointInfo
      linarith only [hj]
    · simpa only [mixedFromPure_cost] using hi

/-- Build a finite ensemble from any finite indexing type, using its enumeration. -/
private def mkMixed {A L : Type} [Fintype A] [Fintype L] (p : L → ℝ) (f : L → Matrix A A ℂ)
    (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1) (hf : ∀ x, IsDensityMatrix (f x)) :
    MixedEnsemble A where
  labels := Fintype.card L
  prob x := p ((Fintype.equivFin L).symm x)
  state x := f ((Fintype.equivFin L).symm x)
  prob_nonneg _ := hp _
  prob_sum := ((Fintype.equivFin L).symm.sum_comp p).trans ht
  density _ := hf _

private theorem mkMixed_avg {L : Type} [Fintype L] (p : L → ℝ) (f : L → Matrix I I ℂ)
    (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1) (hf : ∀ x, IsDensityMatrix (f x)) :
    (mkMixed p f hp ht hf).avg = ∑ x, p x • f x :=
  (Fintype.equivFin L).symm.sum_comp (fun x => p x • f x)

private theorem mkMixed_expect {L : Type} [Fintype L] (p : L → ℝ) (f : L → Matrix I I ℂ)
    (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1) (hf : ∀ x, IsDensityMatrix (f x))
    (g : Matrix I I ℂ → ℝ) : (mkMixed p f hp ht hf).expect g = ∑ x, p x * g (f x) :=
  (Fintype.equivFin L).symm.sum_comp (fun x => p x * g (f x))

private theorem mixed_nonempty [Nonempty I] : Nonempty (MixedEnsemble I) := by
  classical
  let i : I := Classical.choice inferInstance
  have hv : ‖ket (ι := I) i‖ = 1 := by
    simp [ket, EuclideanSpace.norm_eq]
  exact ⟨mkMixed (fun _ : Unit => 1) (fun _ => pureDensity (ket i)) (by simp)
    (by simp) (fun _ => pureDensity_density _ hv)⟩

end Ensembles

private theorem real_smul_psd {A : Type} [Fintype A] {X : Matrix A A ℂ}
    (hX : X.PosSemidef) {p : ℝ} (hp : 0 ≤ p) : (p • X).PosSemidef := by
  rw [← Complex.coe_smul]
  exact hX.smul (by exact_mod_cast hp)

private theorem trace_reind_inner {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (e : A ≃ B) (X : Matrix A A ℂ) : (reindex e e X).trace = X.trace :=
  trace_reindex e.symm X

private theorem entropy_reind {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (e : A ≃ B) (X : Matrix A A ℂ) (hX : X.IsHermitian) :
    vnEntropy (reindex e e X) = vnEntropy X := entropy_reindex e.symm X hX

private theorem vn_one {A : Type} [Fintype A] [DecidableEq A] :
    vnEntropy (1 : Matrix A A ℂ) = 0 := by simp [vnEntropy, cfc_one]

private lemma vn_smul {I : Type} [Fintype I] [DecidableEq I]
    (t : ℝ) {X : Matrix I I ℂ} (hX : X.IsHermitian) :
    vnEntropy (t • X) = t * vnEntropy X + Real.negMulLog t / Real.log 2 * X.trace.re := by
  have hf (x : ℝ) : -(t * x * Real.logb 2 (t * x)) =
      t * -(x * Real.logb 2 x) + Real.negMulLog t / Real.log 2 * x := by
    rw [show -(t * x * Real.logb 2 (t * x)) = Real.negMulLog (t * x) / Real.log 2 by
      simp only [Real.logb, Real.negMulLog]; ring]
    rw [Real.negMulLog_mul]
    simp only [Real.negMulLog, Real.logb]
    ring
  have hself : IsSelfAdjoint X := hX
  have hs : cfc (fun x : ℝ => t * x) X = t • X := by
    exact cfc_const_mul_id t X hself
  rw [entropy_eigenvalues hX, hX.trace_eq_sum_eigenvalues, Complex.re_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  unfold vnEntropy
  rw [← hs, ← cfc_comp (fun x : ℝ => x * Real.logb 2 x) (fun x : ℝ => t * x) X hself
    (X.finite_real_spectrum.image _ |>.continuousOn _) (X.finite_real_spectrum.continuousOn _)]
  rw [hX.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.star_mul_self_of_mem hX.eigenvectorUnitary.2, one_mul, Matrix.trace_diagonal,
    Complex.re_sum, ← Finset.sum_neg_distrib]
  simp [Function.comp_def, hf]

private lemma entropy_blocks {Z J : Type} [Fintype Z] [Fintype J] [DecidableEq Z] [DecidableEq J]
    (M : J → Matrix Z Z ℂ) (hM : ∀ j, (M j).IsHermitian) :
    vnEntropy (blockDiagonal M) = ∑ j, vnEntropy (M j) := by
  let f : ℝ → ℝ := fun x => x * Real.logb 2 x
  classical
  let A := blockDiagonal M
  let S := A.finite_real_spectrum.toFinset ∪ Finset.univ.biUnion
    (fun j => (M j).finite_real_spectrum.toFinset)
  let P := Lagrange.interpolate S id f
  have heval (x : ℝ) (hx : x ∈ S) : P.eval x = f x :=
    Lagrange.eval_interpolate_at_node (v := id) (r := f) (Set.injOn_id _) hx
  have hp (W : Matrix Z Z ℂ) (hW : W.IsHermitian) (hs : ∀ x ∈ spectrum ℝ W, x ∈ S) :
      cfc f W = aeval W P := by
    exact (cfc_congr (g := fun x => P.eval x) fun x hx => (heval x (hs x hx)).symm).trans
      (cfc_polynomial P W (show IsSelfAdjoint W from hW))
  have hA : A.IsHermitian := Matrix.isHermitian_blockDiagonal_iff.mpr hM
  have hAeq : cfc f A = aeval A P := by
    exact (cfc_congr (g := fun x => P.eval x) fun x hx =>
      (heval x (Finset.mem_union_left _ (by simpa using hx))).symm).trans
      (cfc_polynomial P A (show IsSelfAdjoint A from hA))
  have hj (j : J) : cfc f (M j) = aeval (M j) P := hp _ (hM j) fun x hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      by simpa using hx⟩)
  have hb (P : ℝ[X]) : aeval A P = blockDiagonal (fun j => aeval (M j) P) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, hp, hq, ← blockDiagonal_add]
      rfl
    | monomial k c =>
      simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_one_mul, A]
      rw [← blockDiagonal_pow, ← blockDiagonal_smul]
      rfl
  change -(cfc f A).trace.re = ∑ j, -(cfc f (M j)).trace.re
  simp_rw [hAeq, hb P, hj]
  rw [Matrix.trace_blockDiagonal, Complex.re_sum, Finset.sum_neg_distrib]

private lemma block_psd {Z J : Type} [Fintype Z] [Fintype J] [DecidableEq Z] [DecidableEq J]
    (M : J → Matrix Z Z ℂ) (hM : ∀ j, (M j).PosSemidef) : (blockDiagonal M).PosSemidef := by
  open scoped MatrixOrder in
  have hn (j : J) : (0 : Matrix Z Z ℂ) ≤ M j := nonneg_iff_posSemidef.mpr (hM j)
  open scoped MatrixOrder in
  let S := fun j => CFC.sqrt (M j)
  open scoped MatrixOrder in
  have hstar (j : J) : (S j)ᴴ = S j :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (M j))).1.eq
  open scoped MatrixOrder in
  have hsq (j : J) : S j * S j = M j := CFC.sqrt_mul_sqrt_self _ (hn j)
  have eq : blockDiagonal M = blockDiagonal S * (blockDiagonal S)ᴴ := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [hstar, hsq]
  rw [eq]
  exact posSemidef_self_mul_conjTranspose _

private def traceMiddle {A J B : Type} [Fintype J]
    (X : Matrix (A × (J × B)) (A × (J × B)) ℂ) : Matrix (A × B) (A × B) ℂ :=
  fun i j => ∑ r, X (i.1, (r, i.2)) (j.1, (r, j.2))

private lemma vn_decEq {I : Type} [Fintype I] (X : Matrix I I ℂ) (d d' : DecidableEq I) :
    @vnEntropy I _ d X = @vnEntropy I _ d' X := by
  rw [Subsingleton.elim d d']

private lemma ssa {A J B : Type} [Fintype A] [Fintype J] [Fintype B]
    [DecidableEq A] [DecidableEq J] [DecidableEq B] [Nonempty A] [Nonempty J] [Nonempty B]
    (X : Matrix (A × (J × B)) (A × (J × B)) ℂ) (hX : IsDensityMatrix X) :
    0 ≤ vnEntropy (traceMiddle X) + vnEntropy (traceLeft X) -
      vnEntropy (traceLeft (traceLeft X)) - vnEntropy X := by
  open QAlgorithms.Papers.Independent.Gap48.P20 in
  have h := strongSubadditivity X hX
  -- The official lemma specifies each partial trace by the kept and forgotten projections.
  open QAlgorithms.Papers.Independent.Gap48.P20 in
  have e1 : redistributionMarginal X (fun p => (p.1, p.2.2)) (fun p => p.2.1) = traceMiddle X := by
    ext a b
    simp only [redistributionMarginal, traceMiddle, Fintype.sum_prod_type, Prod.ext_iff]
    simp [ite_and]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single b.1, Finset.sum_eq_single x, Finset.sum_eq_single b.2]
    all_goals (intros; simp_all)
    all_goals (intros; simp_all [eq_comm])
  open QAlgorithms.Papers.Independent.Gap48.P20 in
  have e2 : redistributionMarginal X (fun p => p.2) (fun p => p.1) = traceLeft X := by
    ext a b
    simp only [redistributionMarginal, traceLeft, Matrix.of_apply, Fintype.sum_prod_type, Prod.ext_iff]
    simp [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq']
  open QAlgorithms.Papers.Independent.Gap48.P20 in
  have e3 : redistributionMarginal X (fun p => p.2.2) (fun p => (p.1, p.2.1)) =
      traceLeft (traceLeft X) := by
    ext a b
    simp only [redistributionMarginal, traceLeft, Matrix.of_apply, Fintype.sum_prod_type, Prod.ext_iff]
    simp [ite_and]
    rw [Finset.sum_comm (s := Finset.univ (α := J))]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
    all_goals (intros; simp_all)
    all_goals (intros; simp_all [eq_comm])
  simp only [QAlgorithms.Papers.Independent.Gap48.P20.subsystemEntropy, e1, e2, e3] at h
  rw [vn_decEq (traceMiddle X) _ (inferInstance : DecidableEq (A × B)),
    vn_decEq (traceLeft X) _ (inferInstance : DecidableEq (J × B)),
    vn_decEq (traceLeft (traceLeft X)) _ (inferInstance : DecidableEq B),
    vn_decEq X _ (inferInstance : DecidableEq (A × (J × B)))] at h
  exact h

private lemma vn_cond_concave {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
    [DecidableEq A] [DecidableEq B] [DecidableEq J] [Nonempty A] [Nonempty B]
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (X : J → Matrix (A × B) (A × B) ℂ) (hX : ∀ j, IsDensityMatrix (X j)) :
    ∑ j, w j * (vnEntropy (X j) - vnEntropy (traceLeft (X j))) ≤
      vnEntropy (∑ j, w j • X j) - vnEntropy (∑ j, w j • traceLeft (X j)) := by
  have : Nonempty J := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at ht
  let e : (A × B) × J ≃ A × (J × B) :=
    ⟨fun p => (p.1.1, (p.2, p.1.2)), fun q => ((q.1, q.2.2), q.2.1), fun _ => rfl, fun _ => rfl⟩
  let swap : B × J ≃ J × B := Equiv.prodComm B J
  let Bl := blockDiagonal fun j => w j • X j
  let τ := reindex e e Bl
  have hBl : Bl.PosSemidef := block_psd _ fun j => real_smul_psd (hX j).1 (hw j)
  have hτ : IsDensityMatrix τ := by
    refine ⟨hBl.submatrix _, ?_⟩
    change (reindex e e Bl).trace = _
    rw [trace_reind_inner, Matrix.trace_blockDiagonal]
    simp only [Matrix.trace_smul, (hX _).2, Complex.real_smul, mul_one]
    exact_mod_cast ht
  have e1 : traceMiddle τ = ∑ j, w j • X j := by
    ext a b
    simp [τ, Bl, e, traceMiddle, blockDiagonal_apply, Matrix.sum_apply]
  have e2 : traceLeft τ = reindex swap swap (blockDiagonal fun j => w j • traceLeft (X j)) := by
    ext a b
    simp only [traceLeft, τ, reindex_apply, submatrix_apply, of_apply, Bl, blockDiagonal_apply,
      e, swap, Equiv.coe_fn_symm_mk, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.fst_swap,
      Prod.snd_swap, Matrix.smul_apply]
    split_ifs <;> simp [Finset.smul_sum]
  have e3 : traceLeft (traceLeft τ) = ∑ j, w j • traceLeft (X j) := by
    rw [e2]
    ext a b
    simp [traceLeft, swap, blockDiagonal_apply, Matrix.sum_apply]
  have h1 : vnEntropy τ = ∑ j, (w j * vnEntropy (X j) + Real.negMulLog (w j) / Real.log 2) := by
    rw [entropy_reind _ _ hBl.1, entropy_blocks _ (fun j => (real_smul_psd (hX j).1 (hw j)).1)]
    congr 1; funext j
    rw [vn_smul _ (hX j).1.1, (hX j).2, Complex.one_re, mul_one]
  have hY := fun j => traceLeft_density (hX j)
  have h2 : vnEntropy (traceLeft τ) =
      ∑ j, (w j * vnEntropy (traceLeft (X j)) + Real.negMulLog (w j) / Real.log 2) := by
    rw [e2, entropy_reind _ _ (block_psd _ fun j => real_smul_psd (hY j).1 (hw j)).1,
      entropy_blocks _ (fun j => (real_smul_psd (hY j).1 (hw j)).1)]
    congr 1; funext j
    rw [vn_smul _ (hY j).1.1, (hY j).2, Complex.one_re, mul_one]
  have h := ssa τ hτ
  rw [e1, e3, h1, h2] at h
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib] at *
  linarith

private lemma vn_concave {A J : Type} [Fintype A] [Fintype J] [DecidableEq A] [DecidableEq J]
    [Nonempty A] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (X : J → Matrix A A ℂ) (hX : ∀ j, IsDensityMatrix (X j)) :
    ∑ j, w j * vnEntropy (X j) ≤ vnEntropy (∑ j, w j • X j) := by
  let e : A ≃ A × (PUnit : Type) := (Equiv.prodPUnit A).symm
  let R := Matrix.reindexLinearEquiv ℝ ℂ e e
  have hmat (M : Matrix A A ℂ) : (R M).trace = M.trace := trace_reind_inner e M
  have hnorm (M : Matrix A A ℂ) (hM : IsDensityMatrix M) : IsDensityMatrix (R M) :=
    ⟨hM.1.submatrix _, (hmat M).trans hM.2⟩
  have hunit (M : Matrix A A ℂ) (hM : M.trace = 1) : traceLeft (R M) = 1 := by
    ext i j
    have eq : traceLeft (R M) i j = M.trace := rfl
    rw [eq, hM]; simp
  have h := vn_cond_concave w hw ht (fun j => R (X j)) (fun j => hnorm _ (hX j))
  have hv (j : J) : vnEntropy (R (X j)) = vnEntropy (X j) := entropy_reind e _ (hX j).1.1
  have hs : (∑ j, w j • R (X j)) = R (∑ j, w j • X j) := by
    rw [map_sum]
    rfl
  have ht' : (∑ j, w j • (1 : Matrix PUnit PUnit ℂ)) = 1 := by
    rw [← Finset.sum_smul, ht, one_smul]
  simp only [hv, fun j => hunit _ (hX j).2, vn_one, sub_zero, hs] at h
  rw [show (∑ j, w j • (1 : Matrix PUnit PUnit ℂ)) = 1 from ht', vn_one, sub_zero] at h
  have hm := density_sum w X hw ht hX
  exact (entropy_reind e _ hm.1.1) ▸ h


section Attainment

open Set

private theorem compact_convex_hull {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {S : Set V} (hS : IsCompact S) (hne : S.Nonempty) :
    IsCompact (convexHull ℝ S) := by
  classical
  let N := Module.finrank ℝ V + 1
  let P : Set ((Fin N → ℝ) × (Fin N → V)) :=
    stdSimplex ℝ (Fin N) ×ˢ Set.pi Set.univ (fun _ => S)
  let f : ((Fin N → ℝ) × (Fin N → V)) → V := fun q => ∑ i, q.1 i • q.2 i
  have hP : IsCompact P := (isCompact_stdSimplex ℝ _).prod (isCompact_univ_pi fun _ => hS)
  have hf : Continuous f := by
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).smul
      ((continuous_apply i).comp continuous_snd)
  have eq : convexHull ℝ S = f '' P := by
    ext x
    constructor
    · intro hx
      obtain ⟨L, _, a, w, ha, hind, hw, htotal, hval⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hb : Fintype.card L ≤ N := hind.card_le_finrank_succ.trans
        (Nat.succ_le_succ (Submodule.finrank_le _))
      let inj : L ↪ Fin N := (Fintype.equivFin L).toEmbedding.trans (Fin.castLEEmb hb)
      let w' := Function.extend inj w (fun _ => 0)
      let a' := Function.extend inj a (fun _ => hne.choose)
      have hweight (i : L) : w' (inj i) = w i := inj.injective.extend_apply w _ i
      have hpoint (i : L) : a' (inj i) = a i := inj.injective.extend_apply a _ i
      have hzero (j : Fin N) (hj : j ∉ Set.range inj) : w' j = 0 :=
        Function.extend_apply' w _ j hj
      have hsum {M : Type} [AddCommMonoid M] (g : Fin N → M)
          (hg : ∀ j ∉ Set.range inj, g j = 0) : ∑ j, g j = ∑ i, g (inj i) := by
        rw [← Finset.sum_map]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        apply hg
        rintro ⟨i, rfl⟩
        exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      refine ⟨(w', a'), ⟨⟨fun j => ?_, ?_⟩, ?_⟩, ?_⟩
      · change 0 ≤ w' j
        by_cases hj : j ∈ Set.range inj
        · obtain ⟨i, rfl⟩ := hj
          simpa only [hweight] using (hw i).le
        · rw [hzero j hj]
      · change ∑ j, w' j = 1
        rw [hsum w' hzero]
        simpa only [hweight] using htotal
      · intro j _
        change a' j ∈ S
        by_cases hj : j ∈ Set.range inj
        · obtain ⟨i, rfl⟩ := hj
          rw [show a' (inj i) = a i from hpoint i]
          exact ha (Set.mem_range_self i)
        · simpa only [a', Function.extend_apply' a _ j hj] using hne.choose_spec
      · change (∑ j, w' j • a' j) = x
        rw [hsum (fun j => w' j • a' j) (fun j hj => by rw [hzero j hj, zero_smul])]
        simpa only [hweight, hpoint] using hval
    · rintro ⟨⟨w, a⟩, hp, rfl⟩
      exact mem_convexHull_iff_exists_fintype.mpr
        ⟨Fin N, inferInstance, w, a, hp.1.1, hp.1.2, fun i => hp.2 i trivial, rfl⟩
  rw [eq]
  exact hP.image hf

variable {I B E : Type} [Fintype I] [Fintype B] [Fintype E]
variable [DecidableEq I] [DecidableEq B] [DecidableEq E]

private abbrev Stats (I : Type) := Matrix I I ℂ × (ℝ × ℝ)

private def moment (U : Dilation I B E) (X : Matrix I I ℂ) : Stats I :=
  (X, vnEntropy X, vnEntropy (complementaryChannel U X))

private def moments (U : Dilation I B E) : Set (Stats I) :=
  convexHull ℝ (moment U '' {X | IsDensityMatrix X})

private def ensMoment (U : Dilation I B E) (e : MixedEnsemble I) : Stats I :=
  (e.avg, e.cost, e.expect (fun X => vnEntropy (complementaryChannel U X)))

private theorem ensMoment_eq_sum (U : Dilation I B E) (e : MixedEnsemble I) :
    ensMoment U e = ∑ x, e.prob x • moment U (e.state x) := by
  ext <;> simp [ensMoment, MixedEnsemble.avg, MixedEnsemble.expect, MixedEnsemble.cost, moment,
    Prod.fst_sum, Prod.snd_sum]

private theorem mem_moments (U : Dilation I B E) (q : Stats I) :
    q ∈ moments U ↔ ∃ e : MixedEnsemble I, ensMoment U e = q := by
  constructor
  · intro h
    obtain ⟨L, _, w, a, hw, ht, hs, hsum⟩ := mem_convexHull_iff_exists_fintype.mp h
    choose X hX hmat using hs
    let e := mkMixed w X hw ht hX
    refine ⟨e, ?_⟩
    have hval : ensMoment U e = ∑ i, w i • moment U (X i) := by
      rw [ensMoment_eq_sum]
      exact (Fintype.equivFin L).symm.sum_comp (fun i => w i • moment U (X i))
    rw [hval]
    simpa only [hmat] using hsum
  · rintro ⟨e, rfl⟩
    exact mem_convexHull_iff_exists_fintype.mpr ⟨Fin e.labels, inferInstance, e.prob,
      fun i => moment U (e.state i), e.prob_nonneg, e.prob_sum, fun i => ⟨_, e.density i, rfl⟩,
      (ensMoment_eq_sum U e).symm⟩

private theorem moments_avg_density (U : Dilation I B E) {q : Stats I} (hq : q ∈ moments U) :
    IsDensityMatrix q.1 := by
  obtain ⟨e, rfl⟩ := (mem_moments U q).mp hq
  exact e.avg_density

private theorem compact_moments [Nonempty I] (U : Dilation I B E) (hU : IsIsometry U) :
    IsCompact (moments U) := by
  refine compact_convex_hull (compact_density.image_of_continuousOn ?_) ?_
  · exact continuous_id.continuousOn.prodMk (continuousOn_entropy.prodMk
      (continuousOn_entropy.comp (complementaryLinear U).continuous_of_finiteDimensional.continuousOn
        fun X hX => complementary_density hU hX))
  · obtain ⟨e⟩ := (mixed_nonempty : Nonempty (MixedEnsemble I))
    exact ⟨_, _, e.density ⟨0, e.labels_pos⟩, rfl⟩

private def rate (U : Dilation I B E) (q : Stats I) : ℝ × ℝ :=
  (q.2.1 + vnEntropy (receiverChannel U q.1) - q.2.2, q.2.1)

private theorem continuousOn_rate (U : Dilation I B E) (hU : IsIsometry U) :
    ContinuousOn (rate U) (moments U) := by
  have hc : Continuous (fun q : Stats I => receiverChannel U q.1) :=
    (receiverLinear U).continuous_of_finiteDimensional.comp continuous_fst
  exact ((continuous_fst.comp continuous_snd).continuousOn.add
    (continuousOn_entropy.comp hc.continuousOn fun _ hq =>
      receiver_density hU (moments_avg_density U hq))).sub
      (continuous_snd.comp continuous_snd).continuousOn |>.prodMk
      (continuous_fst.comp continuous_snd).continuousOn

private theorem rate_ensMoment (U : Dilation I B E) (e : MixedEnsemble I) :
    rate U (ensMoment U e) = (e.cost + e.base U, e.cost) := by
  ext
  · simp only [rate, ensMoment, MixedEnsemble.base]
    ring
  · rfl

private def rawRates (U : Dilation I B E) : Set (ℝ × ℝ) := rate U '' moments U

private theorem mem_rawRates (U : Dilation I B E) (r : ℝ × ℝ) :
    r ∈ rawRates U ↔ ∃ e : MixedEnsemble I, r = (e.cost + e.base U, e.cost) := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨e, rfl⟩ := (mem_moments U q).mp hq
    exact ⟨e, rate_ensMoment U e⟩
  · rintro ⟨e, rfl⟩
    exact ⟨_, (mem_moments U _).mpr ⟨e, rfl⟩, rate_ensMoment U e⟩

private theorem ce_attained [Nonempty I] (U : Dilation I B E) (hU : IsIsometry U) (lam : ℝ) :
    ∃ v, IsGreatest (purifiedValues (ceScore U lam)) v := by
  let weight : ℝ × ℝ → ℝ := fun r => r.1 - lam * r.2
  have hw : Continuous weight := continuous_fst.sub (continuous_const.mul continuous_snd)
  have hraw : IsCompact (rawRates U) := (compact_moments U hU).image_of_continuousOn (continuousOn_rate U hU)
  have he : purifiedValues (ceScore U lam) = weight '' rawRates U := by
    ext x
    rw [mem_mixed_values]
    constructor
    · rintro ⟨e, rfl⟩
      refine ⟨_, (mem_rawRates U _).mpr ⟨e, rfl⟩, ?_⟩
      dsimp [weight]
      ring
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨e, rfl⟩ := (mem_rawRates U r).mp hr
      refine ⟨e, ?_⟩
      dsimp [weight]
      ring
  rw [he]
  obtain ⟨e⟩ := (mixed_nonempty : Nonempty (MixedEnsemble I))
  exact (hraw.image hw).exists_isGreatest
    (Nonempty.image weight ⟨_, (mem_rawRates U _).mpr ⟨e, rfl⟩⟩)

private theorem oneCE_closed [Nonempty I] (U : Dilation I B E) (hU : IsIsometry U) :
    IsClosed (oneCE U) := by
  let cone : Set (ℝ × ℝ) := {r | r.1 ≤ 0 ∧ 0 ≤ r.2}
  let quadrant : Set (ℝ × ℝ) := {r | 0 ≤ r.1 ∧ 0 ≤ r.2}
  have hc : IsClosed cone :=
    (isClosed_le continuous_fst continuous_const).inter (isClosed_le continuous_const continuous_snd)
  have hq : IsClosed quadrant :=
    (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_const continuous_snd)
  have hz : IsCompact (rawRates U) := (compact_moments U hU).image_of_continuousOn (continuousOn_rate U hU)
  have he : oneCE U = quadrant ∩ (rawRates U + cone) := by
    ext r
    rw [mem_mixed_region]
    constructor
    · rintro ⟨hrc, hre, e, hi, hj⟩
      refine ⟨⟨hrc, hre⟩, Set.mem_add.mpr ⟨_, (mem_rawRates U _).mpr ⟨e, rfl⟩,
        (r.1 - (e.cost + e.base U), r.2 - e.cost), ⟨sub_nonpos.mpr hi, sub_nonneg.mpr hj⟩, ?_⟩⟩
      ext <;> simp
    · rintro ⟨⟨hrc, hre⟩, hr⟩
      obtain ⟨v, hv, w, hw, rfl⟩ := Set.mem_add.mp hr
      obtain ⟨e, rfl⟩ := (mem_rawRates U v).mp hv
      exact ⟨hrc, hre, e, add_le_of_nonpos_right hw.1, le_add_of_nonneg_right hw.2⟩
  rw [he]
  exact hq.inter (hc.add_left_of_isCompact hz)

end Attainment

section RankOne

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem pure_marginal_entropy (v : EuclideanSpace ℂ (I × J)) :
    vnEntropy (traceLeft (pureDensity v)) = vnEntropy (traceRight (pureDensity v)) := by
  let A : Matrix I J ℂ := of fun i j => v (i, j)
  have hr : traceRight (pureDensity v) = A * Aᴴ := by
    ext i k; simp [traceRight, pureDensity, A, Matrix.mul_apply]
  have hl : traceLeft (pureDensity v) = (Aᴴ * A)ᵀ := by
    ext j k
    simp [traceLeft, pureDensity, A, Matrix.mul_apply, mul_comm]
  rw [hr, hl, entropy_eq_harlow (isHermitian_mul_conjTranspose_self A),
    entropy_eq_harlow (isHermitian_conjTranspose_mul_self A).transpose,
    HarlowTASI.vonNeumannEntropy_transpose,
    HarlowTASI.vonNeumannEntropy_mul_conjTranspose_comm A]

private theorem entropy_pure (v : EuclideanSpace ℂ I) (hv : ‖v‖ = 1) :
    vnEntropy (pureDensity v) = 0 := by
  let A : Matrix I Unit ℂ := of fun i _ => v i
  have h1 : pureDensity v = A * Aᴴ := by
    ext i j; simp [pureDensity, A, Matrix.mul_apply]
  have h2 : Aᴴ * A = 1 := by
    ext i j
    cases i; cases j
    have ht := (pureDensity_density v hv).2
    simp only [Matrix.trace, pureDensity, Matrix.diag_apply, Matrix.of_apply] at ht
    simpa [Matrix.mul_apply, A, mul_comm] using ht
  rw [h1, entropy_eq_harlow (isHermitian_mul_conjTranspose_self A),
    HarlowTASI.vonNeumannEntropy_mul_conjTranspose_comm A, h2,
    ← entropy_eq_harlow Matrix.isHermitian_one, vn_one]

variable [Nonempty I]

private def normalizeVector (v : EuclideanSpace ℂ I) : EuclideanSpace ℂ I :=
  if v = 0 then EuclideanSpace.single (Classical.choice (inferInstance : Nonempty I)) 1
  else ((‖v‖ : ℂ)⁻¹) • v

private theorem normalizeVector_norm (v : EuclideanSpace ℂ I) : ‖normalizeVector v‖ = 1 := by
  unfold normalizeVector
  split_ifs with h
  · simp
  · have hne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr h
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hne]

private theorem weight_pure (v : EuclideanSpace ℂ I) :
    (‖v‖ ^ 2 : ℝ) • pureDensity (normalizeVector v) = pureDensity v := by
  unfold normalizeVector
  split_ifs with h
  · subst v
    ext i j
    simp [pureDensity]
  · have hne : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h)
    ext i j
    simp only [pureDensity, Matrix.smul_apply, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul,
      map_mul, map_inv₀, Complex.conj_ofReal, Complex.real_smul, Complex.ofReal_pow]
    field_simp

private theorem pure_resolution {X : Matrix I I ℂ} (hX : IsDensityMatrix X) :
    ∃ p : I → ℝ, ∃ v : I → EuclideanSpace ℂ I,
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, ‖v i‖ = 1) ∧ ∑ i, p i • pureDensity (v i) = X := by
  let S := CFC.sqrt X
  let w : I → EuclideanSpace ℂ I := fun i => WithLp.toLp 2 (fun j => S j i)
  let p : I → ℝ := fun i => ‖w i‖ ^ 2
  have he : ∑ i, p i • pureDensity (normalizeVector (w i)) = X := by
    simp_rw [p, weight_pure]
    have hs : ∑ i, pureDensity (w i) = S * Sᴴ := by
      ext i j
      simp [Matrix.sum_apply, pureDensity, w, Matrix.mul_apply]
    rw [hs, show Sᴴ = S from (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).1.eq]
    exact CFC.sqrt_mul_sqrt_self X hX.1.nonneg
  refine ⟨p, fun i => normalizeVector (w i), fun _ => sq_nonneg _, ?_, fun i => normalizeVector_norm (w i), he⟩
  have ht := congrArg (fun Y : Matrix I I ℂ => Y.trace.re) he
  simpa only [Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, Complex.real_smul, Complex.ofReal_re,
    (pureDensity_density _ (normalizeVector_norm _)).2, mul_one, hX.2, Complex.one_re] using ht

end RankOne

section CombiningEnsembles

variable {I B E : Type} [Fintype I] [Fintype B] [Fintype E]
variable [DecidableEq I] [DecidableEq B] [DecidableEq E]
variable [Nonempty I] [Nonempty B] [Nonempty E]

private def MixedEnsemble.mix (e f : MixedEnsemble I) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    MixedEnsemble I :=
  mkMixed (Sum.elim (fun x => t * e.prob x) (fun y => (1 - t) * f.prob y))
    (Sum.elim e.state f.state)
    (fun s => Sum.casesOn s (fun x => mul_nonneg ht.1 (e.prob_nonneg x))
      (fun y => mul_nonneg (sub_nonneg.mpr ht.2) (f.prob_nonneg y)))
    (by simp [Fintype.sum_sum_type, ← Finset.mul_sum, e.prob_sum, f.prob_sum])
    (fun s => Sum.casesOn s e.density f.density)

private theorem mix_avg (e f : MixedEnsemble I) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    (e.mix f t ht).avg = t • e.avg + (1 - t) • f.avg := by
  rw [MixedEnsemble.mix, mkMixed_avg]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, MixedEnsemble.avg, Finset.smul_sum, mul_smul]

private theorem mix_expect (e f : MixedEnsemble I) (t : ℝ) (ht : t ∈ Set.Icc 0 1)
    (g : Matrix I I ℂ → ℝ) :
    (e.mix f t ht).expect g = t * e.expect g + (1 - t) * f.expect g := by
  rw [MixedEnsemble.mix, mkMixed_expect]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, MixedEnsemble.expect, Finset.mul_sum, mul_assoc]

private theorem mix_cost (e f : MixedEnsemble I) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    (e.mix f t ht).cost = t * e.cost + (1 - t) * f.cost := mix_expect e f t ht _

private theorem mix_base (U : Dilation I B E) (hU : IsIsometry U) (e f : MixedEnsemble I)
    (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    t * e.base U + (1 - t) * f.base U ≤ (e.mix f t ht).base U := by
  have hp (i : Bool) : 0 ≤ (if i then t else 1 - t) := by
    cases i <;> simp [ht.1, sub_nonneg.mpr ht.2]
  have hs : ∑ i : Bool, (if i then t else 1 - t) = 1 := by simp [Fintype.sum_bool]
  have hv (i : Bool) : IsDensityMatrix
      (if i then receiverChannel U e.avg else receiverChannel U f.avg) := by
    split_ifs
    · exact receiver_density hU e.avg_density
    · exact receiver_density hU f.avg_density
  have he := vn_concave _ hp hs _ hv
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, add_comm] at he
  unfold MixedEnsemble.base
  rw [mix_expect, mix_avg]
  simp only [← receiverLinear_apply, map_add, map_smul] at he ⊢
  linarith only [he]

private theorem refineToPure (U : Dilation I B E) (hU : IsIsometry U) (e : MixedEnsemble I) :
    ∃ f : MixedEnsemble I, f.avg = e.avg ∧ f.cost = 0 ∧ e.base U ≤ f.base U := by
  classical
  choose p v hp hsum hv hmat using fun x => pure_resolution (e.density x)
  let q : Fin e.labels × I → ℝ := fun xi => e.prob xi.1 * p xi.1 xi.2
  let ρ : Fin e.labels × I → Matrix I I ℂ := fun xi => pureDensity (v xi.1 xi.2)
  have hq (xi) : 0 ≤ q xi := mul_nonneg (e.prob_nonneg xi.1) (hp xi.1 xi.2)
  have ht : ∑ xi, q xi = 1 := by
    simp only [q, Fintype.sum_prod_type, ← Finset.mul_sum, hsum, mul_one, e.prob_sum]
  have hd (xi) : IsDensityMatrix (ρ xi) := pureDensity_density _ (hv _ _)
  let f := mkMixed q ρ hq ht hd
  have ha : f.avg = e.avg := by
    dsimp [f]
    rw [mkMixed_avg, Fintype.sum_prod_type, MixedEnsemble.avg]
    simp only [q, ρ, mul_smul, ← Finset.smul_sum, hmat]
  have hc : f.cost = 0 := by
    unfold MixedEnsemble.cost
    dsimp [f]
    rw [mkMixed_expect]
    simp [ρ, fun xi : Fin e.labels × I => entropy_pure (v xi.1 xi.2) (hv _ _)]
  refine ⟨f, ha, hc, ?_⟩
  have hcond (x : Fin e.labels) :
      ∑ i, p x i * vnEntropy (complementaryChannel U (pureDensity (v x i))) ≤
      vnEntropy (complementaryChannel U (e.state x)) := by
    have hh := vn_concave (p x) (hp x) (hsum x) _
      (fun i => complementary_density hU (pureDensity_density _ (hv x i)))
    have hm : ∑ i, p x i • complementaryChannel U (pureDensity (v x i)) =
        complementaryChannel U (e.state x) := by
      simp only [← complementaryLinear_apply, ← map_smul, ← map_sum, hmat]
    exact hm ▸ hh
  unfold MixedEnsemble.base
  rw [ha, sub_le_sub_iff_left, show f = mkMixed q ρ hq ht hd from rfl, mkMixed_expect,
    Fintype.sum_prod_type, MixedEnsemble.expect]
  simp only [q, ρ, mul_assoc, ← Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hcond x) (e.prob_nonneg x)

private theorem reduceCost (U : Dilation I B E) (hU : IsIsometry U) (e : MixedEnsemble I)
    (s : ℝ) (h0 : 0 ≤ s) (hs : s ≤ e.cost) :
    ∃ f : MixedEnsemble I, f.cost = s ∧ e.base U ≤ f.base U := by
  by_cases hc : e.cost = 0
  · exact ⟨e, le_antisymm (hc ▸ h0) hs, le_rfl⟩
  obtain ⟨f, _, hf, hb⟩ := refineToPure U hU e
  have hpos : 0 < e.cost := lt_of_le_of_ne e.cost_nonneg (Ne.symm hc)
  let t := s / e.cost
  have ht : t ∈ Set.Icc 0 1 := ⟨div_nonneg h0 hpos.le, (div_le_one hpos).mpr hs⟩
  refine ⟨e.mix f t ht, ?_, ?_⟩
  · rw [mix_cost, hf, mul_zero, add_zero, div_mul_cancel₀ _ hc]
  · have hh := mix_base U hU e f t ht
    have hmix := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht.2)
    linarith only [hh, hmix]

end CombiningEnsembles

section ProductChannel

variable {I B E J D F : Type} [Fintype I] [Fintype B] [Fintype E]
variable [Fintype J] [Fintype D] [Fintype F]
variable [DecidableEq I] [DecidableEq J]

private def kernel (U : Dilation I B E) (i j : I) (b c : B) : ℂ :=
  ∑ e : E, U (b, e) i * conj (U (c, e) j)

private theorem receiver_apply (U : Dilation I B E) (X : Matrix I I ℂ) (b c : B) :
    receiverChannel U X b c = ∑ i, ∑ j, X i j * kernel U i j b c := by
  simp only [receiverChannel, traceRight, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, kernel, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    rw [Finset.sum_comm (s := Finset.univ (α := E))]
    enter [2, j]
    rw [Finset.sum_comm (s := Finset.univ (α := E))]
  conv_lhs => rw [Finset.sum_comm (s := Finset.univ (α := I))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => by
    simp only [starRingEnd_apply]
    ring

private theorem kernel_product (U : Dilation I B E) (V : Dilation J D F) (a a' : I × J)
    (b b' : B × D) :
    kernel (product U V) a a' b b' = kernel U a.1 a'.1 b.1 b'.1 * kernel V a.2 a'.2 b.2 b'.2 := by
  simp only [kernel, product, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, map_mul]
  conv_rhs => rw [Finset.sum_comm (s := Finset.univ (α := F))]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring

private theorem kernel_trace (U : Dilation I B E) (hU : IsIsometry U) (i j : I) :
    ∑ b, kernel U i j b b = if i = j then 1 else 0 := by
  have hh := congrFun (congrFun hU j) i
  simpa [kernel, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.one_apply, eq_comm, mul_comm] using hh

private def swapDilation (U : Dilation I B E) : Dilation I E B := fun eb i => U eb.swap i

private theorem receiver_swap (U : Dilation I B E) (X : Matrix I I ℂ) :
    receiverChannel (swapDilation U) X = complementaryChannel U X := rfl

private theorem complementary_apply (U : Dilation I B E) (X : Matrix I I ℂ) (e f : E) :
    complementaryChannel U X e f = ∑ i, ∑ j, X i j * kernel (swapDilation U) i j e f := by
  rw [← receiver_swap, receiver_apply]

private theorem swap_isometry (U : Dilation I B E) (hU : IsIsometry U) :
    IsIsometry (swapDilation U) := by
  change (swapDilation U)ᴴ * swapDilation U = 1
  -- Reordering the output rows does not affect their Gram matrix.
  have h : (swapDilation U)ᴴ * swapDilation U = Uᴴ * U := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, swapDilation]
    exact (Equiv.prodComm E B).sum_comp (fun be => star (U be i) * U be j)
  exact h.trans hU

private theorem kernel_complementary_product (U : Dilation I B E) (V : Dilation J D F)
    (a a' : I × J) (p p' : E × F) :
    kernel (swapDilation (product U V)) a a' p p' =
      kernel (swapDilation U) a.1 a'.1 p.1 p'.1 * kernel (swapDilation V) a.2 a'.2 p.2 p'.2 :=
  kernel_product (swapDilation U) (swapDilation V) a a' p p'

private theorem contract_receiver (U : Dilation I B E) (V : Dilation J D F) (hV : IsIsometry V)
    (X : Matrix (I × J) (I × J) ℂ) :
    traceRight (receiverChannel (product U V) X) = receiverChannel U (traceRight X) := by
  ext b c
  simp only [traceRight, Matrix.of_apply]
  simp only [receiver_apply, kernel_product, Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm (s := Finset.univ (α := D))]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [Finset.sum_comm (s := Finset.univ (α := D))]
  conv_lhs => enter [2, k]; rw [Finset.sum_comm (s := Finset.univ (α := D))]
  conv_lhs => rw [Finset.sum_comm (s := Finset.univ (α := J))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => rw [Finset.sum_comm (s := Finset.univ (α := D))]
  simp_rw [← mul_assoc, ← Finset.mul_sum, kernel_trace V hV]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem contract_receiver_left (U : Dilation I B E) (V : Dilation J D F) (hU : IsIsometry U)
    (X : Matrix (I × J) (I × J) ℂ) :
    traceLeft (receiverChannel (product U V) X) = receiverChannel V (traceLeft X) := by
  ext b c
  simp only [traceLeft, Matrix.of_apply]
  simp only [receiver_apply, kernel_product, Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm (s := Finset.univ (α := B))]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm (s := Finset.univ (α := B))]
  conv_lhs => rw [Finset.sum_comm (s := Finset.univ (α := I))]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => enter [2, i]; enter [2, b']; rw [Finset.sum_comm (s := Finset.univ (α := I))]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm (s := Finset.univ (α := B))]
  conv_lhs => rw [Finset.sum_comm (s := Finset.univ (α := I))]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [Finset.sum_comm (s := Finset.univ (α := B))]
  simp_rw [show ∀ (x y z : ℂ), x * (y * z) = (x * z) * y from fun _ _ _ => by ring]
  simp_rw [← Finset.mul_sum, kernel_trace U hU]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem contract_complementary (U : Dilation I B E) (V : Dilation J D F) (hV : IsIsometry V)
    (X : Matrix (I × J) (I × J) ℂ) :
    traceRight (complementaryChannel (product U V) X) = complementaryChannel U (traceRight X) :=
  contract_receiver (swapDilation U) (swapDilation V) (swap_isometry V hV) X

private theorem product_isometry (U : Dilation I B E) (V : Dilation J D F)
    (hU : IsIsometry U) (hV : IsIsometry V) : IsIsometry (product U V) := by
  have h (i j : I × J) : ∑ b, kernel (product U V) i j b b = (1 : Matrix (I × J) (I × J) ℂ) j i := by
    rw [Fintype.sum_prod_type]
    simp only [kernel_product, ← Finset.mul_sum, kernel_trace U hU, ← Finset.sum_mul, kernel_trace V hV]
    by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;>
      simp [Matrix.one_apply, Prod.ext_iff, h₁, h₂, eq_comm]
  ext j i
  convert h i j using 1
  simp only [kernel, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  simp only [starRingEnd_apply, mul_comm]

private theorem receiver_tensor (U : Dilation I B E) (V : Dilation J D F)
    (X : Matrix I I ℂ) (Y : Matrix J J ℂ) :
    receiverChannel (product U V) (X ⊗ₖ Y) = (receiverChannel U X) ⊗ₖ (receiverChannel V Y) := by
  ext b c
  change receiverChannel (product U V) (X ⊗ₖ Y) b c =
    receiverChannel U X b.1 c.1 * receiverChannel V Y b.2 c.2
  simp only [receiver_apply, kernel_product, Matrix.kronecker_apply, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm (s := Finset.univ (α := J))]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem complementary_tensor (U : Dilation I B E) (V : Dilation J D F)
    (X : Matrix I I ℂ) (Y : Matrix J J ℂ) :
    complementaryChannel (product U V) (X ⊗ₖ Y) =
      (complementaryChannel U X) ⊗ₖ (complementaryChannel V Y) :=
  receiver_tensor (swapDilation U) (swapDilation V) X Y

end ProductChannel

section HadamardMeasurement

variable {I B E : Type} [Fintype I] [Fintype B] [Fintype E]
variable [DecidableEq I] [DecidableEq B] [DecidableEq E]
variable [Nonempty I] [Nonempty E]

open QAlgorithms.Papers.Independent.Claimed50.P24 (ChannelEB)
open QAlgorithms.Papers.Independent.Dependency50.P41 (EntanglementBreaking)

/-- A rank-one measurement on the input with a prepared environment state for each outcome. -/
private structure EnvironmentMeasurement (U : Dilation I B E) where
  labels : ℕ
  row : (Fin labels × I) → I → ℂ
  prepare : (Fin labels × I) → Matrix E E ℂ
  prepared_density : ∀ y, IsDensityMatrix (prepare y)
  kernel_eq : ∀ i j e f, kernel (swapDilation U) i j e f =
    ∑ y, row y i * conj (row y j) * prepare y e f

private theorem hadamard_measurement (U : Dilation I B E) (hU : Hadamard U) :
    Nonempty (EnvironmentMeasurement U) := by
  classical
  let α := Fintype.equivFin I
  let β := Fintype.equivFin E
  let d := Fintype.card I
  have hd : (0 : ℝ) < d := by exact_mod_cast (Fintype.card_pos (α := I))
  let c := (Real.sqrt (d : ℝ))⁻¹
  have hc : c ^ 2 = (d : ℝ)⁻¹ := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt hd.le]
  let ψ : EuclideanSpace ℂ (Fin d × Fin d) :=
    WithLp.toLp 2 fun ij => if ij.1 = ij.2 then (c : ℂ) else 0
  have hv : ‖ψ‖ = 1 := by
    have hm : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp only [ψ, PiLp.toLp_apply, apply_ite (fun z : ℂ => ‖z‖), norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0),
        Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
      exact mul_inv_cancel₀ hd.ne'
    nlinarith [norm_nonneg ψ]
  let N : Superop (Fin d) (Fin (Fintype.card E)) := fun ρ e f =>
    complementaryChannel U (fun i j => ρ (α i) (α j)) (β.symm e) (β.symm f)
  have hsep := hU
  change EntanglementBreaking (Fintype.card_pos (α := I)) (Fintype.card_pos (α := E)) N at hsep
  have : Nonempty (Fin d) := ⟨⟨0, Fintype.card_pos⟩⟩
  have : Nonempty (Fin (Fintype.card E)) := ⟨⟨0, Fintype.card_pos⟩⟩
  obtain ⟨m, w, A, T, hw, _, hs, hmat⟩ := hsep ψ hv
  let A' (y : Fin m) : Matrix I I ℂ := (A y).submatrix α α
  let T' (y : Fin m) : Matrix E E ℂ := (T y).submatrix β β
  have ha (y : Fin m) : IsDensityMatrix (A' y) := ⟨(hs y).1.1.submatrix _,
    (trace_reindex α (A y)).trans (hs y).1.2⟩
  have ht (y : Fin m) : IsDensityMatrix (T' y) := ⟨(hs y).2.1.submatrix _,
    (trace_reindex β (T y)).trans (hs y).2.2⟩
  choose p v hp _ _ hpure using fun y => pure_resolution (ha y)
  let r (y : Fin m × I) (i : I) : ℂ := (Real.sqrt ((d : ℝ) * w y.1 * p y.1 y.2) : ℂ) * v y.1 y.2 i
  refine ⟨⟨m, r, fun y => T' y.1, fun y => ht y.1, ?_⟩⟩
  intro i j e f
  have lhs : idTensorSuperop N (pureDensity ψ) (α i, β e) (α j, β f) =
      ((d : ℝ)⁻¹ : ℂ) * kernel (swapDilation U) i j e f := by
    change complementaryChannel U
      (fun a b => pureDensity ψ (α i, α a) (α j, α b)) (β.symm (β e)) (β.symm (β f)) = _
    rw [β.symm_apply_apply, β.symm_apply_apply]
    rw [complementary_apply U (fun a b : I => pureDensity ψ (α i, α a) (α j, α b)) e f]
    simp only [pureDensity, Matrix.of_apply, ψ, PiLp.toLp_apply, apply_ite (starRingEnd ℂ), map_zero,
      Complex.conj_ofReal, EmbeddingLike.apply_eq_iff_eq, ite_mul, mul_ite, zero_mul, mul_zero]
    simp [Finset.sum_ite_eq, show ((c : ℂ) * (c : ℂ)) = ((d : ℝ)⁻¹ : ℂ) by exact_mod_cast
      (show c * c = (d : ℝ)⁻¹ by simpa [pow_two] using hc)]
  have heq := congrFun (congrFun hmat (α i, β e)) (α j, β f)
  rw [lhs] at heq
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply] at heq
  have heq' := congrArg (fun z : ℂ => (d : ℂ) * z) heq
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [← mul_assoc, Complex.ofReal_inv, Complex.ofReal_natCast, mul_inv_cancel₀ hd', one_mul] at heq'
  rw [show kernel (swapDilation U) i j e f =
      (d : ℂ) * ∑ y, (w y : ℂ) * (A y (α i) (α j) * T y (β e) (β f)) from heq']
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hm := congrFun (congrFun (hpure y) i) j
  simp only [Matrix.sum_apply, Matrix.smul_apply, pureDensity, Matrix.of_apply,
    Complex.real_smul, A', Matrix.submatrix_apply] at hm
  rw [← hm]
  simp only [Finset.sum_mul, Finset.mul_sum, r, map_mul, Complex.conj_ofReal, T', Matrix.submatrix_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  let s := Real.sqrt ((d : ℝ) * w y * p y a)
  have hv' : ((s : ℂ) * (s : ℂ)) = (d : ℂ) * (w y : ℂ) * (p y a : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (mul_nonneg (mul_nonneg hd.le (hw y)) (hp y a))
  change _ = ((s : ℂ) * v y a i) * ((s : ℂ) * conj (v y a j)) * T y (β e) (β f)
  rw [show ∀ (a b c d : ℂ), (a * b) * (a * c) * d = (a * a) * (b * c) * d by intros; ring, hv']
  ring

omit [DecidableEq B] in
private theorem measurement_complete (U : Dilation I B E) (hU : IsIsometry U)
    (M : EnvironmentMeasurement U) (i j : I) :
    ∑ y, M.row y i * conj (M.row y j) = if i = j then 1 else 0 := by
  have ht := kernel_trace (swapDilation U) (swap_isometry U hU) i j
  simp only [M.kernel_eq] at ht
  rw [Finset.sum_comm] at ht
  simp only [← Finset.mul_sum] at ht
  change (∑ y, M.row y i * conj (M.row y j) * (M.prepare y).trace) = _ at ht
  simpa only [(M.prepared_density _).2, mul_one] using ht

end HadamardMeasurement

section ConditionalBranches

variable {I J R B E D F : Type}
variable [Fintype I] [Fintype J] [Fintype R] [Fintype B] [Fintype E] [Fintype D] [Fintype F]
variable [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq E] [DecidableEq F]
variable [Nonempty I] [Nonempty J] [Nonempty R] [Nonempty E] [Nonempty F]

private def branchVector (row : I → ℂ) (ψ : EuclideanSpace ℂ (R × (I × J))) :
    EuclideanSpace ℂ (R × J) := WithLp.toLp 2 fun rj => ∑ i, row i * ψ (rj.1, (i, rj.2))

private def discardMiddle (X : Matrix (R × (I × J)) (R × (I × J)) ℂ) : Matrix (R × J) (R × J) ℂ :=
  fun a b => ∑ i, X (a.1, (i, a.2)) (b.1, (i, b.2))

private theorem conditional_sum (U : Dilation I B E) (hU : IsIsometry U)
    (M : EnvironmentMeasurement U) (ψ : EuclideanSpace ℂ (R × (I × J))) :
    (∑ y, pureDensity (branchVector (M.row y) ψ)) = discardMiddle (pureDensity ψ) := by
  ext a b
  simp only [Matrix.sum_apply, pureDensity, Matrix.of_apply, discardMiddle, branchVector, PiLp.toLp_apply,
    map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    rw [Finset.sum_comm (s := Finset.univ (α := Fin M.labels × I))]
    enter [2, i]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin M.labels × I))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (j : I) :
      (∑ y, M.row y j * ψ (a.1, (j, a.2)) * (conj (M.row y i) * conj (ψ (b.1, (i, b.2))))) =
        if j = i then ψ (a.1, (i, a.2)) * conj (ψ (b.1, (i, b.2))) else 0 := by
    calc
      _ = (ψ (a.1, (j, a.2)) * conj (ψ (b.1, (i, b.2)))) *
          ∑ y, M.row y j * conj (M.row y i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      _ = _ := by rw [measurement_complete U hU M]; split_ifs with he <;> simp [he]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem discardMiddle_trace (X : Matrix (R × (I × J)) (R × (I × J)) ℂ) :
    (discardMiddle X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, discardMiddle, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_comm

private theorem discardMiddle_input (ψ : EuclideanSpace ℂ (R × (I × J))) :
    traceLeft (discardMiddle (pureDensity ψ)) = traceLeft (traceLeft (pureDensity ψ)) := by
  ext a b
  simp only [discardMiddle, traceLeft, Matrix.of_apply]
  exact Finset.sum_comm

private theorem discardMiddle_ref (ψ : EuclideanSpace ℂ (R × (I × J))) :
    traceRight (discardMiddle (pureDensity ψ)) = traceRight (pureDensity ψ) := by
  ext a b
  simp only [discardMiddle, traceRight, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

private theorem entropy_discardMiddle (ψ : EuclideanSpace ℂ (R × (I × J))) :
    vnEntropy (discardMiddle (pureDensity ψ)) = vnEntropy (traceRight (traceLeft (pureDensity ψ))) := by
  let v : EuclideanSpace ℂ (I × (R × J)) := WithLp.toLp 2 fun i => ψ (i.2.1, (i.1, i.2.2))
  have h := pure_marginal_entropy v
  convert h using 2
  · ext a b; rfl
  · ext a b
    simp only [traceLeft, traceRight, Matrix.of_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm

private theorem cond_pure_lower (U : Dilation I B E) (hU : IsIsometry U)
    (M : EnvironmentMeasurement U) (ψ : EuclideanSpace ℂ (R × (I × J))) (hψ : ‖ψ‖ = 1) :
    let X := traceLeft (pureDensity ψ)
    let p := fun y => ‖branchVector (M.row y) ψ‖ ^ 2
    let Y := fun y => traceLeft (pureDensity (normalizeVector (branchVector (M.row y) ψ)))
    (∑ y, p y) = 1 ∧ (∑ y, p y • Y y) = traceLeft X ∧
      vnEntropy X ≤ vnEntropy (traceRight X) + ∑ y, p y * vnEntropy (Y y) := by
  classical
  let w := fun y => branchVector (M.row y) ψ
  let p := fun y => ‖w y‖ ^ 2
  let Q := fun y => pureDensity (normalizeVector (w y))
  have hp (y) : 0 ≤ p y := sq_nonneg _
  have hQ (y) : IsDensityMatrix (Q y) := pureDensity_density _ (normalizeVector_norm (w y))
  have hs : ∑ y, p y • Q y = discardMiddle (pureDensity ψ) := by
    simp_rw [p, Q, weight_pure]
    exact conditional_sum U hU M ψ
  have ht : ∑ y, p y = 1 := by
    have tr := congrArg (fun X => Matrix.trace X |>.re) hs
    simpa only [Matrix.trace_sum, Matrix.trace_smul, (hQ _).2, Complex.real_smul, Complex.one_re,
      mul_one, Complex.ofReal_re, Complex.re_sum, discardMiddle_trace, pureDensity_trace, hψ, one_pow] using tr
  have hm : ∑ y, p y • traceLeft (Q y) = traceLeft (traceLeft (pureDensity ψ)) := by
    change (∑ y, p y • leftTraceLinear (Q y)) = _
    simp only [← map_smul, ← map_sum, hs]
    exact discardMiddle_input ψ
  change _ ∧ _ ∧ _
  refine ⟨ht, hm, ?_⟩
  -- Apply concavity to the reference and second input, with the reference in the conditioning slot.
  let e := Equiv.prodComm J R
  let Q' := fun y => (Q y).submatrix e e
  have hQ' (y) : IsDensityMatrix (Q' y) := ⟨(hQ y).1.submatrix _, (trace_reindex e _).trans (hQ y).2⟩
  have h := vn_cond_concave p hp ht Q' hQ'
  have h₁ (y) : vnEntropy (Q' y) = 0 := by
    rw [entropy_reindex e (Q y) (hQ y).1.isHermitian]
    exact entropy_pure _ (normalizeVector_norm (w y))
  have h₂ (y) : traceLeft (Q' y) = traceRight (Q y) := rfl
  have h₃ : (∑ y, p y • Q' y) = (discardMiddle (pureDensity ψ)).submatrix e e := by
    rw [← hs]
    ext a b
    simp [Q', Matrix.sum_apply, Matrix.smul_apply]
  have h₄ : (∑ y, p y • traceLeft (Q' y)) = traceRight (pureDensity ψ) := by
    simp only [h₂]
    change (∑ y, p y • rightTraceLinear (Q y)) = _
    simp only [← map_smul, ← map_sum, hs]
    exact discardMiddle_ref ψ
  have hherm : (discardMiddle (pureDensity ψ)).IsHermitian :=
    (hs ▸ density_sum p Q hp ht hQ).1.isHermitian
  simp only [h₁, h₂, zero_sub, mul_neg, Finset.sum_neg_distrib] at h
  rw [h₃, show (∑ y, p y • traceRight (Q y)) = _ by simpa only [h₂] using h₄,
    entropy_reindex e _ hherm, entropy_discardMiddle, ← pure_marginal_entropy ψ] at h
  have he (y : Fin M.labels × I) : vnEntropy (traceRight (Q y)) = vnEntropy (traceLeft (Q y)) :=
    (pure_marginal_entropy (normalizeVector (w y))).symm
  simp only [he] at h
  change vnEntropy (traceLeft (pureDensity ψ)) ≤
    vnEntropy (traceRight (traceLeft (pureDensity ψ))) + ∑ y, p y * vnEntropy (traceLeft (Q y))
  linarith only [h]

end ConditionalBranches

section EnvironmentBranches

variable {I J R B E D F : Type}
variable [Fintype I] [Fintype J] [Fintype R] [Fintype B] [Fintype E] [Fintype D] [Fintype F]
variable [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq E] [DecidableEq F]
variable [Nonempty I] [Nonempty J] [Nonempty R] [Nonempty E] [Nonempty F]

private theorem joint_environment (U : Dilation I B E) (V : Dilation J D F)
    (M : EnvironmentMeasurement U) (ψ : EuclideanSpace ℂ (R × (I × J))) :
    complementaryChannel (product U V) (traceLeft (pureDensity ψ)) =
      ∑ y, (M.prepare y) ⊗ₖ complementaryChannel V (traceLeft (pureDensity (branchVector (M.row y) ψ))) := by
  ext ef eg
  have rhs (y : Fin M.labels × I) :
      ((M.prepare y) ⊗ₖ complementaryChannel V (traceLeft (pureDensity (branchVector (M.row y) ψ)))) ef eg =
        M.prepare y ef.1 eg.1 * complementaryChannel V
          (traceLeft (pureDensity (branchVector (M.row y) ψ))) ef.2 eg.2 := rfl
  rw [Matrix.sum_apply]
  simp only [rhs]
  have hc (y : Fin M.labels × I) := complementary_apply V
    (traceLeft (pureDensity (branchVector (M.row y) ψ))) ef.2 eg.2
  simp only [hc, complementary_apply (product U V), kernel_complementary_product]
  conv_lhs => simp only [Fintype.sum_prod_type]
  simp only [M.kernel_eq, traceLeft, pureDensity, Matrix.of_apply, branchVector, PiLp.toLp_apply,
    map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  -- Put both expansions in outcome, second input, second input prime, reference, first input,
  -- first input prime order.
  conv_lhs => enter [2, i]; enter [2, j]; enter [2, k]; rw [Finset.sum_comm (s := Finset.univ (α := J))]
  conv_lhs => enter [2, i]; enter [2, j]; rw [Finset.sum_comm (s := Finset.univ (α := I))]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm (s := Finset.univ (α := J))]
  conv_lhs => rw [Finset.sum_comm (s := Finset.univ (α := I))]
  refine Finset.sum_congr (s₁ := Finset.univ (α := Fin M.labels × I)) rfl fun y _ => ?_
  conv_lhs => enter [2, i]; enter [2, j]; rw [Finset.sum_comm (s := Finset.univ (α := I))]
  conv_lhs => rw [Finset.sum_comm (s := Finset.univ (α := I))]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [Finset.sum_comm (s := Finset.univ (α := I))]
  refine Finset.sum_congr rfl fun l _ => ?_
  conv_lhs => enter [2, i]; rw [Finset.sum_comm (s := Finset.univ (α := I))]
  conv_lhs => rw [Finset.sum_comm (s := Finset.univ (α := I))]
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_rhs => rw [Finset.sum_comm (s := Finset.univ (α := I))]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

private theorem cond_environment_upper (U : Dilation I B E) (V : Dilation J D F)
    (hU : IsIsometry U) (hV : IsIsometry V) (M : EnvironmentMeasurement U)
    (ψ : EuclideanSpace ℂ (R × (I × J))) (hψ : ‖ψ‖ = 1) :
    let X := traceLeft (pureDensity ψ)
    let p := fun y => ‖branchVector (M.row y) ψ‖ ^ 2
    let Y := fun y => traceLeft (pureDensity (normalizeVector (branchVector (M.row y) ψ)))
    vnEntropy (complementaryChannel U (traceRight X)) +
        ∑ y, p y * vnEntropy (complementaryChannel V (Y y)) ≤
      vnEntropy (complementaryChannel (product U V) X) := by
  classical
  let X := traceLeft (pureDensity ψ)
  let w := fun y => branchVector (M.row y) ψ
  let p := fun y => ‖w y‖ ^ 2
  let Y := fun y => traceLeft (pureDensity (normalizeVector (w y)))
  let T := fun y => complementaryChannel V (Y y)
  have hp (y) : 0 ≤ p y := sq_nonneg _
  have ht : ∑ y, p y = 1 := (cond_pure_lower U hU M ψ hψ).1
  have hT (y) : IsDensityMatrix (T y) :=
    complementary_density hV (traceLeft_density (pureDensity_density _ (normalizeVector_norm (w y))))
  let Z := fun y => (T y) ⊗ₖ M.prepare y
  have hZ (y) : IsDensityMatrix (Z y) := ⟨(hT y).1.kronecker (M.prepared_density y).1,
    by simp [Z, Matrix.trace_kronecker, (hT y).2, (M.prepared_density y).2]⟩
  let swap := Equiv.prodComm F E
  have hm : (∑ y, p y • Z y) = (complementaryChannel (product U V) X).submatrix swap swap := by
    rw [show X = traceLeft (pureDensity ψ) from rfl, joint_environment U V M ψ]
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
      Z, swap, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, smul_eq_mul, Complex.real_smul]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hv : complementaryChannel V (traceLeft (pureDensity (w y))) = p y • T y := by
      have eq := weight_pure (w y)
      change p y • pureDensity (normalizeVector (w y)) = _ at eq
      change complementaryLinear V (leftTraceLinear (pureDensity (w y))) =
        p y • complementaryLinear V (leftTraceLinear (pureDensity (normalizeVector (w y))))
      rw [← eq, map_smul, map_smul]
    rw [show branchVector (M.row y) ψ = w y from rfl, hv]
    change (p y : ℂ) * (T y a.1 b.1 * M.prepare y a.2 b.2) =
      M.prepare y a.2 b.2 * ((p y : ℂ) * T y a.1 b.1)
    ring
  have hl (y) : traceLeft (Z y) = M.prepare y := by
    ext i j
    change (∑ f, T y f f * M.prepare y i j) = _
    rw [← Finset.sum_mul, show (∑ f, T y f f) = 1 from (hT y).2, one_mul]
  have hP : (∑ y, p y • M.prepare y) = complementaryChannel U (traceRight X) := by
    rw [← contract_complementary U V hV X]
    have hh : (∑ y, p y • M.prepare y) = ∑ y, p y • leftTraceLinear (Z y) := by
      simp only [show ∀ y, leftTraceLinear (Z y) = M.prepare y from hl]
    rw [hh]
    simp only [← map_smul, ← map_sum, hm]
    rfl
  have h := vn_cond_concave p hp ht Z hZ
  have hz (y) : vnEntropy (Z y) - vnEntropy (traceLeft (Z y)) = vnEntropy (T y) := by
    rw [entropy_tensor (hT y) (M.prepared_density y), hl, add_sub_cancel_right]
  have hd := complementary_density (product_isometry U V hU hV)
    (traceLeft_density (pureDensity_density _ hψ))
  simp only [hz] at h
  simp only [hl] at h
  rw [hm, entropy_reindex _ _ hd.1.isHermitian, hP] at h
  exact add_le_of_le_sub_left h

end EnvironmentBranches

section TwoChannel

variable {I B E J D F : Type} [Fintype I] [Fintype B] [Fintype E]
variable [Fintype J] [Fintype D] [Fintype F]
variable [DecidableEq I] [DecidableEq B] [DecidableEq E]
variable [DecidableEq J] [DecidableEq D] [DecidableEq F]
variable [Nonempty I] [Nonempty B] [Nonempty E] [Nonempty J] [Nonempty D] [Nonempty F]

private theorem tensor_density {X : Matrix I I ℂ} {Y : Matrix J J ℂ}
    (hX : IsDensityMatrix X) (hY : IsDensityMatrix Y) : IsDensityMatrix (X ⊗ₖ Y) :=
  ⟨hX.1.kronecker hY.1, by rw [Matrix.trace_kronecker, hX.2, hY.2, one_mul]⟩

private def MixedEnsemble.tensor (e : MixedEnsemble I) (f : MixedEnsemble J) : MixedEnsemble (I × J) :=
  mkMixed (fun xy : Fin e.labels × Fin f.labels => e.prob xy.1 * f.prob xy.2)
    (fun xy => e.state xy.1 ⊗ₖ f.state xy.2)
    (fun xy => mul_nonneg (e.prob_nonneg xy.1) (f.prob_nonneg xy.2))
    (by simp [Fintype.sum_prod_type, ← Finset.mul_sum, e.prob_sum, f.prob_sum])
    (fun xy => tensor_density (e.density xy.1) (f.density xy.2))

private theorem tensor_avg (e : MixedEnsemble I) (f : MixedEnsemble J) :
    (e.tensor f).avg = e.avg ⊗ₖ f.avg := by
  rw [MixedEnsemble.tensor, mkMixed_avg]
  ext a b
  change (∑ xy : Fin e.labels × Fin f.labels,
      (e.prob xy.1 * f.prob xy.2) • (e.state xy.1 ⊗ₖ f.state xy.2)) a b =
    e.avg a.1 b.1 * f.avg a.2 b.2
  simp only [MixedEnsemble.avg, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
    Matrix.kronecker_apply, Fintype.sum_prod_type, Fintype.sum_mul_sum, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
    change (e.prob x : ℂ) * (f.prob y : ℂ) * (e.state x a.1 b.1 * f.state y a.2 b.2) = _
    ring

private theorem tensor_expect (e : MixedEnsemble I) (f : MixedEnsemble J)
    (g : Matrix (I × J) (I × J) ℂ → ℝ) (g₁ : Matrix I I ℂ → ℝ) (g₂ : Matrix J J ℂ → ℝ)
    (hg : ∀ x y, g (e.state x ⊗ₖ f.state y) = g₁ (e.state x) + g₂ (f.state y)) :
    (e.tensor f).expect g = e.expect g₁ + f.expect g₂ := by
  rw [MixedEnsemble.tensor, mkMixed_expect]
  have h₁ (x : Fin e.labels) :
      (∑ y : Fin f.labels, e.prob x * f.prob y * g (e.state x ⊗ₖ f.state y)) =
        e.prob x * g₁ (e.state x) + e.prob x * f.expect g₂ := by
    simp only [hg, mul_add, Finset.sum_add_distrib, MixedEnsemble.expect]
    rw [show (∑ y : Fin f.labels, e.prob x * f.prob y * g₁ (e.state x)) =
        (e.prob x * g₁ (e.state x)) * ∑ y, f.prob y by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring]
    simp only [f.prob_sum, mul_one, mul_assoc, Finset.mul_sum]
  simp only [Fintype.sum_prod_type, h₁, Finset.sum_add_distrib, ← Finset.sum_mul, e.prob_sum, one_mul]
  rfl

private theorem tensor_cost (e : MixedEnsemble I) (f : MixedEnsemble J) :
    (e.tensor f).cost = e.cost + f.cost :=
  tensor_expect e f _ _ _ fun x y => entropy_tensor (e.density x) (f.density y)

private theorem tensor_base (U : Dilation I B E) (V : Dilation J D F)
    (hU : IsIsometry U) (hV : IsIsometry V) (e : MixedEnsemble I) (f : MixedEnsemble J) :
    (e.tensor f).base (product U V) = e.base U + f.base V := by
  unfold MixedEnsemble.base
  rw [tensor_avg, receiver_tensor, entropy_tensor (receiver_density hU e.avg_density)
      (receiver_density hV f.avg_density)]
  rw [tensor_expect e f (fun X => vnEntropy (complementaryChannel (product U V) X))
    (fun X => vnEntropy (complementaryChannel U X)) (fun X => vnEntropy (complementaryChannel V X))]
  · ring
  · intro x y
    rw [complementary_tensor, entropy_tensor (complementary_density hU (e.density x))
      (complementary_density hV (f.density y))]

/-- Split a two-channel ensemble into two local ensembles. The sum of their base coordinates
    increases, and the sum of their costs can be made exactly the original cost. -/
private theorem splitEnsemble (U : Dilation I B E) (V : Dilation J D F)
    (hU : IsIsometry U) (hV : IsIsometry V) (hH : Hadamard U) (e : MixedEnsemble (I × J)) :
    ∃ f : MixedEnsemble I, ∃ g : MixedEnsemble J,
      e.cost = f.cost + g.cost ∧ e.base (product U V) ≤ f.base U + g.base V := by
  classical
  obtain ⟨M⟩ := hadamard_measurement U hH
  choose ψ hψ hmat using fun x => purify (e.density x)
  let L := Fin M.labels × I
  let w (x : Fin e.labels) (y : L) := branchVector (M.row y) (ψ x)
  let p (x : Fin e.labels) (y : L) := ‖w x y‖ ^ 2
  let Y (x : Fin e.labels) (y : L) := traceLeft (pureDensity (normalizeVector (w x y)))
  have hdr (x y) : IsDensityMatrix (Y x y) :=
    traceLeft_density (pureDensity_density _ (normalizeVector_norm (w x y)))
  have hcond (x : Fin e.labels) := cond_pure_lower U hU M (ψ x) (hψ x)
  have hcost (x : Fin e.labels) :
      vnEntropy (e.state x) ≤ vnEntropy (traceRight (e.state x)) + ∑ y, p x y * vnEntropy (Y x y) := by
    have h := (hcond x).2.2
    dsimp only at h
    simpa only [hmat x] using h
  have henv (x : Fin e.labels) :
      vnEntropy (complementaryChannel U (traceRight (e.state x))) +
          ∑ y, p x y * vnEntropy (complementaryChannel V (Y x y)) ≤
        vnEntropy (complementaryChannel (product U V) (e.state x)) := by
    have h := cond_environment_upper U V hU hV M (ψ x) (hψ x)
    dsimp only at h
    simpa only [hmat x] using h
  have ht (x : Fin e.labels) : ∑ y, p x y = 1 := (hcond x).1
  have hY (x : Fin e.labels) : ∑ y, p x y • Y x y = traceLeft (e.state x) := by
    have h := (hcond x).2.1
    dsimp only at h
    simpa only [hmat x] using h
  let f : MixedEnsemble I := ⟨e.labels, e.prob, fun x => traceRight (e.state x),
    e.prob_nonneg, e.prob_sum, fun x => traceRight_density (e.density x)⟩
  let q (xy : Fin e.labels × L) := e.prob xy.1 * p xy.1 xy.2
  have hq (xy) : 0 ≤ q xy := mul_nonneg (e.prob_nonneg xy.1) (sq_nonneg _)
  have htotal : ∑ xy, q xy = 1 := by
    simp only [q, Fintype.sum_prod_type, ← Finset.mul_sum, ht, mul_one, e.prob_sum]
  let g := mkMixed q (fun xy => Y xy.1 xy.2) hq htotal (fun xy => hdr xy.1 xy.2)
  have hfavg : f.avg = traceRight e.avg := by
    change (∑ x, e.prob x • rightTraceLinear (e.state x)) = rightTraceLinear (∑ x, e.prob x • e.state x)
    simp only [map_sum, map_smul]
  have hgavg : g.avg = traceLeft e.avg := by
    dsimp [g]
    rw [mkMixed_avg, Fintype.sum_prod_type]
    simp only [q, mul_smul, ← Finset.smul_sum, hY]
    change (∑ x, e.prob x • leftTraceLinear (e.state x)) = leftTraceLinear (∑ x, e.prob x • e.state x)
    simp only [map_sum, map_smul]
  have hsum (k : Matrix (I × J) (I × J) ℂ → ℝ) (k₁ : Matrix I I ℂ → ℝ)
      (k₂ : Matrix J J ℂ → ℝ) (h : ∀ x, k (e.state x) ≤
        k₁ (traceRight (e.state x)) + ∑ y, p x y * k₂ (Y x y)) :
      e.expect k ≤ f.expect k₁ + g.expect k₂ := by
    have hg : g.expect k₂ = ∑ x, e.prob x * ∑ y, p x y * k₂ (Y x y) := by
      dsimp [g]
      rw [mkMixed_expect, Fintype.sum_prod_type]
      simp only [q, mul_assoc, ← Finset.mul_sum]
    rw [hg]
    change (∑ x, e.prob x * k (e.state x)) ≤
      (∑ x, e.prob x * k₁ (traceRight (e.state x))) + ∑ x, e.prob x * ∑ y, p x y * k₂ (Y x y)
    rw [← Finset.sum_add_distrib]
    simp only [← mul_add]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (e.prob_nonneg x)
  have hsc : e.cost ≤ f.cost + g.cost := hsum _ _ _ hcost
  have hse : f.expect (fun X => vnEntropy (complementaryChannel U X)) +
      g.expect (fun X => vnEntropy (complementaryChannel V X)) ≤
        e.expect (fun X => vnEntropy (complementaryChannel (product U V) X)) := by
    have hi := hsum (fun X => -vnEntropy (complementaryChannel (product U V) X))
      (fun X => -vnEntropy (complementaryChannel U X))
      (fun X => -vnEntropy (complementaryChannel V X)) (fun x => by
        simp only [mul_neg, Finset.sum_neg_distrib]
        linarith only [henv x])
    simp only [MixedEnsemble.expect, mul_neg, Finset.sum_neg_distrib] at hi ⊢
    linarith only [hi]
  have hb : e.base (product U V) ≤ f.base U + g.base V := by
    have hr := QAlgorithms.Arunachalam.vnEntropy_subadditive _
      (receiver_density (product_isometry U V hU hV) e.avg_density)
    rw [contract_receiver U V hV, contract_receiver_left U V hU] at hr
    simp only [MixedEnsemble.base, hfavg, hgavg]
    linarith only [hr, hse]
  by_cases h : e.cost ≤ f.cost
  · obtain ⟨f', hf', hfb⟩ := reduceCost U hU f e.cost e.cost_nonneg h
    obtain ⟨g', _, hg', hgb⟩ := refineToPure V hV g
    exact ⟨f', g', by rw [hf', hg', add_zero], by linarith only [hb, hfb, hgb]⟩
  · obtain ⟨g', hg', hgb⟩ := reduceCost V hV g (e.cost - f.cost) (by linarith only [h]) (by linarith only [hsc])
    exact ⟨f, g', by rw [hg']; ring, by linarith only [hb, hgb]⟩

end TwoChannel

section Transport

variable {I B E I' B' E' : Type}
variable [Fintype I] [Fintype B] [Fintype E] [Fintype I'] [Fintype B'] [Fintype E']
variable [DecidableEq I] [DecidableEq B] [DecidableEq E]
variable [DecidableEq I'] [DecidableEq B'] [DecidableEq E']

private def relabelDilation (i : I' ≃ I) (b : B' ≃ B) (e : E' ≃ E) (U : Dilation I B E) : Dilation I' B' E' :=
  U.submatrix (b.prodCongr e) i

private theorem relabel_iso (i : I' ≃ I) (b : B' ≃ B) (e : E' ≃ E)
    (U : Dilation I B E) (hU : IsIsometry U) : IsIsometry (relabelDilation i b e U) := by
  unfold IsIsometry relabelDilation at *
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hU]
  ext p q
  simp [Matrix.one_apply, Matrix.submatrix_apply]

private theorem receiver_relabel (i : I' ≃ I) (b : B' ≃ B) (e : E' ≃ E)
    (U : Dilation I B E) (X : Matrix I I ℂ) :
    receiverChannel (relabelDilation i b e U) (X.submatrix i i) = (receiverChannel U X).submatrix b b := by
  ext x y
  have hk (a c : I') : kernel (relabelDilation i b e U) a c x y = kernel U (i a) (i c) (b x) (b y) := by
    unfold kernel relabelDilation
    exact e.sum_comp (fun z => U (b x, z) (i a) * conj (U (b y, z) (i c)))
  rw [Matrix.submatrix_apply, receiver_apply, receiver_apply]
  simp only [Matrix.submatrix_apply, hk]
  conv_lhs => enter [2, a]; rw [i.sum_comp (fun c => X (i a) c * kernel U (i a) c (b x) (b y))]
  exact i.sum_comp (fun a => ∑ c, X a c * kernel U a c (b x) (b y))

private theorem complementary_relabel (i : I' ≃ I) (b : B' ≃ B) (e : E' ≃ E)
    (U : Dilation I B E) (X : Matrix I I ℂ) :
    complementaryChannel (relabelDilation i b e U) (X.submatrix i i) =
      (complementaryChannel U X).submatrix e e :=
  receiver_relabel i e b (swapDilation U) X

private def relabelEnsemble (i : I' ≃ I) (f : MixedEnsemble I) : MixedEnsemble I' :=
  ⟨f.labels, f.prob, fun x => (f.state x).submatrix i i, f.prob_nonneg, f.prob_sum,
    fun x => ⟨(f.density x).1.submatrix _, (trace_reindex i _).trans (f.density x).2⟩⟩

private theorem relabelEnsemble_avg (i : I' ≃ I) (f : MixedEnsemble I) :
    (relabelEnsemble i f).avg = f.avg.submatrix i i := by
  ext a b
  simp [relabelEnsemble, MixedEnsemble.avg, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
  rfl

private theorem relabelEnsemble_cost (i : I' ≃ I) (f : MixedEnsemble I) :
    (relabelEnsemble i f).cost = f.cost := by
  unfold MixedEnsemble.cost MixedEnsemble.expect
  exact Finset.sum_congr rfl fun x _ => congrArg (f.prob x * ·)
    (entropy_reindex i _ (f.density x).1.isHermitian)

private theorem relabelEnsemble_base (i : I' ≃ I) (b : B' ≃ B) (e : E' ≃ E)
    (U : Dilation I B E) (hU : IsIsometry U) (f : MixedEnsemble I) :
    (relabelEnsemble i f).base (relabelDilation i b e U) = f.base U := by
  unfold MixedEnsemble.base
  rw [relabelEnsemble_avg, receiver_relabel, entropy_reindex b _ (receiver_density hU f.avg_density).1.isHermitian]
  congr 1
  unfold MixedEnsemble.expect relabelEnsemble
  refine Finset.sum_congr rfl fun x _ => ?_
  change f.prob x * vnEntropy (complementaryChannel (relabelDilation i b e U) ((f.state x).submatrix i i)) = _
  rw [complementary_relabel, entropy_reindex e _ (complementary_density hU (f.density x)).1.isHermitian]

private theorem relabelEnsemble_inv (i : I' ≃ I) (f : MixedEnsemble I') :
    relabelEnsemble i (relabelEnsemble i.symm f) = f := by
  cases f
  simp [relabelEnsemble, Matrix.submatrix_submatrix]

end Transport

section BlockLength

variable {I B E : Type} [Fintype I] [Fintype B] [Fintype E]
variable [DecidableEq I] [DecidableEq B] [DecidableEq E]
variable [Nonempty I] [Nonempty B] [Nonempty E]

private def oneIndex (A : Type) : (Fin 1 → A) ≃ A where
  toFun f := f 0
  invFun a := fun _ => a
  left_inv f := by ext j; fin_cases j; rfl
  right_inv _ := rfl

private def succIndex (A : Type) (n : ℕ) : (Fin (n + 1) → A) ≃ (A × (Fin n → A)) :=
  (Fin.consEquiv (fun _ => A)).symm

private theorem power_one (U : Dilation I B E) :
    dilationPower U 1 = relabelDilation (oneIndex I) (oneIndex B) (oneIndex E) U := by
  ext a b
  simp [dilationPower, relabelDilation, oneIndex, Matrix.submatrix_apply, Fin.prod_univ_one]
  rfl

private theorem power_succ (U : Dilation I B E) (n : ℕ) :
    dilationPower U (n + 1) = relabelDilation (succIndex I n) (succIndex B n) (succIndex E n)
      (product U (dilationPower U n)) := by
  ext a b
  rw [dilationPower, Fin.prod_univ_succ]
  rfl

private theorem power_iso_pos (U : Dilation I B E) (hU : IsIsometry U) (n : ℕ) (hn : 0 < n) :
    IsIsometry (dilationPower U n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rw [power_one]; exact relabel_iso _ _ _ U hU
    | succ n =>
      rw [power_succ]
      exact relabel_iso _ _ _ _ (product_isometry U _ hU (ih (Nat.zero_lt_succ n)))

/-- A block ensemble has a one-use ensemble with the same cost per use and at least the
    same base coordinate per use. -/
private theorem block_upper (U : Dilation I B E) (hU : IsIsometry U) (hH : Hadamard U)
    (n : ℕ) (hn : 0 < n) (f : MixedEnsemble (Fin n → I)) :
    ∃ e : MixedEnsemble I,
      f.cost = (n : ℝ) * e.cost ∧ f.base (dilationPower U n) ≤ (n : ℝ) * e.base U := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      let e := relabelEnsemble (oneIndex I).symm f
      have hf : relabelEnsemble (oneIndex I) e = f := relabelEnsemble_inv _ _
      refine ⟨e, ?_, ?_⟩
      · simpa only [Nat.zero_add, Nat.cast_one, one_mul, hf] using relabelEnsemble_cost (oneIndex I) e
      · rw [power_one, ← hf, relabelEnsemble_base _ _ _ U hU]
        simp
    | succ k =>
      let n := k + 1
      let V := dilationPower U n
      let f' := relabelEnsemble (succIndex I n).symm f
      have hV : IsIsometry V := power_iso_pos U hU n (by dsimp [n]; omega)
      have hf : relabelEnsemble (succIndex I n) f' = f := relabelEnsemble_inv _ _
      have hc : f'.cost = f.cost := (relabelEnsemble_cost (succIndex I n) f').symm.trans
        (congrArg MixedEnsemble.cost hf)
      have hb : f'.base (product U V) = f.base (dilationPower U (n + 1)) := by
        rw [power_succ, ← hf, relabelEnsemble_base _ _ _ _ (product_isometry U V hU hV)]
      obtain ⟨a, b, hcost, hbase⟩ := splitEnsemble U V hU hV hH f'
      obtain ⟨c, hcc, hcb⟩ := ih (Nat.zero_lt_succ _) b
      change b.cost = (n : ℝ) * c.cost at hcc
      change b.base V ≤ (n : ℝ) * c.base U at hcb
      have hncast : (↑(n + 1) : ℝ) = (n : ℝ) + 1 := Nat.cast_add_one n
      have hnp : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_succ k)
      let t : ℝ := 1 / ((n : ℝ) + 1)
      have ht : t ∈ Set.Icc 0 1 := ⟨by positivity,
        (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith only [hnp])⟩
      have ht₁ : ((n : ℝ) + 1) * t = 1 := by dsimp [t]; field_simp
      have ht₂ : ((n : ℝ) + 1) * (1 - t) = n := by linarith only [ht₁]
      refine ⟨a.mix c t ht, ?_, ?_⟩
      · change f.cost = ((↑(n + 1) : ℝ)) * (a.mix c t ht).cost
        rw [← hc, hcost, hcc, mix_cost, hncast, mul_add, ← mul_assoc, ← mul_assoc, ht₁, ht₂, one_mul]
      · change f.base (dilationPower U (n + 1)) ≤ ((↑(n + 1) : ℝ)) * (a.mix c t ht).base U
        rw [← hb, hncast]
        have hmix := mul_le_mul_of_nonneg_left (mix_base U hU a c t ht) (by positivity : 0 ≤ (n : ℝ) + 1)
        rw [mul_add, ← mul_assoc, ← mul_assoc, ht₁, ht₂, one_mul] at hmix
        exact hbase.trans ((add_le_add_right hcb _).trans hmix)

/-- The independent product of a fixed ensemble obtains its coordinates times the block length. -/
private theorem block_lower (U : Dilation I B E) (hU : IsIsometry U) (e : MixedEnsemble I)
    (n : ℕ) (hn : 0 < n) : ∃ f : MixedEnsemble (Fin n → I),
      f.cost = (n : ℝ) * e.cost ∧ f.base (dilationPower U n) = (n : ℝ) * e.base U := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨relabelEnsemble (oneIndex I) e, ?_, ?_⟩
      · simpa only [Nat.zero_add, Nat.cast_one, one_mul] using relabelEnsemble_cost (oneIndex I) e
      · rw [power_one, relabelEnsemble_base _ _ _ U hU]; simp
    | succ k =>
      let n := k + 1
      let V := dilationPower U n
      obtain ⟨f, hc, hb⟩ := ih (Nat.zero_lt_succ k)
      have hV := power_iso_pos U hU n (Nat.zero_lt_succ k)
      have hncast : (↑(n + 1) : ℝ) = (n : ℝ) + 1 := Nat.cast_add_one n
      change f.cost = (n : ℝ) * e.cost at hc
      change f.base V = (n : ℝ) * e.base U at hb
      refine ⟨relabelEnsemble (succIndex I n) (e.tensor f), ?_, ?_⟩
      · change _ = (↑(n + 1) : ℝ) * e.cost
        rw [relabelEnsemble_cost, tensor_cost, hc, hncast]
        ring
      · change (relabelEnsemble (succIndex I n) (e.tensor f)).base (dilationPower U (n + 1)) =
          (↑(n + 1) : ℝ) * e.base U
        rw [power_succ, relabelEnsemble_base _ _ _ _ (product_isometry U V hU hV),
          tensor_base U V hU hV, hb, hncast]
        ring

end BlockLength

end HadamardCEProof

open HadamardCEProof

/-- The block maximum is attained and scales linearly. The regularized region is the
    one-use region, including all boundary points. -/
theorem solution {I B E : Type} [Fintype I] [Fintype B] [Fintype E]
    [DecidableEq I] [DecidableEq B] [DecidableEq E] [Nonempty I] [Nonempty B] [Nonempty E]
    (U : Dilation I B E) (hU : PhysicalDilation U) (hH : Hadamard U)
    (lam : ℝ) (_h0 : 0 ≤ lam) (_h1 : lam ≤ 1) (n : ℕ) (hn : 0 < n) :
    RepeatedMax n (purifiedValues (ceScore U lam)) (purifiedValues (ceScore (dilationPower U n) lam)) ∧
      capacityCE U = oneCE U := by
  have hIso : IsIsometry U := hU.2.2.2
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · obtain ⟨v, hv⟩ := ce_attained U hIso lam
    obtain ⟨e, he⟩ := (mem_mixed_values U lam v).mp hv.1
    obtain ⟨f, hf₁, hf₂⟩ := block_lower U hIso e n hn
    refine ⟨v, hv, ?_, ?_⟩
    · refine (mem_mixed_values _ _ _).mpr ⟨f, ?_⟩
      rw [he, hf₁, hf₂]
      ring
    · intro x hx
      obtain ⟨g, rfl⟩ := (mem_mixed_values _ _ _).mp hx
      obtain ⟨a, ha₁, ha₂⟩ := block_upper U hIso hH n hn g
      have haw := hv.2 ((mem_mixed_values U lam _).mpr ⟨a, rfl⟩)
      rw [ha₁]
      have haw' := mul_le_mul_of_nonneg_left haw hp.le
      linarith only [ha₂, haw']
  · have hblock : {r : ℝ × ℝ | ∃ m : ℕ, 0 < m ∧ (m : ℝ) • r ∈ oneCE (dilationPower U m)} =
        oneCE U := by
      ext r
      constructor
      · rintro ⟨m, hm, hmem⟩
        have hpm : (0 : ℝ) < m := by exact_mod_cast hm
        obtain ⟨hC, hE, g, hg₁, hg₂⟩ := (mem_mixed_region _ _).mp hmem
        obtain ⟨a, ha₁, ha₂⟩ := block_upper U hIso hH m hm g
        change 0 ≤ (m : ℝ) * r.1 at hC
        change 0 ≤ (m : ℝ) * r.2 at hE
        change (m : ℝ) * r.1 ≤ g.cost + g.base (dilationPower U m) at hg₁
        change g.cost ≤ (m : ℝ) * r.2 at hg₂
        refine (mem_mixed_region U r).mpr ⟨nonneg_of_mul_nonneg_right hC hpm,
          nonneg_of_mul_nonneg_right hE hpm, a, ?_, ?_⟩
        · apply (mul_le_mul_iff_right₀ hpm).mp
          linarith only [ha₁, ha₂, hg₁]
        · apply (mul_le_mul_iff_right₀ hpm).mp
          rw [← ha₁]
          exact hg₂
      · intro hr
        obtain ⟨hC, hE, e, he₁, he₂⟩ := (mem_mixed_region U r).mp hr
        obtain ⟨f, hf₁, hf₂⟩ := block_lower U hIso e 1 Nat.one_pos
        refine ⟨1, Nat.one_pos, (mem_mixed_region _ _).mpr ⟨?_, ?_, f, ?_, ?_⟩⟩
        · simpa only [Nat.cast_one, one_smul] using hC
        · simpa only [Nat.cast_one, one_smul] using hE
        · simpa only [Nat.cast_one, one_smul, one_mul, hf₁, hf₂] using he₁
        · simpa only [Nat.cast_one, one_smul, one_mul, hf₁] using he₂
    rw [capacityCE, hblock, (oneCE_closed U hIso).closure_eq]
