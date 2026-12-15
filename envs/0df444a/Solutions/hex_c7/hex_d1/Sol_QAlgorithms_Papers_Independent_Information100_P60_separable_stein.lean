-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P60.separable_stein
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:06:23.224715+00:00
-- url     : https://prove2.me/submissions/6cec8d2d-ad29-408a-b3b7-346211602970

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Definitions.hex_41.hex_28.Def_QAlgorithms_Papers_Independent_Information100_P60
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Kronecker Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChannelOutputs
variable {I O K R : Type*} [Fintype I] [Fintype O] [Fintype K] [Fintype R]
  [DecidableEq I] [DecidableEq O] [DecidableEq R]
private theorem kraus_density (A : K → Matrix O I ℂ) (ha : IsKrausFamily A) (X : Mat I)
    (hx : IsDensityMatrix X) : IsDensityMatrix (krausApply A X) := by
  refine ⟨posSemidef_sum _ (fun j _ => hx.1.mul_mul_conjTranspose_same (A j)),?_⟩
  simp only [krausApply,trace_sum]
  simp only [fun j => trace_mul_cycle (A j) X (A j)ᴴ]
  rw [← trace_sum,← Matrix.sum_mul]
  rw [show ∑ j,(A j)ᴴ*A j=1 from ha, one_mul,hx.2]

private def lift (A : Matrix O I ℂ) : Matrix (R × O) (R × I) ℂ := (1 : Mat R) ⊗ₖ A
private theorem lift_normalized (A : K → Matrix O I ℂ) (ha : IsKrausFamily A) :
    IsKrausFamily (fun j => lift (R:=R) (A j)) := by
  unfold IsKrausFamily lift
  simp only [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,one_mul]
  let L := kroneckerBilinear (R:=ℂ) (α:=ℂ) (l:=R) (m:=R) (n:=I) (p:=I)
  change (∑ j, L (1:Mat R) ((A j)ᴴ*A j))=1
  rw [← map_sum,show ∑ j,(A j)ᴴ*A j=1 from ha]
  exact one_kronecker_one

private theorem lift_apply (A : K → Matrix O I ℂ) (X : Mat (R × I)) :
    idTensorSuperop (krausApply A) X=krausApply (fun j => lift (R:=R) (A j)) X := by
  ext ⟨r,i⟩ ⟨s,j⟩
  simp only [idTensorSuperop,krausApply,Matrix.of_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl; intro k _
  simp [lift,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,kronecker_apply,
    conjTranspose_apply,Matrix.of_apply,ite_mul,mul_ite,apply_ite,Finset.mul_sum,
    Finset.sum_ite_irrel]

private def prodK {k} (A : K → Matrix O I ℂ) (v : Fin k → K) :
    Matrix (Fin k → O) (Fin k → I) ℂ := fun x y => ∏ i,A (v i) (x i) (y i)

private theorem prod_normalized {k : ℕ} (A : K → Matrix O I ℂ) (ha : IsKrausFamily A) :
    IsKrausFamily (prodK (k:=k) A) := by
  classical
  ext x y
  let f i u z := star (A u z (x i)) * A u z (y i)
  have eq i : (∑ u,∑ z,f i u z) = (1:Mat I) (x i) (y i) := by
    exact (congrArg (fun M : Mat I => M (x i) (y i)) ha) |> fun h => by
      simpa [f,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply] using h
  simp only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,prodK,star_prod,← Finset.prod_mul_distrib]
  have inner (v : Fin k → K) := Fintype.prod_sum (fun i z => f i (v i) z)
  calc
    _ = ∑ v : Fin k → K, ∏ i, ∑ z,f i (v i) z := Finset.sum_congr rfl (fun v _ => (inner v).symm)
    _ = ∏ i,∑ u,∑ z,f i u z := (Fintype.prod_sum (fun i u => ∑ z,f i u z)).symm
    _ = _ := by simp only [eq,Matrix.one_apply,Fintype.prod_boole,funext_iff]; split_ifs <;> simp_all

private theorem prod_apply {k : ℕ} (A : K → Matrix O I ℂ) (X : Mat (Fin k → I)) :
    piSuperop (fun _ : Fin k => krausApply A) X = krausApply (prodK A) X := by
  classical
  have coeff (a b : I) (p q : O) :
      krausApply A (Matrix.single a b 1) p q=∑ j,A j p a * star (A j q b) := by
    simp only [krausApply,Matrix.sum_apply]
    apply Finset.sum_congr rfl; intro j _
    rw [Matrix.mul_apply,Finset.sum_eq_single b]
    · simp [conjTranspose_apply]
    · intro t _ ht; rw [mul_single_apply_of_ne (1:ℂ) a b p t ht (A j)]; simp
    · simp
  ext y z
  change (∑ x : Fin k → I,∑ w : Fin k → I,X x w * ∏ i,krausApply A (Matrix.single (x i) (w i) 1) (y i) (z i))=_
  simp only [coeff]
  simp only [krausApply,Matrix.sum_apply,Matrix.mul_apply,prodK,conjTranspose_apply,star_prod,Finset.sum_mul]
  let f (x w : Fin k → I) (v : Fin k → K) := X x w * ((∏ i,A (v i) (y i) (x i)) * ∏ i,star (A (v i) (z i) (w i)))
  have expand (x w : Fin k → I) :
      X x w * (∏ i,∑ j,A j (y i) (x i) * star (A j (z i) (w i)))=∑ v,f x w v := by
    rw [Fintype.prod_sum,Finset.mul_sum]; simp only [f,Finset.prod_mul_distrib]
  simp_rw [expand]
  calc
    _ = ∑ x : Fin k → I, ∑ v : Fin k → K, ∑ w : Fin k → I,f x w v :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro w _
  apply Finset.sum_congr rfl; intro x _
  unfold f; ring

theorem output_density {a b : ℕ} (r k : ℕ) (F : Maps a b) (hF : IsChannel F)
    (X : Mat (Reg r a k)) (hX : IsDensityMatrix X) : IsDensityMatrix (output r k F X) := by
  obtain ⟨m,A,hA,h⟩ := hF
  unfold output
  have eq : (F : Superop (Fin a) (Fin b))=krausApply A := funext h
  rw [eq]
  have eq' : piSuperop (fun _ : Fin k => krausApply A)=krausApply (prodK A) := funext (prod_apply A)
  rw [eq',lift_apply]
  exact kraus_density _ (lift_normalized _ (prod_normalized A hA)) _ hX
end ChannelOutputs
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
namespace SteinGeometry
variable {O : Type*} [Fintype O] [DecidableEq O]
theorem density_le_one {O : Type*} [Fintype O] [DecidableEq O] {A : Matrix O O ℂ}
    (hp : A.PosSemidef) (ht : A.trace = 1) : A ≤ 1 := by
  let H := hp.1
  let V := H.eigenvectorUnitary.val
  let e := H.eigenvalues
  have spec : A = V * diagonal (fun i => (e i : ℂ)) * Vᴴ := H.spectral_theorem
  have un : V * Vᴴ = 1 := Unitary.coe_mul_star_self H.eigenvectorUnitary
  have he : ∑ i, e i = 1 := by
    simpa [e,H,Complex.re_sum] using congrArg Complex.re (hp.1.trace_eq_sum_eigenvalues.symm.trans ht)
  have cap i : e i ≤ 1 := (Finset.single_le_sum (fun j _ => hp.eigenvalues_nonneg j) (Finset.mem_univ i)).trans_eq he
  have pd : (diagonal (fun i => ((1-e i : ℝ):ℂ))).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr; intro i; exact_mod_cast sub_nonneg.mpr (cap i)
  have eq : diagonal (fun i => ((1-e i : ℝ):ℂ)) = 1 - diagonal (fun i => (e i:ℂ)) := by
    ext i j; by_cases hij : i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hij]
  have hc := pd.mul_mul_conjTranspose_same V
  rwa [eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,un,← spec] at hc

theorem compact_states : IsCompact {A : Matrix O O ℂ | IsDensityMatrix A} := by
  have closed : IsClosed {A : Matrix O O ℂ | IsDensityMatrix A} := by
    change IsClosed ({A : Matrix O O ℂ | A.PosSemidef} ∩ {A | A.trace=1})
    have pos : {A : Matrix O O ℂ | A.PosSemidef} = Set.Ici 0 := by
      ext; exact Matrix.nonneg_iff_posSemidef.symm
    rw [pos]
    exact isClosed_Ici.inter (isClosed_eq continuous_id.matrix_trace continuous_const)
  apply (isCompact_closedBall (0 : Matrix O O ℂ) 1).of_isClosed_subset closed
  intro A hA
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg A hA.1.nonneg).mpr (density_le_one hA.1 hA.2)

private def decode {a b : ℕ} (C : Mat (Fin a × Fin b)) : Maps a b :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => Matrix.of fun u v => ∑ i,∑ j,X i j*C (i,u) (j,v)
    map_add' := by intros; ext; simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp [mul_assoc,Finset.mul_sum] }

private theorem compact_family {a b : ℕ} (ha : 0<a) {R : Set (Maps a b)}
    (cl : IsClosed R) (channels : ∀ F ∈ R, IsChannel F) : IsCompact R := by
  let D := fun C : Mat (Fin a × Fin b) => decode ((a:ℂ) • C)
  have cont : Continuous D := by
    apply continuous_clm_apply.mpr; intro X
    apply continuous_matrix; intro i j
    change Continuous (fun C : Mat (Fin a × Fin b) => ∑ p,∑ q,X p q*((a:ℂ)*C (p,i) (q,j)))
    fun_prop
  apply (compact_states.image (f:=D) cont).of_isClosed_subset cl
  intro F hF
  obtain ⟨k,A,hA,h⟩ := channels F hF
  let V : Matrix (Fin a × Fin b) (Fin k) ℂ := fun x j => A j x.2 x.1
  let C := V*Vᴴ
  have ce (i j : Fin a) (u v : Fin b) : C (i,u) (j,v) = F (Matrix.single i j 1) u v := by
    rw [h]; simp only [krausApply,Matrix.sum_apply]; unfold C; rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro t _
    change A t u i * star (A t v j)=(A t*Matrix.single i j (1:ℂ)*(A t)ᴴ) u v
    rw [Matrix.mul_apply,Finset.sum_eq_single j]
    · simp [conjTranspose_apply]
    · intro q _ hq; rw [mul_single_apply_of_ne (1:ℂ) i j u q hq (A t)]; simp
    · simp
  have tr : C.trace = a := by
    have each (i : Fin a) : (∑ u,∑ t,A t u i * star (A t u i))=1 := by
      have eq := congrArg (fun M : Mat (Fin a) => M i i) hA
      rw [Finset.sum_comm]
      simpa only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq,mul_comm] using eq
    change (∑ x : Fin a × Fin b,∑ t,A t x.2 x.1 * star (A t x.2 x.1))=_
    rw [Fintype.sum_prod_type]; simp only [each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  let s := (a:ℝ)⁻¹
  have hs : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  refine ⟨s • C,⟨Matrix.nonneg_iff_posSemidef.mp (smul_nonneg (by positivity : 0 ≤ s) (posSemidef_self_mul_conjTranspose V).nonneg),?_⟩,?_⟩
  · simp [trace_smul,Complex.real_smul,tr,s,hs]
  · have canc : (a:ℂ) • (s • C)=C := by ext; simp [Matrix.smul_apply,Complex.real_smul,s,← mul_assoc,hs]
    change decode ((a:ℂ) • (s • C))=F
    rw [canc]; ext X u v
    change (∑ i,∑ j,X i j*C (i,u) (j,v))=F X u v
    have ex : X=∑ i,∑ j,X i j • Matrix.single i j (1:ℂ) := by
      simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using matrix_eq_sum_single X
    conv_rhs => rw [ex]
    simp only [ce,map_sum,Matrix.sum_apply,map_smul,Matrix.smul_apply,smul_eq_mul]

theorem compact_null {a b} {R : Set (Maps a b)} {N : Maps a b} (h : Setting R N) : IsCompact R :=
  compact_family h.1 h.2.2.2.1 h.2.2.2.2.2.1
end SteinGeometry
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60 Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
namespace SteinGeometry
variable {I : Type*} [Fintype I] [DecidableEq I]
private def kernelOK (σ : Mat I) := {ρ : Mat I | LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin}

theorem closed_support (σ : Mat I) : IsClosed (kernelOK σ) := by
  have eq : kernelOK σ = ⋂ v : LinearMap.ker σ.mulVecLin, {ρ : Mat I | ρ.mulVec v.val = 0} := by
    ext ρ; simp only [kernelOK,Set.mem_setOf_eq,Set.mem_iInter]; constructor
    · intro h v; exact h v.property
    · intro h v hv; exact h ⟨v,hv⟩
  rw [eq]; apply isClosed_iInter; intro v
  apply isClosed_eq _ continuous_const
  apply continuous_pi; intro i
  change Continuous (fun ρ : Mat I => ∑ j,ρ i j * v.val j); fun_prop

private def raw (σ ρ : Mat I) : ℝ :=
  (cfc (fun x : ℝ => x*Real.log x) ρ-ρ*cfc Real.log σ).trace.re

private theorem continuous_raw (σ : Mat I) : ContinuousOn (raw σ) {ρ : Mat I | IsDensityMatrix ρ} := by
  have cont := continuousOn_cfc (Mat I) (p:=IsSelfAdjoint) (isCompact_Icc (a:=0) (b:=1))
    (fun x : ℝ => x*Real.log x) Real.continuous_mul_log.continuousOn
  have c : ContinuousOn (cfc (fun x : ℝ => x*Real.log x)) {ρ : Mat I | IsDensityMatrix ρ} := by
    apply cont.mono
    intro ρ hρ; refine ⟨hρ.1.1,?_⟩
    rw [hρ.1.1.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i,rfl⟩
    refine ⟨hρ.1.eigenvalues_nonneg _,?_⟩
    have tr : ∑ j,hρ.1.1.eigenvalues j=1 := by
      simpa [Complex.re_sum] using congrArg Complex.re (hρ.1.1.trace_eq_sum_eigenvalues.symm.trans hρ.2)
    exact (Finset.single_le_sum (fun j _ => hρ.1.eigenvalues_nonneg j) (Finset.mem_univ i)).trans_eq tr
  have m := c.sub (continuous_id.mul (continuous_const (y := cfc Real.log σ))).continuousOn
  exact Complex.continuous_re.comp_continuousOn (continuous_id.matrix_trace.comp_continuousOn m)

private theorem cont_finite (σ : Mat I) : ContinuousOn (fun ρ => ENNReal.ofReal (raw σ ρ)/ENNReal.ofReal (Real.log 2))
    {ρ | IsDensityMatrix ρ} :=
  (ENNReal.continuous_div_const _ (ENNReal.ofReal_ne_zero_iff.mpr (Real.log_pos (by norm_num)))).comp_continuousOn
    (ENNReal.continuous_ofReal.comp_continuousOn (continuous_raw σ))

theorem lsc_relative {σ : Mat I} (hσ : IsDensityMatrix σ) :
    LowerSemicontinuousOn (fun ρ => relativeBits ρ σ) {ρ | IsDensityMatrix ρ} := by
  rw [lowerSemicontinuousOn_iff_preimage_Iic]; intro b
  by_cases hb : b=⊤
  · subst b; exact ⟨Set.univ,isClosed_univ,by simp⟩
  let f := fun ρ => ENNReal.ofReal (raw σ ρ)/ENNReal.ofReal (Real.log 2)
  obtain ⟨v,hv,eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp (cont_finite σ).lowerSemicontinuousOn b
  refine ⟨kernelOK σ ∩ v,(closed_support σ).inter hv,?_⟩
  ext ρ
  by_cases hρ : IsDensityMatrix ρ
  · have ev : f ρ ≤ b ↔ ρ ∈ v := by
      have h := Set.ext_iff.mp eq ρ
      simpa [f,hρ] using h
    by_cases hk : ρ ∈ kernelOK σ
    · simpa [relativeBits,hρ,hσ,QuantumLoss.umegakiEntropy,kernelOK,show LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin from hk,f,raw] using ev
    · have kn : ¬ LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := hk
      simp [relativeBits,hρ,hσ,QuantumLoss.umegakiEntropy,kn,kernelOK,hb,ENNReal.top_div_of_ne_top]
  · simp [hρ]

private theorem output_cont {a b : ℕ} (r k : ℕ) (X : Mat (Reg r a k)) :
    Continuous (fun F : Maps a b => output r k F X) := by
  apply continuous_matrix; intro i j
  unfold output idTensorSuperop piSuperop; simp only [Matrix.of_apply]
  apply continuous_finsetSum; intro u _
  apply continuous_finsetSum; intro v _
  apply continuous_const.mul; apply continuous_finsetProd; intro t _
  exact (continuous_apply_apply _ _).comp (continuous_id.clm_apply continuous_const)

theorem minimum_attained {a b} {R : Set (Maps a b)} {N : Maps a b}
    (h : Setting R N) (r k : ℕ) (c : Correlation) : MinimumAttained r R N k c := by
  intro X hx
  have hc := compact_null h
  obtain ⟨_,_,ne,_,_,channels,hN,_⟩ := h
  have alt := ChannelOutputs.output_density r k N hN X hx.1
  have low := (lsc_relative alt).comp (output_cont r k X).continuousOn
    (fun F hF => ChannelOutputs.output_density r k F (channels F hF) X hx.1)
  exact low.exists_isMinOn ne hc

theorem finiteLetter_iff_stein {a b} {R : Set (Maps a b)} {N : Maps a b}
    (h : Setting R N) (r k : ℕ) (c : Correlation) :
    FiniteLetter r R N k c ↔ HasSteinValue (blockRate r R N k (admissible r a k c)) (finiteValue r R N k c) := by
  refine ⟨fun t => t.1,fun t => ?_⟩
  letI : (nhdsWithin (0:ℝ) (Set.Ioo 0 1)).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0:ℝ)<1)]; infer_instance
  exact ⟨t,t.1.liminf_eq,minimum_attained h r k c⟩
end SteinGeometry
end

noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Information100.P60 Filter Topology
open scoped ENNReal
namespace SteinGeometry
variable {a b : ℕ} {R : Set (Maps a b)} {N : Maps a b}

def FixedProbeDirect (r : ℕ) (R : Set (Maps a b)) (N : Maps a b) (k : ℕ) (c : Correlation) : Prop :=
  ∀ X : admissible r a k c,
    (⨅ F : R, relativeBits (output r k F.val X.val) (output r k N X.val)) / k ≤
      operational (blockRate r R N k {X.val})

/-- Normalized binary weak converse for two fixed density matrices at n copies. -/
def CopyConverse (I : Type*) [Fintype I] [DecidableEq I] : Prop :=
  ∀ ρ σ : Mat I, IsDensityMatrix ρ → IsDensityMatrix σ → ∀ n : ℕ, 0 < n →
    ∀ ε ∈ Set.Ioo (0:ℝ) 1,
      testingBits {copies n ρ} (copies n σ) ε / n ≤
        (relativeBits ρ σ + (n:ℝ≥0∞)⁻¹) / ENNReal.ofReal (1-ε)

private theorem null_anti {I : Type*} [Fintype I] [DecidableEq I] {S T : Set (Mat I)}
    (h : S ⊆ T) (σ : Mat I) (ε : ℝ) : testingBits T σ ε ≤ testingBits S σ ε := by
  unfold testingBits
  apply iSup_le; intro t
  exact le_iSup_of_le ⟨t.val,t.property.1,fun ρ hρ => t.property.2 ρ (h hρ)⟩ le_rfl

theorem direct_lower {r k : ℕ} {c : Correlation} (direct : FixedProbeDirect r R N k c) :
    finiteValue r R N k c ≤ blockExponent r R N k c := by
  apply iSup_le; intro X
  apply (direct X).trans
  refine liminf_le_liminf ?_; apply Eventually.of_forall; intro ε
  refine liminf_le_liminf ?_; apply Eventually.of_forall; intro m
  apply ENNReal.div_le_div_right
  apply iSup_le; rintro ⟨Y,hY⟩
  change Y=X.val at hY; subst Y
  exact le_iSup_of_le X le_rfl

set_option maxHeartbeats 350000 in
theorem uniform_upper {r k : ℕ} {c : Correlation} (h : Setting R N) (hk : 0<k)
    (converse : CopyConverse (Reg r b k)) (ε : ℝ) (hε : ε ∈ Set.Ioo (0:ℝ) 1) (m : ℕ) :
    blockRate r R N k (admissible r a k c) m ε ≤
      (finiteValue r R N k c + ((m+1:ℕ):ℝ≥0∞)⁻¹ / k) / ENNReal.ofReal (1-ε) := by
  unfold blockRate; rw [ENNReal.iSup_div]; apply iSup_le; intro X
  obtain ⟨F,hF,hmin⟩ := minimum_attained h r k c X.val X.property
  let ρ := output r k F X.val
  let σ := output r k N X.val
  have hr := ChannelOutputs.output_density r k F (h.2.2.2.2.2.1 F hF) X.val X.property.1
  have hs := ChannelOutputs.output_density r k N h.2.2.2.2.2.2.1 X.val X.property.1
  have atmin : relativeBits ρ σ / k ≤ finiteValue r R N k c := by
    let D (Y : admissible r a k c) (G : R) := relativeBits (output r k G.val Y.val) (output r k N Y.val)
    have lb : ∀ G : R, relativeBits ρ σ ≤ D X G := fun G => hmin G.val G.property
    have low : relativeBits ρ σ ≤ ⨅ G : R, D X G := le_iInf lb
    exact (ENNReal.div_le_div_right low (k:ℝ≥0∞)).trans
      (le_iSup (fun Y : admissible r a k c => (⨅ G : R, D Y G) / k) X)
  have single := null_anti (T:={Y | ∃ G ∈ R, Y = copies (m+1) (output r k G X.val)})
    (S:={copies (m+1) ρ}) (Set.singleton_subset_iff.mpr ⟨F,hF,rfl⟩) (copies (m+1) σ) ε
  have hn : ((m+1:ℕ):ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hkn : (k:ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Nat.cast_mul,div_eq_mul_inv,ENNReal.mul_inv (Or.inl hkn) (Or.inr hn),mul_comm ((k:ℝ≥0∞)⁻¹),← mul_assoc]
  apply (ENNReal.div_le_div_right ((ENNReal.div_le_div_right single _).trans
    (converse ρ σ hr hs (m+1) (Nat.succ_pos _) ε hε)) _).trans
  rw [show ∀ x y z : ℝ≥0∞, x/y/z=x/z/y from fun x y z => by simp only [div_eq_mul_inv]; ac_rfl,ENNReal.add_div]
  exact ENNReal.div_le_div_right (add_le_add_left atmin _) _

theorem finiteLetter_of_tests {r k : ℕ} {c : Correlation} (h : Setting R N) (hk : 0<k)
    (direct : FixedProbeDirect r R N k c) (converse : CopyConverse (Reg r b k)) :
    FiniteLetter r R N k c := by
  apply (finiteLetter_iff_stein h r k c).mpr
  let e := finiteValue r R N k c
  let g := blockRate r R N k (admissible r a k c)
  let f := nhdsWithin (0:ℝ) (Set.Ioo 0 1)
  letI : (nhdsWithin (0:ℝ) (Set.Ioo 0 1)).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0:ℝ)<1)]; infer_instance
  have hkn : (k:ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  have inner (ε : ℝ) (hε : ε ∈ Set.Ioo (0:ℝ) 1) :
      limsup (fun m => g m ε) atTop ≤ e / ENNReal.ofReal (1-ε) := by
    have hb := limsup_le_limsup (f:=atTop) (Eventually.of_forall (uniform_upper (c:=c) h hk converse ε hε))
    apply hb.trans_eq
    apply Filter.Tendsto.limsup_eq
    have hz := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have hd := (ENNReal.continuous_div_const _ hkn).continuousAt.tendsto.comp hz
    have hn := (tendsto_const_nhds (x:=e)).add hd
    have he : ENNReal.ofReal (1-ε) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hε.2)
    simpa [Function.comp_def] using (ENNReal.continuous_div_const _ he).continuousAt.tendsto.comp hn
  have hden : Tendsto (fun ε : ℝ => ENNReal.ofReal (1-ε)) f (𝓝 1) := by
    have ht : Continuous (fun ε : ℝ => ENNReal.ofReal (1-ε)) := ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)
    simpa [ContinuousWithinAt,f] using ht.continuousWithinAt (s:=Set.Ioo (0:ℝ) 1) (x:=0)
  have topBound : limsup (fun ε => limsup (fun m => g m ε) atTop) f ≤ e := by
    apply (limsup_le_limsup (eventually_nhdsWithin_of_forall inner)).trans_eq
    apply Filter.Tendsto.limsup_eq
    simpa [f] using ENNReal.Tendsto.div (tendsto_const_nhds (x:=e)) (Or.inr one_ne_zero) hden (Or.inl ENNReal.one_ne_top)
  have botBound : e ≤ liminf (fun ε => liminf (fun m => g m ε) atTop) f := direct_lower direct
  have sandwich : ∀ᶠ ε in f, liminf (fun m => g m ε) atTop ≤ limsup (fun m => g m ε) atTop :=
    Eventually.of_forall fun _ => liminf_le_limsup
  exact ⟨tendsto_of_le_liminf_of_limsup_le botBound ((limsup_le_limsup sandwich).trans topBound),
    tendsto_of_le_liminf_of_limsup_le (botBound.trans (liminf_le_liminf sandwich)) topBound⟩
end SteinGeometry
end

noncomputable section

open scoped Matrix ComplexConjugate ENNReal

open Filter Topology

namespace QAlgorithms.Papers.Independent.Information100.P60

attribute [local instance] Classical.propDecidable Classical.decEq

/-- arxiv-2609.40355v1, PDF pp.11–13, Theorem 1, Eqs.(26)–(27); reference dimension a^k suffices. -/
theorem biid_stein_of_tests {a b : ℕ} (R : Set (Maps a b)) (N : Maps a b)
    (h : Setting R N) (k : ℕ) (hk : 0 < k)
    (directRef : SteinGeometry.FixedProbeDirect a R N k .unrestricted)
    (directPlain : SteinGeometry.FixedProbeDirect 1 R N k .unrestricted)
    (weakRef : SteinGeometry.CopyConverse (Reg a b k))
    (weakPlain : SteinGeometry.CopyConverse (Reg 1 b k)) :
    FiniteLetter a R N k .unrestricted ∧ FiniteLetter 1 R N k .unrestricted := 
  ⟨SteinGeometry.finiteLetter_of_tests h hk directRef weakRef,
   SteinGeometry.finiteLetter_of_tests h hk directPlain weakPlain⟩

end QAlgorithms.Papers.Independent.Information100.P60

end

noncomputable section

open scoped Matrix ComplexConjugate ENNReal

open Filter Topology

namespace QAlgorithms.Papers.Independent.Information100.P60

attribute [local instance] Classical.propDecidable Classical.decEq

/-- arxiv-2609.40355v1, PDF p.13, Corollary 1.1, Eqs.(33)–(34); reference dimension a. -/
theorem iid_stein_of_tests {a b : ℕ} (R : Set (Maps a b)) (N : Maps a b) (h : Setting R N)
    (directRef : SteinGeometry.FixedProbeDirect a R N 1 .unrestricted)
    (directPlain : SteinGeometry.FixedProbeDirect 1 R N 1 .unrestricted)
    (weakRef : SteinGeometry.CopyConverse (Reg a b 1))
    (weakPlain : SteinGeometry.CopyConverse (Reg 1 b 1)) :
    FiniteLetter a R N 1 .unrestricted ∧ FiniteLetter 1 R N 1 .unrestricted := 
  ⟨SteinGeometry.finiteLetter_of_tests h Nat.zero_lt_one directRef weakRef,
   SteinGeometry.finiteLetter_of_tests h Nat.zero_lt_one directPlain weakPlain⟩

end QAlgorithms.Papers.Independent.Information100.P60

end


noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Kronecker ENNReal Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ProductStein
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
private def tensor (A : Fin n → Mat I) : Mat (Fin n → I) :=
  fun x y => ∏ i, A i (x i) (y i)

private theorem tensor_pos (A : Fin n → Mat I) (h : ∀ i,(A i).PosSemidef) :
    (tensor A).PosSemidef := by
  let C i := CFC.sqrt (A i)
  have ch i : (C i)ᴴ=C i := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1.eq
  have cc i : C i*(C i)ᴴ=A i := by rw [ch]; exact CFC.sqrt_mul_sqrt_self _ (h i).nonneg
  have eq : tensor C*(tensor C)ᴴ=tensor A := by
    ext x y
    change (∑ z : Fin n → I,(∏ i,C i (x i) (z i))*star (∏ i,C i (y i) (z i)))=∏ i,A i (x i) (y i)
    simp only [← cc,star_prod,← Finset.prod_mul_distrib,Matrix.mul_apply,conjTranspose_apply,Fintype.prod_sum]
  exact eq ▸ posSemidef_self_mul_conjTranspose _


theorem product_density {r a k : ℕ} (τ : Fin k → Mat (Fin r × Fin a))
    (h : ∀ i, IsDensityMatrix (τ i)) : IsDensityMatrix (productProbe τ) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Fin r) (fun _ => Fin a)
  refine ⟨(tensor_pos τ (fun i => (h i).1)).submatrix e.symm,?_⟩
  change (∑ x : Reg r a k, ∏ i, τ i (e.symm x i) (e.symm x i))=1
  rw [e.symm.sum_comp (fun x => ∏ i, τ i (x i) (x i)), ← Fintype.prod_sum (fun i j => τ i j j)]
  simp only [show ∀ i, ∑ j,τ i j j=1 from fun i => (h i).2,Finset.prod_const_one]

theorem product_output {r a b k : ℕ} (F : Maps a b) (τ : Fin k → Mat (Fin r × Fin a)) :
    output r k F (productProbe τ)=productProbe (fun i => idTensorSuperop F (τ i)) := by
  have expand (X : Mat (Fin a)) (y z : Fin b) :
      (∑ i,∑ j, X i j * F (Matrix.single i j 1) y z)=F X y z := by
    have eq : X = ∑ i,∑ j,X i j • Matrix.single i j (1:ℂ) := by
      simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using matrix_eq_sum_single X
    conv_rhs => rw [eq]
    simp only [map_sum,Matrix.sum_apply,map_smul,Matrix.smul_apply,smul_eq_mul]
  apply Matrix.ext; intro y z
  let D (i : Fin k) := Matrix.of fun u v => τ i (y.1 i,u) (z.1 i,v)
  let f (i : Fin k) (u v : Fin a) := D i u v * F (Matrix.single u v 1) (y.2 i) (z.2 i)
  change (∑ x : Fin k → Fin a, ∑ w : Fin k → Fin a,
    (∏ i,D i (x i) (w i)) * ∏ i,F (Matrix.single (x i) (w i) 1) (y.2 i) (z.2 i))=∏ i,F (D i) (y.2 i) (z.2 i)
  simp_rw [← Finset.prod_mul_distrib]
  change (∑ x : Fin k → Fin a, ∑ w : Fin k → Fin a, ∏ i,f i (x i) (w i))=_
  have inner (x : Fin k → Fin a) := (Fintype.prod_sum (fun i v => f i (x i) v)).symm
  simp_rw [inner]
  rw [← Fintype.prod_sum (fun i u => ∑ v,f i u v)]
  exact Finset.prod_congr rfl fun i _ => expand _ _ _

variable {O K R : Type*} [Fintype O] [Fintype K] [Fintype R] [DecidableEq O] [DecidableEq R]
private theorem kraus_density (A : K → Matrix O I ℂ) (ha : IsKrausFamily A) (X : Mat I)
    (hx : IsDensityMatrix X) : IsDensityMatrix (krausApply A X) := by
  refine ⟨posSemidef_sum _ (fun j _ => hx.1.mul_mul_conjTranspose_same (A j)),?_⟩
  simp only [krausApply,trace_sum]
  simp only [fun j => trace_mul_cycle (A j) X (A j)ᴴ]
  rw [← trace_sum,← Matrix.sum_mul]
  rw [show ∑ j,(A j)ᴴ*A j=1 from ha, one_mul,hx.2]

private def lift (A : Matrix O I ℂ) : Matrix (R × O) (R × I) ℂ := (1 : Mat R) ⊗ₖ A
private theorem lift_normalized (A : K → Matrix O I ℂ) (ha : IsKrausFamily A) :
    IsKrausFamily (fun j => lift (R:=R) (A j)) := by
  unfold IsKrausFamily lift
  simp only [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,one_mul]
  let L := kroneckerBilinear (R:=ℂ) (α:=ℂ) (l:=R) (m:=R) (n:=I) (p:=I)
  change (∑ j, L (1:Mat R) ((A j)ᴴ*A j))=1
  rw [← map_sum,show ∑ j,(A j)ᴴ*A j=1 from ha]
  exact one_kronecker_one

private theorem lift_apply (A : K → Matrix O I ℂ) (X : Mat (R × I)) :
    idTensorSuperop (krausApply A) X=krausApply (fun j => lift (R:=R) (A j)) X := by
  ext ⟨r,i⟩ ⟨s,j⟩
  simp only [idTensorSuperop,krausApply,Matrix.of_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl; intro k _
  simp [lift,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,kronecker_apply,
    conjTranspose_apply,Matrix.of_apply,ite_mul,mul_ite,apply_ite,Finset.mul_sum,
    Finset.sum_ite_irrel]


theorem single_density {r a b : ℕ} (F : Maps a b) (hF : IsChannel F)
    (X : Mat (Fin r × Fin a)) (hX : IsDensityMatrix X) : IsDensityMatrix (idTensorSuperop F X) := by
  obtain ⟨m,A,hA,h⟩ := hF
  have eq : (F : Superop (Fin a) (Fin b))=krausApply A := funext h
  rw [eq,lift_apply]; exact kraus_density _ (lift_normalized _ hA) _ hX

theorem sum_minimum {r a b k : ℕ} {R : Set (Maps a b)} {N : Maps a b} (h : Setting R N)
    (τ : Fin k → Mat (Fin r × Fin a)) (ht : ∀ i, IsDensityMatrix (τ i)) :
    ∃ F ∈ R, ∀ G ∈ R, (∑ i, relativeBits (idTensorSuperop F (τ i)) (idTensorSuperop N (τ i))) ≤
      ∑ i, relativeBits (idTensorSuperop G (τ i)) (idTensorSuperop N (τ i)) := by
  let D (i : Fin k) (G : Maps a b) := relativeBits (idTensorSuperop G (τ i)) (idTensorSuperop N (τ i))
  have low (i : Fin k) : LowerSemicontinuousOn (D i) R := by
    have cont : Continuous (fun G : Maps a b => idTensorSuperop G (τ i)) := by
      apply continuous_matrix; intro p q
      exact (continuous_apply_apply p.2 q.2).comp (continuous_id.clm_apply continuous_const)
    exact (SteinGeometry.lsc_relative (single_density N h.2.2.2.2.2.2.1 _ (ht i))).comp cont.continuousOn
      (fun F hF => single_density F (h.2.2.2.2.2.1 F hF) _ (ht i))
  exact (lowerSemicontinuousOn_sum (a:=Finset.univ) (fun i _ => low i)).exists_isMinOn h.2.2.1 (SteinGeometry.compact_null h)

def TensorEntropy (r b k : ℕ) : Prop :=
  ∀ ρ σ : Fin k → Mat (Fin r × Fin b), (∀ i, IsDensityMatrix (ρ i)) → (∀ i, IsDensityMatrix (σ i)) →
    relativeBits (productProbe ρ) (productProbe σ) = ∑ i, relativeBits (ρ i) (σ i)

theorem product_value {r a b k : ℕ} {R : Set (Maps a b)} {N : Maps a b} (h : Setting R N)
    (additive : TensorEntropy r b k) : finiteValue r R N k .product = productValue r R N k := by
  let V (X : Mat (Reg r a k)) := (⨅ F : R, relativeBits (output r k F.val X) (output r k N X)) / k
  let W (τ : Fin k → Mat (Fin r × Fin a)) := (⨅ F : R, ∑ i, relativeBits (idTensorSuperop F.val (τ i)) (idTensorSuperop N (τ i))) / k
  have eq (τ) (ht : ∀ i, IsDensityMatrix (τ i)) : V (productProbe τ)=W τ := by
    unfold V W; congr 1; apply iInf_congr; intro F
    rw [product_output,product_output]
    exact additive _ _ (fun i => single_density F.val (h.2.2.2.2.2.1 _ F.property) _ (ht i))
      (fun i => single_density N h.2.2.2.2.2.2.1 _ (ht i))
  apply le_antisymm
  · apply iSup_le; rintro ⟨X,hX⟩
    obtain ⟨τ,ht,rfl⟩ := hX.2
    exact (eq τ ht).le.trans (le_iSup (fun t : {τ : Fin k → Mat (Fin r × Fin a) // ∀ i, IsDensityMatrix (τ i)} => W t.val) ⟨τ,ht⟩)
  · apply iSup_le; intro τ
    exact (eq τ.val τ.property).ge.trans (le_iSup (fun X : admissible r a k .product => V X.val)
      ⟨productProbe τ.val,product_density τ.val τ.property,τ.val,τ.property,rfl⟩)
end ProductStein
end
noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix ENNReal
namespace ProductStein
variable {r b k : ℕ}
private abbrev Site (r b : ℕ) := Fin r × Fin b
private def vec (v : Fin k → Site r b → ℂ) : Reg r b k → ℂ :=
  fun x => ∏ i,v i (x.1 i,x.2 i)

private theorem mulVec_tensor (A : Fin k → Mat (Site r b)) (v : Fin k → Site r b → ℂ) :
    (productProbe A).mulVec (vec v)=vec (fun i => (A i).mulVec (v i)) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Fin r) (fun _ => Fin b)
  funext x
  let w i (j : Site r b) := A i (x.1 i,x.2 i) j * v i j
  change (∑ y : Reg r b k, (∏ i,A i (x.1 i,x.2 i) (e.symm y i)) * ∏ i,v i (e.symm y i))=∏ i,∑ j,w i j
  simp_rw [← Finset.prod_mul_distrib]
  exact (e.symm.sum_comp (fun y => ∏ i,w i (y i))).trans (Fintype.prod_sum w).symm

/-- A support defect at any one site survives all other normalized factors. -/
theorem support_each (ρ σ : Fin k → Mat (Site r b)) (hρ : ∀ i, IsDensityMatrix (ρ i))
    (h : LinearMap.ker (productProbe σ).mulVecLin ≤ LinearMap.ker (productProbe ρ).mulVecLin) (j : Fin k) :
    LinearMap.ker (σ j).mulVecLin ≤ LinearMap.ker (ρ j).mulVecLin := by
  intro u hu
  by_contra hn
  change (ρ j).mulVec u ≠ 0 at hn
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hn
  have diag (i : Fin k) : ∃ d, ρ i d d ≠ 0 := by
    by_contra! hall
    have ht := (hρ i).2
    simp [trace,diag, hall] at ht
  choose d hd using diag
  let v : Fin k → Site r b → ℂ := Function.update (β:=fun _ => Site r b → ℂ) (fun i => Pi.single (d i) (1:ℂ)) j u
  have killed : (productProbe σ).mulVec (vec v)=0 := by
    rw [mulVec_tensor]; funext x
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    change (σ j).mulVec (v j) _=0
    simp only [v,Function.update_self]
    exact congrFun (show (σ j).mulVec u=0 from hu) _
  have zero : (productProbe ρ).mulVec (vec v)=0 := h (show vec v ∈ LinearMap.ker (productProbe σ).mulVecLin from killed)
  let y := Function.update d j z
  have nz : ∀ i, (ρ i).mulVec (v i) (y i) ≠ 0 := by
    intro i; by_cases hij : i=j
    · subst i; simpa [v,y] using hz
    · simpa [v,y,Function.update_of_ne hij,mulVec_single_one] using hd i
  rw [mulVec_tensor] at zero
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => nz i) (congrFun zero ((fun i => (y i).1), fun i => (y i).2))

private theorem factor {I : Type*} [Fintype I] [DecidableEq I] {A B : Mat I}
    (h : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) : ∃ L : Mat I, A=L*B := by
  let f := B.mulVecLin
  let g := A.mulVecLin
  let S := LinearMap.range f
  let t := ((LinearMap.ker f).liftQ g h).comp (f.quotKerEquivRange.symm.toLinearMap.comp S.subtype.leftInverse)
  have eq : g=t.comp f := by
    apply LinearMap.ext; intro x
    have hx : S.subtype.leftInverse (f x) = ⟨f x,x,rfl⟩ :=
      LinearMap.leftInverse_apply_of_inj S.ker_subtype ⟨f x,x,rfl⟩
    simp only [t,LinearMap.comp_apply,hx,LinearEquiv.coe_coe,LinearMap.quotKerEquivRange_symm_apply_image]
    exact (congrArg ((LinearMap.ker f).liftQ g h) (f.quotKerEquivRange_symm_apply_image x ⟨x,rfl⟩)).symm
  refine ⟨LinearMap.toMatrix' t,?_⟩
  simpa only [g,f,LinearMap.toMatrix'_comp,show ∀ M : Mat I, LinearMap.toMatrix' M.mulVecLin=M from fun M => Matrix.toLin'.symm_apply_apply M] using congrArg LinearMap.toMatrix' eq

private theorem tensor_mul (L B : Fin k → Mat (Site r b)) :
    productProbe L * productProbe B=productProbe (fun i => L i * B i) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Fin r) (fun _ => Fin b)
  ext x z
  let w i (j : Site r b) := L i (x.1 i,x.2 i) j * B i j (z.1 i,z.2 i)
  change (∑ y : Reg r b k, (∏ i,L i (x.1 i,x.2 i) (e.symm y i)) * ∏ i,B i (e.symm y i) (z.1 i,z.2 i))=∏ i,∑ j,w i j
  simp_rw [← Finset.prod_mul_distrib]
  exact (e.symm.sum_comp (fun y => ∏ i,w i (y i))).trans (Fintype.prod_sum w).symm

theorem support_iff (ρ σ : Fin k → Mat (Site r b)) (hρ : ∀ i, IsDensityMatrix (ρ i)) :
    LinearMap.ker (productProbe σ).mulVecLin ≤ LinearMap.ker (productProbe ρ).mulVecLin ↔
      ∀ i, LinearMap.ker (σ i).mulVecLin ≤ LinearMap.ker (ρ i).mulVecLin := by
  refine ⟨support_each ρ σ hρ,fun hs => ?_⟩
  choose L hL using fun i => factor (hs i)
  have eq : ρ=fun i => L i * σ i := funext hL
  rw [eq,← tensor_mul,Matrix.mulVecLin_mul]
  exact LinearMap.ker_le_ker_comp _ _

theorem relative_top_of_site (ρ σ : Fin k → Mat (Site r b)) (hρ : ∀ i, IsDensityMatrix (ρ i))
    (hσ : ∀ i, IsDensityMatrix (σ i)) (j : Fin k) (hj : ¬ LinearMap.ker (σ j).mulVecLin ≤ LinearMap.ker (ρ j).mulVecLin) :
    relativeBits (productProbe ρ) (productProbe σ)=⊤ := by
  have bad : ¬ LinearMap.ker (productProbe σ).mulVecLin ≤ LinearMap.ker (productProbe ρ).mulVecLin := fun h => hj (support_each ρ σ hρ h j)
  simp [relativeBits,product_density ρ hρ,product_density σ hσ,QuantumLoss.umegakiEntropy,if_neg bad,ENNReal.top_div_of_ne_top]
end ProductStein
end
noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped ENNReal
namespace ProductStein
/-- Relative entropy additivity restricted to support-compatible density pairs. -/
def FiniteTensorEntropy (r b k : ℕ) : Prop :=
  ∀ ρ σ : Fin k → Mat (Fin r × Fin b), (∀ i, IsDensityMatrix (ρ i)) → (∀ i, IsDensityMatrix (σ i)) →
    (∀ i, LinearMap.ker (σ i).mulVecLin ≤ LinearMap.ker (ρ i).mulVecLin) →
    relativeBits (productProbe ρ) (productProbe σ) = ∑ i, relativeBits (ρ i) (σ i)

theorem additivity_of_finite {r b k : ℕ} (finite : FiniteTensorEntropy r b k) : TensorEntropy r b k := by
  classical
  intro ρ σ hρ hσ
  by_cases h : ∀ i, LinearMap.ker (σ i).mulVecLin ≤ LinearMap.ker (ρ i).mulVecLin
  · exact finite ρ σ hρ hσ h
  push Not at h
  obtain ⟨j,hj⟩ := h
  have fail : ¬ LinearMap.ker (σ j).mulVecLin ≤ LinearMap.ker (ρ j).mulVecLin := hj
  rw [relative_top_of_site ρ σ hρ hσ j fail]
  apply le_antisymm
  · calc
      ⊤ = relativeBits (ρ j) (σ j) := by simp [relativeBits,hρ j,hσ j,QuantumLoss.umegakiEntropy,if_neg fail,ENNReal.top_div_of_ne_top]
      _ ≤ _ := Finset.single_le_sum (fun i _ => (bot_le : (0:ℝ≥0∞) ≤ relativeBits (ρ i) (σ i))) (Finset.mem_univ j)
  · exact le_top

theorem product_stein_of_tests {a b : ℕ} (R : Set (Maps a b)) (N : Maps a b)
    (h : Setting R N) (k : ℕ) (hk : 0 < k)
    (direct : ∀ r ∈ ({1,a} : Set ℕ), SteinGeometry.FixedProbeDirect r R N k .product)
    (weak : ∀ r ∈ ({1,a} : Set ℕ), SteinGeometry.CopyConverse (Reg r b k))
    (finite : ∀ r ∈ ({1,a} : Set ℕ), FiniteTensorEntropy r b k) :
    ∀ r ∈ ({1, a} : Set ℕ),
      FiniteLetter r R N k .product ∧ blockExponent r R N k .product = productValue r R N k := by
  intro r hr
  have letter := SteinGeometry.finiteLetter_of_tests h hk (direct r hr) (weak r hr)
  exact ⟨letter,letter.2.1.trans (product_value h (additivity_of_finite (finite r hr)))⟩
end ProductStein
end
noncomputable section

open scoped Matrix ComplexConjugate ENNReal

open Filter Topology

namespace QAlgorithms.Papers.Independent.Information100.P60

attribute [local instance] Classical.propDecidable Classical.decEq

/-- arxiv-2609.40355v1, PDF p.14, Corollary 1.3, Eqs.(39)–(40); one channel minimizes the sum. -/
theorem product_stein_reduction {a b : ℕ} (R : Set (Maps a b)) (N : Maps a b)
    (h : Setting R N) (k : ℕ) (hk : 0 < k)
    (direct : ∀ r ∈ ({1,a} : Set ℕ), SteinGeometry.FixedProbeDirect r R N k .product)
    (weak : ∀ r ∈ ({1,a} : Set ℕ), SteinGeometry.CopyConverse (Reg r b k))
    (finite : ∀ r ∈ ({1,a} : Set ℕ), ProductStein.FiniteTensorEntropy r b k) : ∀ r ∈ ({1, a} : Set ℕ),
      FiniteLetter r R N k .product ∧ blockExponent r R N k .product = productValue r R N k := ProductStein.product_stein_of_tests R N h k hk direct weak finite

end QAlgorithms.Papers.Independent.Information100.P60

end


noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
namespace ProductEntropy
variable {I : Type*} [Fintype I] [DecidableEq I]
def diagR (v : I → ℝ) : Mat I := diagonal (fun i => (v i : ℂ))

/-- Apply a scalar function in any orthonormal eigenbasis, including repeated eigenvalues. -/
theorem spectral_calc {A U : Mat I} (hA : A.IsHermitian) (v : I → ℝ)
    (hu : U*Uᴴ=1) (ev : A*U=U*diagR v) (f : ℝ → ℝ) :
    cfc f A = U * diagR (f ∘ v) * Uᴴ := by
  let W := hA.eigenvectorUnitary.val
  let p := hA.eigenvalues
  have wh : Wᴴ*W=1 := Unitary.coe_star_mul_self _
  have ww : W*Wᴴ=1 := Unitary.coe_mul_star_self _
  have spec : A=W*diagR p*Wᴴ := hA.spectral_theorem
  let H := Wᴴ*U
  have comm : diagR p * H=H * diagR v := by
    have e := congrArg (fun M : Mat I => Wᴴ*M) ev
    simpa only [spec,← mul_assoc,wh,one_mul,H] using e
  have fc : diagR (f ∘ p)*H=H*diagR (f ∘ v) := by
    ext i j
    have e := congrArg (fun M : Mat I => M i j) comm
    simp only [diagR,diagonal_mul,mul_diagonal,Function.comp_apply] at e ⊢
    by_cases eq : p i=v j
    · rw [eq,mul_comm]
    · have neq : (p i:ℂ) ≠ (v j:ℂ) := by exact_mod_cast eq
      have z : H i j=0 := by
        by_contra hn
        exact neq (mul_right_cancel₀ hn (e.trans (mul_comm _ _)))
      simp [z]
  have c : cfc f A=W*diagR (f ∘ p)*Wᴴ := by
    rw [hA.cfc_eq]; rfl
  have eqU : W*H=U := by change W*(Wᴴ*U)=U; rw [← mul_assoc,ww,one_mul]
  calc
    _ = (cfc f A * U)*Uᴴ := by rw [mul_assoc,hu,mul_one]
    _ = W*(diagR (f ∘ p)*H)*Uᴴ := by simp only [c,H,mul_assoc]
    _ = _ := by rw [fc,← mul_assoc,eqU]

theorem log_moment {A B U : Mat I} (hB : B.IsHermitian) (v : I → ℝ) (hu : U*Uᴴ=1)
    (ev : B*U=U*diagR v) :
    (A*cfc Real.log B).trace.re = ∑ j,((Uᴴ*A*U) j j).re * Real.log (v j) := by
  rw [spectral_calc hB v hu ev,← mul_assoc,trace_mul_comm _ Uᴴ]
  simp only [← mul_assoc,Matrix.trace,Matrix.diag,diagR,Matrix.mul_diagonal,Function.comp_apply,
    Complex.re_sum,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero]

theorem weight_vanish {A B U : Mat I} (v : I → ℝ) (ev : B*U=U*diagR v)
    (supp : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) {j : I} (hj : v j=0) :
    (Uᴴ*A*U) j j=0 := by
  have bz : B.mulVec (U.col j)=0 := by
    funext i
    have eq := congrArg (fun M : Mat I => M i j) ev
    simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct,hj,diagR,Matrix.col,Matrix.diagonal_apply,
      mul_ite,Finset.sum_ite_eq'] using eq
  have az : A.mulVec (U.col j)=0 := supp (show U.col j ∈ LinearMap.ker B.mulVecLin from bz)
  rw [mul_assoc,Matrix.mul_apply]
  apply Finset.sum_eq_zero; intro i _
  have eq : (A*U) i j=0 := congrFun az i
  rw [eq,mul_zero]

theorem xlog_moment {A : Mat I} (hA : A.IsHermitian) :
    cfc (fun x : ℝ => x*Real.log x) A=A*cfc Real.log A := by
  have cf (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := by
    rw [hA.spectrum_real_eq_range_eigenvalues]; exact (Set.finite_range _).continuousOn _
  rw [cfc_mul (fun x : ℝ => x) Real.log A (cf _) (cf _), cfc_id' (R:=ℝ) (a:=A) (p:=IsSelfAdjoint) hA]
end ProductEntropy
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
namespace ProductEntropy
theorem weighted_product_log {J I : Type*} [Fintype J] [Fintype I] [DecidableEq J]
    (w v : J → I → ℝ) (mass : ∀ j, ∑ i,w j i=1)
    (compatible : ∀ j i, v j i=0 → w j i=0) :
    (∑ x : J → I, (∏ j,w j (x j))*Real.log (∏ j,v j (x j)))=
      ∑ j, ∑ i,w j i*Real.log (v j i) := by
  classical
  have split (x : J → I) :
      (∏ j,w j (x j))*Real.log (∏ j,v j (x j)) =
      ∑ j,(∏ s,w s (x s))*Real.log (v j (x j)) := by
    rw [← Finset.mul_sum]
    by_cases h : ∀ j, v j (x j) ≠ 0
    · rw [Real.log_prod (fun j _ => h j)]
    · push Not at h; obtain ⟨j,hj⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (compatible j (x j) hj),zero_mul,zero_mul]
  simp_rw [split]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  let f (s : J) (i : I) := w s i * (if s=j then Real.log (v s i) else 1)
  have eq (x : J → I) : (∏ s,w s (x s))*Real.log (v j (x j))=∏ s,f s (x s) := by
    simp only [f,Finset.prod_mul_distrib,Fintype.prod_ite_eq']
  simp_rw [eq]; rw [← Fintype.prod_sum f,Finset.prod_eq_single j]
  · simp [f]
  · intro s _ hs; simpa [f,hs] using mass s
  · simp

variable {r b k : ℕ}
private abbrev S (r b : ℕ) := Fin r × Fin b
private def e := Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Fin r) (fun _ => Fin b)
private theorem tensor_mul' (L B : Fin k → Mat (S r b)) :
    productProbe L * productProbe B=productProbe (fun i => L i * B i) := by
  ext x z
  let w i (j : S r b) := L i (x.1 i,x.2 i) j * B i j (z.1 i,z.2 i)
  change (∑ y : Reg r b k, (∏ i,L i (x.1 i,x.2 i) (e.symm y i)) * ∏ i,B i (e.symm y i) (z.1 i,z.2 i))=∏ i,∑ j,w i j
  simp_rw [← Finset.prod_mul_distrib]
  exact (e.symm.sum_comp (fun y => ∏ i,w i (y i))).trans (Fintype.prod_sum w).symm

private theorem tensor_star (U : Fin k → Mat (S r b)) :
    (productProbe U)ᴴ=productProbe (fun i => (U i)ᴴ) := by
  ext x y; simp [productProbe,conjTranspose_apply,star_prod]
private theorem tensor_diag (v : Fin k → S r b → ℝ) :
    productProbe (fun i => diagR (v i))=diagR (fun x => ∏ i,v i (e.symm x i)) := by
  ext x y
  by_cases h : x=y
  · subst y; simp [productProbe,diagR,e]
  · have ne : ¬ ∀ i,e.symm x i=e.symm y i := fun t => h (e.symm.injective (funext t))
    push Not at ne; obtain ⟨i,hi⟩ := ne
    rw [show diagR (fun x => ∏ i,v i (e.symm x i)) x y=0 from Matrix.diagonal_apply_ne _ h]
    apply Finset.prod_eq_zero (Finset.mem_univ i); exact Matrix.diagonal_apply_ne _ hi
private theorem tensor_one : productProbe (fun _ : Fin k => (1 : Mat (S r b)))=1 := by
  simpa [diagR] using (tensor_diag (r:=r) (b:=b) (k:=k) (fun _ _ => 1))

theorem product_log_moment (A B : Fin k → Mat (S r b)) (ha : ∀ i,IsDensityMatrix (A i))
    (hb : ∀ i,IsDensityMatrix (B i)) (hs : ∀ i,LinearMap.ker (B i).mulVecLin ≤ LinearMap.ker (A i).mulVecLin) :
    ((productProbe A)*cfc Real.log (productProbe B)).trace.re = ∑ i,((A i)*cfc Real.log (B i)).trace.re := by
  let U i := (hb i).1.1.eigenvectorUnitary.val
  let p i := (hb i).1.1.eigenvalues
  have un i : U i*(U i)ᴴ=1 := Unitary.coe_mul_star_self _
  have nu i : (U i)ᴴ*U i=1 := Unitary.coe_star_mul_self _
  have ev i : B i*U i=U i*diagR (p i) := by
    conv_lhs => lhs; rw [show B i=U i*diagR (p i)*(U i)ᴴ from (hb i).1.1.spectral_theorem]
    rw [mul_assoc,nu,mul_one]
  let D i := (U i)ᴴ*A i*U i
  let w i j := ((D i) j j).re
  have mass i : ∑ j,w i j=1 := by
    change (∑ j,((D i) j j).re)=1
    rw [← Complex.re_sum]
    change (D i).trace.re=1
    simp [D,Matrix.trace_mul_cycle,un,(ha i).2]
  have van i j (hj : p i j=0) : w i j=0 := by
    simp [w,D,weight_vanish (p i) (ev i) (hs i) hj]
  have realD i j : ((w i j : ℝ):ℂ)=D i j j := by
    apply Complex.conj_eq_iff_re.mp
    exact congrArg (fun M : Mat (S r b) => M j j) ((ha i).1.conjTranspose_mul_mul_same (U i)).1.eq
  let V := productProbe U
  have unit : V*Vᴴ=1 := by unfold V; rw [tensor_star,tensor_mul']; simpa only [un] using (tensor_one (r:=r) (b:=b) (k:=k))
  have eigen : productProbe B * V=V*diagR (fun x => ∏ i,p i (e.symm x i)) := by
    unfold V; rw [← tensor_diag,tensor_mul',tensor_mul']; simp only [ev]
  rw [log_moment (ProductStein.product_density B hb).1.1 _ unit eigen]
  have rot : Vᴴ*productProbe A*V=productProbe D := by unfold V; rw [tensor_star,tensor_mul',tensor_mul']
  rw [rot]
  have coeff x : ((productProbe D) x x).re=∏ i,w i (e.symm x i) := by
    change (∏ i,D i (e.symm x i) (e.symm x i)).re=_
    rw [← Complex.ofReal_re (∏ i,w i (e.symm x i))]
    congr 1
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ => (realD i _).symm
  simp_rw [coeff]
  rw [e.symm.sum_comp (fun x => (∏ i,w i (x i))*Real.log (∏ i,p i (x i))),weighted_product_log w p mass van]
  exact Finset.sum_congr rfl fun i _ => (log_moment (hb i).1.1 (p i) (un i) (ev i)).symm
end ProductEntropy
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
namespace ProductEntropy
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem scalar_bound {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (guard : y=0 → w*x=0) : w*(x-y) ≤ w*x*(Real.log x-Real.log y) := by
  by_cases z : x=0
  · subst x; simp [mul_nonneg hw hy]
  by_cases zy : y=0
  · have g := guard zy; subst y; simp [g]
  have pos := div_pos (hy.lt_of_ne' zy) (hx.lt_of_ne' z)
  have l := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos pos) hx
  simp only [Real.log_div zy z,mul_sub,mul_div_cancel₀ _ z,mul_one] at l
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith [mul_sub x (Real.log y) (Real.log x),mul_sub x (Real.log x) (Real.log y)]) hw

theorem raw_nonneg {A B : Mat I} (ha : IsDensityMatrix A) (hb : IsDensityMatrix B)
    (hs : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) :
    0 ≤ (cfc (fun x : ℝ => x*Real.log x) A-A*cfc Real.log B).trace.re := by
  let U := ha.1.1.eigenvectorUnitary.val
  let V := hb.1.1.eigenvectorUnitary.val
  let p := ha.1.1.eigenvalues
  let q := hb.1.1.eigenvalues
  have su : A=U*diagR p*Uᴴ := ha.1.1.spectral_theorem
  have sv : B=V*diagR q*Vᴴ := hb.1.1.spectral_theorem
  have uu : U*Uᴴ=1 := Unitary.coe_mul_star_self _
  have vv : V*Vᴴ=1 := Unitary.coe_mul_star_self _
  have un : Uᴴ*U=1 := Unitary.coe_star_mul_self _
  have vn : Vᴴ*V=1 := Unitary.coe_star_mul_self _
  have ev : B*V=V*diagR q := by rw [sv,mul_assoc,vn,mul_one]
  have eu : A*U=U*diagR p := by rw [su,mul_assoc,un,mul_one]
  let H := Uᴴ*V
  let w i j := Complex.normSq (H i j)
  have row i : ∑ j,w i j=1 := by
    have id : H*Hᴴ=1 := by simp only [H,conjTranspose_mul,conjTranspose_conjTranspose,mul_assoc]; rw [← mul_assoc V,vv,one_mul,un]
    have eq := congrArg (fun M : Mat I => (M i i).re) id
    simpa [w,Matrix.mul_apply,Complex.re_sum,conjTranspose_apply,Complex.mul_conj] using eq
  have col j : ∑ i,w i j=1 := by
    have id : Hᴴ*H=1 := by simp only [H,conjTranspose_mul,conjTranspose_conjTranspose,mul_assoc]; rw [← mul_assoc U,uu,one_mul,vn]
    have eq := congrArg (fun M : Mat I => (M j j).re) id
    simpa [w,Matrix.mul_apply,Complex.re_sum,conjTranspose_apply,← Complex.normSq_eq_conj_mul_self] using eq
  have wp j : ((Vᴴ*A*V) j j).re=∑ i,w i j*p i := by
    have id : Vᴴ*A*V=Hᴴ*diagR p*H := by simp only [su,H,conjTranspose_mul,conjTranspose_conjTranspose,mul_assoc]
    rw [id,Matrix.mul_apply,Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [diagR,Matrix.mul_diagonal,conjTranspose_apply]
    change ((star (H i j) * (p i : ℂ)) * H i j).re=_
    rw [mul_right_comm]
    simp [w,← Complex.normSq_eq_conj_mul_self,Complex.mul_re]
  have pos i j : 0 ≤ w i j*p i := mul_nonneg (Complex.normSq_nonneg _) (ha.1.eigenvalues_nonneg _)
  have g i j (z : q j=0) : w i j*p i=0 := by
    have eq := wp j
    rw [weight_vanish q ev hs z,Complex.zero_re] at eq
    exact le_antisymm ((Finset.single_le_sum (fun t _ => pos t j) (Finset.mem_univ i)).trans_eq eq.symm) (pos i j)
  have massA : ∑ i,p i=1 := by simpa [p,Complex.re_sum] using congrArg Complex.re (ha.1.1.trace_eq_sum_eigenvalues.symm.trans ha.2)
  have massB : ∑ j,q j=1 := by simpa [q,Complex.re_sum] using congrArg Complex.re (hb.1.1.trace_eq_sum_eigenvalues.symm.trans hb.2)
  have marg (f : I → ℝ) (i : I) : ∑ j,w i j*f i=f i := by rw [← Finset.sum_mul,row,one_mul]
  have marg' (f : I → ℝ) (j : I) : ∑ i,w i j*f j=f j := by rw [← Finset.sum_mul,col,one_mul]
  have left : (∑ i,∑ j,w i j*(p i-q j))=0 := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,marg]
    rw [Finset.sum_comm (f:=fun i j => w i j*q j)]; simp_rw [marg']; rw [massA,massB,sub_self]
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Finset.sum_le_sum (s:=Finset.univ)
    (fun j _ => scalar_bound (ha.1.eigenvalues_nonneg i) (hb.1.eigenvalues_nonneg j) (Complex.normSq_nonneg (H i j)) (g i j)))
  rw [left] at bound
  rw [trace_sub,Complex.sub_re,xlog_moment ha.1.1,log_moment ha.1.1 p uu eu,log_moment hb.1.1 q vv ev]
  have id : Uᴴ*A*U=diagR p := by rw [su,← mul_assoc,← mul_assoc,un,one_mul,mul_assoc,un,mul_one]
  simp only [id,diagR,Matrix.diagonal_apply_eq,Complex.ofReal_re,wp,Finset.sum_mul]
  change 0 ≤ ∑ i,∑ j,w i j*p i*(Real.log (p i)-Real.log (q j)) at bound
  simp_rw [mul_sub,Finset.sum_sub_distrib] at bound
  have e i : (∑ j,w i j*p i*Real.log (p i))=p i*Real.log (p i) := by simp_rw [mul_assoc]; exact marg (fun i => p i*Real.log (p i)) i
  simp_rw [e] at bound
  rwa [Finset.sum_comm (f:=fun i j => w i j*p i*Real.log (q j))] at bound
end ProductEntropy
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
namespace ProductEntropy
theorem finite_additivity (r b k : ℕ) : ProductStein.FiniteTensorEntropy r b k := by
  intro A B ha hb hs
  let a := productProbe A
  let b' := productProbe B
  have hA := ProductStein.product_density A ha
  have hB := ProductStein.product_density B hb
  have block := (ProductStein.support_iff A B ha).mpr hs
  let raw {I : Type} [Fintype I] [DecidableEq I] (x y : Mat I) :=
    (cfc (fun t : ℝ => t*Real.log t) x-x*cfc Real.log y).trace.re
  have natural : raw a b' = ∑ i,raw (A i) (B i) := by
    simp only [raw,trace_sub,Complex.sub_re]
    rw [xlog_moment hA.1.1, product_log_moment A A ha ha (fun _ => le_rfl),product_log_moment A B ha hb hs]
    simp only [fun i => xlog_moment (ha i).1.1,Finset.sum_sub_distrib]
  have expand {I : Type} [Fintype I] [DecidableEq I] {x y : Mat I} (hx : IsDensityMatrix x) (hy : IsDensityMatrix y)
      (guard : LinearMap.ker y.mulVecLin ≤ LinearMap.ker x.mulVecLin) :
      relativeBits x y=ENNReal.ofReal (raw x y)/ENNReal.ofReal (Real.log 2) := by
    simp [relativeBits,hx,hy,QuantumLoss.umegakiEntropy,guard,raw]
  rw [expand hA hB block]
  change ENNReal.ofReal (raw a b')/_=_
  rw [natural,ENNReal.ofReal_sum_of_nonneg (fun i _ => raw_nonneg (ha i) (hb i) (hs i))]
  simp only [div_eq_mul_inv,Finset.sum_mul,fun i => expand (ha i) (hb i) (hs i),raw]

theorem tensor_additivity (r b k : ℕ) : ProductStein.TensorEntropy r b k :=
  ProductStein.additivity_of_finite (finite_additivity r b k)
theorem product_stein_of_testing {a b : ℕ} (R : Set (Maps a b)) (N : Maps a b)
    (h : Setting R N) (k : ℕ) (hk : 0 < k)
    (direct : ∀ r ∈ ({1,a} : Set ℕ), SteinGeometry.FixedProbeDirect r R N k .product)
    (weak : ∀ r ∈ ({1,a} : Set ℕ), SteinGeometry.CopyConverse (Reg r b k)) :
    ∀ r ∈ ({1, a} : Set ℕ),
      FiniteLetter r R N k .product ∧ blockExponent r R N k .product = productValue r R N k :=
  ProductStein.product_stein_of_tests R N h k hk direct weak (fun r _ => finite_additivity r b k)
end ProductEntropy
end


noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
namespace BinaryConverse
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
def pull (e : J ≃ I) (M : Mat I) : Mat J := M.submatrix e e
private theorem pull_mul (e : J ≃ I) (A B : Mat I) : pull e A * pull e B=pull e (A*B) :=
  submatrix_mul_equiv A B e e e
private theorem pull_trace (e : J ≃ I) (A : Mat I) : (pull e A).trace=A.trace :=
  e.sum_comp (fun j => A j j)
theorem pull_density (e : J ≃ I) {A : Mat I} (h : IsDensityMatrix A) : IsDensityMatrix (pull e A) :=
  ⟨h.1.submatrix _,(pull_trace e A).trans h.2⟩
private theorem pull_support (e : J ≃ I) {A B : Mat I}
    (h : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) :
    LinearMap.ker (pull e B).mulVecLin ≤ LinearMap.ker (pull e A).mulVecLin := by
  intro v hv
  change (B.submatrix e e).mulVec v=0 at hv
  rw [submatrix_mulVec_equiv] at hv
  have z : B.mulVec (v ∘ e.symm)=0 := by
    funext i; simpa using congrFun hv (e.symm i)
  have za : A.mulVec (v ∘ e.symm)=0 := h (show v ∘ e.symm ∈ LinearMap.ker B.mulVecLin from z)
  change (A.submatrix e e).mulVec v=0
  rw [submatrix_mulVec_equiv,za]; rfl

private theorem pull_cfc (e : J ≃ I) {A : Mat I} (h : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f (pull e A)=pull e (cfc f A) := by
  let U := h.eigenvectorUnitary.val
  let p := h.eigenvalues
  have ev : A*U=U*ProductEntropy.diagR p := by
    conv_lhs => lhs; rw [show A=U*ProductEntropy.diagR p*Uᴴ from h.spectral_theorem]
    rw [mul_assoc,show Uᴴ*U=1 from Unitary.coe_star_mul_self _,mul_one]
  have hu : U*Uᴴ=1 := Unitary.coe_mul_star_self _
  have starU : (pull e U)ᴴ=pull e Uᴴ := rfl
  have u : pull e U * (pull e U)ᴴ=1 := by rw [starU,pull_mul,hu]; exact Matrix.submatrix_one_equiv e
  have dg (v : I → ℝ) : pull e (ProductEntropy.diagR v)=ProductEntropy.diagR (v ∘ e) :=
    Matrix.submatrix_diagonal_equiv _ e
  have eig : pull e A * pull e U=pull e U*ProductEntropy.diagR (p ∘ e) := by rw [pull_mul,ev,← dg, pull_mul]
  have h' : (pull e A).IsHermitian := h.submatrix _
  rw [ProductEntropy.spectral_calc h' _ u eig f,ProductEntropy.spectral_calc h p hu ev f]
  change pull e U*ProductEntropy.diagR ((f ∘ p) ∘ e)*(pull e U)ᴴ=_
  rw [← dg,starU,pull_mul,pull_mul]

theorem relative_pull (e : J ≃ I) {A B : Mat I} (ha : IsDensityMatrix A) (hb : IsDensityMatrix B) :
    relativeBits (pull e A) (pull e B)=relativeBits A B := by
  have inv (M : Mat I) : pull e.symm (pull e M)=M := by ext i j; simp [pull]
  have eq : LinearMap.ker (pull e B).mulVecLin ≤ LinearMap.ker (pull e A).mulVecLin ↔
      LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin :=
    ⟨fun t => by simpa only [inv] using pull_support e.symm t,pull_support e⟩
  simp only [relativeBits,ha,hb,pull_density e ha,pull_density e hb,and_self,dif_pos,
    QuantumLoss.umegakiEntropy,eq,pull_cfc e ha.1.1,pull_cfc e hb.1.1,pull_mul,trace_sub,pull_trace]
  by_cases h : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin
  · rw [if_pos (eq.mpr h),if_pos h]
  · rw [if_neg (fun t => h (eq.mp t)),if_neg h]

private def site : Fin 1 × Fin (Fintype.card I) ≃ I :=
  (Equiv.uniqueProd _ _).trans (Fintype.equivFin I).symm
private def block (n : ℕ) : Reg 1 (Fintype.card I) n ≃ (Fin n → I) :=
  (Equiv.uniqueProd _ _).trans (Equiv.arrowCongr (Equiv.refl _) (Fintype.equivFin I).symm)
private theorem align (n : ℕ) (M : Mat I) :
    pull (block n) (copies n M)=productProbe (fun _ => pull site M) := rfl
theorem copies_density (n : ℕ) {A : Mat I} (h : IsDensityMatrix A) : IsDensityMatrix (copies n A) := by
  have hd := ProductStein.product_density (fun _ : Fin n => pull site A) (fun _ => pull_density site h)
  rw [← align] at hd
  have eq : pull (block n).symm (pull (block n) (copies n A))=copies n A := by ext; simp [pull]
  exact eq ▸ pull_density (block n).symm hd

theorem copies_relative (n : ℕ) {A B : Mat I} (ha : IsDensityMatrix A) (hb : IsDensityMatrix B) :
    relativeBits (copies n A) (copies n B)=(n:ℝ≥0∞)*relativeBits A B := by
  rw [← relative_pull (block n) (copies_density n ha) (copies_density n hb),align,align]
  rw [ProductEntropy.tensor_additivity 1 (Fintype.card I) n _ _ (fun _ => pull_density site ha) (fun _ => pull_density site hb)]
  simp [relative_pull site ha hb,nsmul_eq_mul]
end BinaryConverse
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
namespace BinaryConverse
def binaryRaw (p q : ℝ) : ℝ :=
  p*(Real.log p-Real.log q)+(1-p)*(Real.log (1-p)-Real.log (1-q))
def binaryBits (p q : ℝ) : ℝ≥0∞ :=
  if (q=0 ∧ p≠0) ∨ (q=1 ∧ p≠1) then ⊤
  else ENNReal.ofReal (binaryRaw p q / Real.log 2)
def surprise (q : ℝ) : ℝ≥0∞ := if q=0 then ⊤ else ENNReal.ofReal (-Real.logb 2 q)

theorem classical_weak {p q ε : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hε : ε < 1) (he : 1-ε ≤ p) :
    surprise q * ENNReal.ofReal (1-ε) ≤ binaryBits p q + 1 := by
  by_cases bad : (q=0 ∧ p≠0) ∨ (q=1 ∧ p≠1)
  · simp [binaryBits,bad]
  have nq : q ≠ 0 := fun e => bad (Or.inl ⟨e,ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hε) he)⟩)
  have neglog : 0 ≤ -Real.log q := neg_nonneg.mpr (Real.log_nonpos hq.1 hq.2)
  have hc := Real.binEntropy_le_log_two (p:=p)
  simp only [Real.binEntropy,Real.log_inv] at hc
  have tail := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.2)
    (Real.log_nonpos (sub_nonneg.mpr hq.2) (by linarith [hq.1]))
  have easy := mul_le_mul_of_nonneg_left he neglog
  have inNats : -Real.log q*(1-ε) ≤ binaryRaw p q + Real.log 2 := by
    unfold binaryRaw; nlinarith only [easy,hc,tail]
  have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have inBits : (-Real.logb 2 q)*(1-ε) ≤ binaryRaw p q/Real.log 2+1 := by
    rw [Real.logb,← neg_div,div_mul_eq_mul_div]
    calc
      _ ≤ (binaryRaw p q + Real.log 2)/Real.log 2 := (div_le_div_iff_of_pos_right two).mpr inNats
      _ = _ := by rw [add_div,div_self two.ne']
  rw [surprise,if_neg nq,binaryBits,if_neg bad,← ENNReal.ofReal_mul (by rw [Real.logb,← neg_div]; exact div_nonneg neglog two.le)]
  exact (ENNReal.ofReal_le_ofReal inBits).trans (by simpa using ENNReal.ofReal_add_le (p:=binaryRaw p q / Real.log 2) (q:=1))

variable {I : Type*} [Fintype I] [DecidableEq I]
private theorem prob_nonneg {A B : Mat I} (ha : A.PosSemidef) (hb : B.PosSemidef) : 0≤effectProb A B := by
  unfold effectProb
  obtain ⟨X,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [Matrix.mul_assoc,trace_mul_comm]
  exact (Complex.nonneg_iff.mp (hb.mul_mul_conjTranspose_same X).trace_nonneg).1
theorem prob_interval {E ρ : Mat I} (he : IsEffect E) (hρ : IsDensityMatrix ρ) :
    effectProb E ρ ∈ Set.Icc 0 1 := by
  refine ⟨prob_nonneg he.1 hρ.1,?_⟩
  have h := prob_nonneg he.2 hρ.1
  simpa [effectProb,Matrix.sub_mul,trace_sub,hρ.2] using h

/-- Binary measurement data processing, in bits, for a particular state pair. -/
def BinaryDPI (ρ σ : Mat I) : Prop :=
  ∀ T : Mat I, IsEffect T → binaryBits (effectProb T ρ) (effectProb T σ) ≤ relativeBits ρ σ

theorem single_weak {ρ σ : Mat I} (hr : IsDensityMatrix ρ) (hs : IsDensityMatrix σ)
    (dpi : BinaryDPI ρ σ) {ε : ℝ} (he : ε<1) :
    testingBits {ρ} σ ε ≤ (relativeBits ρ σ+1)/ENNReal.ofReal (1-ε) := by
  unfold testingBits
  apply iSup_le; intro T
  have h := T.property.2 ρ (Set.mem_singleton ρ)
  have accept : 1-ε ≤ effectProb T.val ρ := by
    have eq : effectProb (1-T.val) ρ=1-effectProb T.val ρ := by simp [effectProb,Matrix.sub_mul,trace_sub,hr.2]
    rw [eq] at h; linarith
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr he))) (Or.inl ENNReal.ofReal_ne_top)).mpr
  exact (classical_weak (prob_interval T.property.1 hr) (prob_interval T.property.1 hs) he accept).trans
    (add_le_add_left (dpi T.val T.property.1) _)

theorem copy_bound {ρ σ : Mat I} (hr : IsDensityMatrix ρ) (hs : IsDensityMatrix σ)
    {n : ℕ} (hn : 0<n) (dpi : BinaryDPI (copies n ρ) (copies n σ)) {ε : ℝ} (he : ε<1) :
    testingBits {copies n ρ} (copies n σ) ε / n ≤
      (relativeBits ρ σ + (n:ℝ≥0∞)⁻¹) / ENNReal.ofReal (1-ε) := by
  have bound := ENNReal.div_le_div_right (single_weak (copies_density n hr) (copies_density n hs) dpi he) (n:ℝ≥0∞)
  rw [copies_relative n hr hs] at bound
  have pos : (n:ℝ≥0∞)≠0 := by exact_mod_cast hn.ne'
  apply bound.trans_eq
  rw [show ∀ x y z : ℝ≥0∞, x/y/z=x/z/y from fun x y z => by simp only [div_eq_mul_inv]; ac_rfl, ENNReal.add_div,
    mul_comm (n:ℝ≥0∞),ENNReal.mul_div_cancel_right pos (by simp),one_div]

theorem converse_of_binary_dpi (I : Type*) [Fintype I] [DecidableEq I]
    (dpi : ∀ n : ℕ, ∀ ρ σ : Mat (Fin n → I), IsDensityMatrix ρ → IsDensityMatrix σ → BinaryDPI ρ σ) :
    SteinGeometry.CopyConverse I := by
  intro ρ σ hr hs n hn ε he
  exact copy_bound hr hs hn (dpi n _ _ (copies_density n hr) (copies_density n hs)) he.2
end BinaryConverse
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
namespace BinaryConverse
variable {I : Type*} [Fintype I] [DecidableEq I]
/-- Weighted log-sum for one outcome of a stochastic binary readout. -/
theorem outcome_logsum (p q t : I → ℝ) (hp : ∀ i,0≤p i) (hq : ∀ i,0≤q i)
    (ht : ∀ i,0≤t i) (guard : ∀ i,q i=0 → p i=0) :
    let P := ∑ i,t i*p i
    let Q := ∑ i,t i*q i
    P*(Real.log P-Real.log Q) ≤ ∑ i,t i*p i*(Real.log (p i)-Real.log (q i)) := by
  intro P Q
  have posP : 0 ≤ P := Finset.sum_nonneg fun i _ => mul_nonneg (ht i) (hp i)
  have posQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => mul_nonneg (ht i) (hq i)
  by_cases z : P=0
  · have null i : t i*p i=0 := le_antisymm ((Finset.single_le_sum (fun j _ => mul_nonneg (ht j) (hp j)) (Finset.mem_univ i)).trans_eq z) (mul_nonneg (ht i) (hp i))
    simp [z,null]
  have nq : Q ≠ 0 := by
    intro zz; apply z; apply Finset.sum_eq_zero; intro i _
    have null := le_antisymm ((Finset.single_le_sum (fun j _ => mul_nonneg (ht j) (hq j)) (Finset.mem_univ i)).trans_eq zz) (mul_nonneg (ht i) (hq i))
    rcases mul_eq_zero.mp null with e|e <;> simp [*,guard]
  have point i : p i*(Real.log P-Real.log Q) ≤ p i*(Real.log (p i)-Real.log (q i)) + (P/Q)*q i-p i := by
    by_cases pi0 : p i=0
    · simp [pi0,mul_nonneg (div_nonneg posP posQ) (hq i)]
    have qi0 : q i≠0 := fun e => pi0 (guard i e)
    have ratio : 0 < P/Q*(q i/p i) := mul_pos (div_pos (posP.lt_of_ne' z) (posQ.lt_of_ne' nq)) (div_pos ((hq i).lt_of_ne' qi0) ((hp i).lt_of_ne' pi0))
    have l := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ratio) (hp i)
    rw [Real.log_mul (div_ne_zero z nq) (div_ne_zero qi0 pi0),Real.log_div z nq,Real.log_div qi0 pi0] at l
    have cancel : p i*(P/Q*(q i/p i)-1)=(P/Q)*q i-p i := by field_simp
    rw [cancel] at l; linarith only [l]
  have corr i : t i*((P/Q)*q i)=(P/Q)*(t i*q i) := by ring
  calc
    _ = ∑ i,t i*(p i*(Real.log P-Real.log Q)) := by simp only [← mul_assoc,← Finset.sum_mul]; rfl
    _ ≤ ∑ i,t i*(p i*(Real.log (p i)-Real.log (q i))+(P/Q)*q i-p i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (point i) (ht i)
    _ = _ := by simp only [mul_sub,mul_add,corr,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
                change (∑ i,t i*(p i*Real.log (p i))) - (∑ i,t i*(p i*Real.log (q i))) + P/Q*Q-P=_
                rw [div_mul_cancel₀ _ nq,add_sub_cancel_right,← Finset.sum_sub_distrib]
                simp only [Finset.sum_sub_distrib,mul_assoc]

def dmat (p : I → ℝ) : Mat I := ProductEntropy.diagR p
theorem dmat_density (p : I → ℝ) (hp : ∀ i,0≤p i) (mass : ∑ i,p i=1) :
    IsDensityMatrix (dmat p) := by
  refine ⟨posSemidef_diagonal_iff.mpr (fun i => by exact_mod_cast hp i),?_⟩
  change (diagonal (fun i => (p i : ℂ))).trace=1
  rw [trace_diagonal,← Complex.ofReal_sum,mass,Complex.ofReal_one]
private theorem diag_cfc (p : I → ℝ) (h : (dmat p).IsHermitian) (f : ℝ → ℝ) :
    cfc f (dmat p)=dmat (f ∘ p) := by
  simpa [dmat] using ProductEntropy.spectral_calc (U:=1) h p (by simp) (by simp [dmat]) f

theorem classical_dpi (p q : I → ℝ) (hp : ∀ i,0≤p i) (hq : ∀ i,0≤q i)
    (mp : ∑ i,p i=1) (mq : ∑ i,q i=1) : BinaryDPI (dmat p) (dmat q) := by
  intro T hT
  have ha := dmat_density p hp mp
  have hb := dmat_density q hq mq
  by_cases ker : LinearMap.ker (dmat q).mulVecLin ≤ LinearMap.ker (dmat p).mulVecLin
  swap
  · simp [relativeBits,ha,hb,QuantumLoss.umegakiEntropy,if_neg ker,ENNReal.top_div_of_ne_top]
  have guard i (e : q i=0) : p i=0 := by
    have eq : (dmat q).mulVec (Pi.single i (1:ℂ))=0 := by simp [dmat,ProductEntropy.diagR,diagonal_mulVec_single,e]
    have zz : (dmat p).mulVec (Pi.single i (1:ℂ))=0 := ker (show Pi.single i 1 ∈ LinearMap.ker (dmat q).mulVecLin from eq)
    simpa [dmat,ProductEntropy.diagR,diagonal_mulVec_single] using congrFun zz i
  let t i := (T i i).re
  have ht i : 0 ≤ t i := (Complex.nonneg_iff.mp (hT.1.diag_nonneg (i:=i))).1
  have hc i : 0 ≤ 1-t i := by
    have H := (Complex.nonneg_iff.mp (hT.2.diag_nonneg (i:=i))).1
    simpa [t,Matrix.sub_apply] using H
  have prob (x : I → ℝ) : effectProb T (dmat x)=∑ i,t i*x i := by
    simp [effectProb,dmat,ProductEntropy.diagR,trace,Matrix.diag,mul_diagonal,Complex.re_sum,Complex.mul_re,t]
  let P := ∑ i,t i*p i
  let Q := ∑ i,t i*q i
  have cm (x : I → ℝ) (mx : ∑ i,x i=1) : (∑ i,(1-t i)*x i)=1-∑ i,t i*x i := by simp [sub_mul,Finset.sum_sub_distrib,mx]
  have support (s : I → ℝ) (nn : ∀ i,0 ≤ s i) (zero : (∑ i,s i*q i)=0) : (∑ i,s i*p i)=0 := by
    apply Finset.sum_eq_zero; intro i _
    have null := le_antisymm ((Finset.single_le_sum (fun j _ => mul_nonneg (nn j) (hq j)) (Finset.mem_univ i)).trans_eq zero) (mul_nonneg (nn i) (hq i))
    rcases mul_eq_zero.mp null with e|e <;> simp [*,guard]
  have good : ¬ ((Q=0 ∧ P≠0) ∨ (Q=1 ∧ P≠1)) := by
    rintro (⟨e,ne⟩|⟨e,ne⟩)
    · exact ne (support t ht e)
    · apply ne; have z := support (fun i => 1-t i) hc (by rw [cm q mq]; exact sub_eq_zero.mpr e.symm)
      rw [cm p mp] at z; exact (sub_eq_zero.mp z).symm
  have lo := outcome_logsum p q t hp hq ht guard
  have hi := outcome_logsum p q (fun i => 1-t i) hp hq hc guard
  dsimp only at lo hi
  rw [cm p mp,cm q mq] at hi
  have bound : binaryRaw P Q ≤ ∑ i,p i*(Real.log (p i)-Real.log (q i)) := by
    apply (add_le_add lo hi).trans_eq
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
  simp only [prob]
  change binaryBits P Q ≤ _
  rw [binaryBits,if_neg good]
  have d : Real.log 2 > 0 := Real.log_pos (by norm_num)
  simp only [relativeBits,ha,hb,and_self,dif_pos,QuantumLoss.umegakiEntropy,if_pos ker,
    diag_cfc p ha.1.1,diag_cfc q hb.1.1]
  rw [← ENNReal.ofReal_div_of_pos d]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_iff_of_pos_right d).mpr
  apply bound.trans_eq
  simp only [dmat,ProductEntropy.diagR,Matrix.trace_sub,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,
    Function.comp_apply,Complex.sub_re,Complex.re_sum,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => mul_sub _ _ _
end BinaryConverse
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
namespace BinaryConverse
variable {I : Type*} [Fintype I] [DecidableEq I]
def rotate (U A : Mat I) := U*A*Uᴴ
private theorem rotate_trace (U A : Mat I) (nu : Uᴴ*U=1) : (rotate U A).trace=A.trace := by
  rw [rotate,trace_mul_cycle,nu,one_mul]
private theorem rotate_state (U : Mat I) (nu : Uᴴ*U=1) {A : Mat I} (h : IsDensityMatrix A) :
    IsDensityMatrix (rotate U A) := ⟨h.1.mul_mul_conjTranspose_same U,(rotate_trace _ _ nu).trans h.2⟩
private theorem conjugate_support (U : Mat I) (nu : Uᴴ*U=1) {A B : Mat I}
    (h : LinearMap.ker (rotate U B).mulVecLin ≤ LinearMap.ker (rotate U A).mulVecLin) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  intro x hx
  have act (M : Mat I) : (rotate U M).mulVec (U.mulVec x)=U.mulVec (M.mulVec x) := by
    simp only [rotate,mulVec_mulVec,mul_assoc,nu,mul_one]
  have bz : (rotate U B).mulVec (U.mulVec x)=0 := by rw [act,show B.mulVec x=0 from hx,mulVec_zero]
  have az : (rotate U A).mulVec (U.mulVec x)=0 := h (show U.mulVec x ∈ LinearMap.ker (rotate U B).mulVecLin from bz)
  rw [act] at az
  simpa [mulVec_mulVec,← mul_assoc,nu] using congrArg (fun v => Uᴴ.mulVec v) az

theorem rotated_dpi (U : Mat I) (un : U*Uᴴ=1) (nu : Uᴴ*U=1) (p q : I → ℝ)
    (hp : ∀ i,0≤p i) (hq : ∀ i,0≤q i) (mp : ∑ i,p i=1) (mq : ∑ i,q i=1) :
    BinaryDPI (rotate U (dmat p)) (rotate U (dmat q)) := by
  intro T hT
  have ha := dmat_density p hp mp
  have hb := dmat_density q hq mq
  have ra := rotate_state U nu ha
  have rb := rotate_state U nu hb
  by_cases hs : LinearMap.ker (rotate U (dmat q)).mulVecLin ≤ LinearMap.ker (rotate U (dmat p)).mulVecLin
  swap
  · simp [relativeBits,ra,rb,QuantumLoss.umegakiEntropy,if_neg hs,ENNReal.top_div_of_ne_top]
  let E := Uᴴ*T*U
  have eff : IsEffect E := by
    refine ⟨hT.1.conjTranspose_mul_mul_same U,?_⟩
    simpa only [Matrix.mul_sub,Matrix.sub_mul,mul_one,nu,E] using hT.2.conjTranspose_mul_mul_same U
  have move (M : Mat I) : effectProb T (rotate U M)=effectProb E M := by
    unfold effectProb rotate E
    rw [← mul_assoc,trace_mul_comm _ Uᴴ]; simp only [mul_assoc]
  rw [move,move]
  apply (classical_dpi p q hp hq mp mq E eff).trans_eq
  have cf (x : I → ℝ) (h : IsDensityMatrix (dmat x)) (f : ℝ → ℝ) :
      cfc f (rotate U (dmat x))=rotate U (cfc f (dmat x)) := by
    have eig : rotate U (dmat x)*U=U*dmat x := by rw [rotate,mul_assoc,nu,mul_one]
    rw [ProductEntropy.spectral_calc (rotate_state U nu h).1.1 x un eig]
    have diag : cfc f (dmat x)=dmat (f ∘ x) := by
      simpa [dmat] using ProductEntropy.spectral_calc (U:=1) h.1.1 x (by simp) (by simp [dmat]) f
    rw [diag]; rfl
  have rm (A B : Mat I) : rotate U A*rotate U B=rotate U (A*B) := by simp only [rotate,mul_assoc]; rw [← mul_assoc Uᴴ U,nu,one_mul]
  simp only [relativeBits,ha,hb,ra,rb,and_self,dif_pos,QuantumLoss.umegakiEntropy,
    if_pos hs,if_pos (conjugate_support U nu hs),cf p ha,cf q hb,rm,trace_sub,rotate_trace _ _ nu]

private theorem copies_mul (A B : Mat I) (n : ℕ) : copies n A*copies n B=copies n (A*B) := by
  ext x y
  change (∑ z : Fin n → I, (∏ i,A (x i) (z i))*(∏ i,B (z i) (y i)))=∏ i,∑ j,A (x i) j*B j (y i)
  simp only [← Finset.prod_mul_distrib,Fintype.prod_sum]
private theorem copies_star (A : Mat I) (n : ℕ) : (copies n A)ᴴ=copies n Aᴴ := by
  ext x y; simp [copies,Matrix.conjTranspose_apply,star_prod]
private theorem copies_diag (p : I → ℝ) (n : ℕ) :
    copies n (dmat p)=dmat (fun x => ∏ i,p (x i)) := by
  ext x y
  by_cases h : x=y
  · subst y; simp [dmat,ProductEntropy.diagR,copies]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [show dmat (fun x : Fin n → I => ∏ i,p (x i)) x y=0 from diagonal_apply_ne _ h]
    apply Finset.prod_eq_zero (Finset.mem_univ i); exact diagonal_apply_ne _ hi
private theorem copies_one (n : ℕ) : copies n (1 : Mat I)=1 := by
  simpa [dmat,ProductEntropy.diagR] using copies_diag (fun _ : I => (1:ℝ)) n

/-- The full n-copy testing bound for a pair sharing a spectral basis. Tests may be collective. -/
theorem common_basis_copy_bound (U : Mat I) (un : U*Uᴴ=1) (nu : Uᴴ*U=1) (p q : I → ℝ)
    (hp : ∀ i,0≤p i) (hq : ∀ i,0≤q i) (mp : ∑ i,p i=1) (mq : ∑ i,q i=1)
    {n : ℕ} (hn : 0<n) {ε : ℝ} (he : ε<1) :
    let ρ := rotate U (dmat p)
    let σ := rotate U (dmat q)
    testingBits {copies n ρ} (copies n σ) ε / n ≤ (relativeBits ρ σ + (n:ℝ≥0∞)⁻¹)/ENNReal.ofReal (1-ε) := by
  intro ρ σ
  apply copy_bound (rotate_state U nu (dmat_density p hp mp)) (rotate_state U nu (dmat_density q hq mq)) hn _ he
  let V := copies n U
  have left : V*Vᴴ=1 := by unfold V; rw [copies_star,copies_mul,un,copies_one]
  have right : Vᴴ*V=1 := by unfold V; rw [copies_star,copies_mul,nu,copies_one]
  have conjug (x : I → ℝ) : copies n (rotate U (dmat x))=rotate V (dmat (fun y => ∏ i,x (y i))) := by
    unfold rotate V; rw [copies_star,← copies_diag,copies_mul,copies_mul]
  have mass (x : I → ℝ) (h : ∑ i,x i=1) : (∑ y : Fin n → I, ∏ i,x (y i))=1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (i : I) => x i)]; simp [h]
  change BinaryDPI (copies n (rotate U (dmat p))) (copies n (rotate U (dmat q)))
  rw [conjug,conjug]
  exact rotated_dpi V left right _ _ (fun _ => Finset.prod_nonneg fun i _ => hp _) (fun _ => Finset.prod_nonneg fun i _ => hq _) (mass p mp) (mass q mq)
end BinaryConverse
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
namespace BinaryConverse
variable {I : Type*} [Fintype I] [DecidableEq I]
private theorem shared_basis {A B : Mat I} (ha : IsDensityMatrix A) (hb : IsDensityMatrix B) (comm : Commute A B) :
    ∃ U : Mat I, U*Uᴴ=1 ∧ Uᴴ*U=1 ∧ ∃ p q : I → ℝ,
      (∀ i,0≤p i) ∧ (∀ i,0≤q i) ∧ (∑ i,p i=1) ∧ (∑ i,q i=1) ∧ A=rotate U (dmat p) ∧ B=rotate U (dmat q) := by
  classical
  have hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr ha.1.1
  have hB := Matrix.isSymmetric_toEuclideanLin_iff.mpr hb.1.1
  have com : Commute A.toEuclideanLin B.toEuclideanLin := by
    apply LinearMap.ext; intro x
    change WithLp.toLp 2 (A.mulVec (B.mulVec (WithLp.ofLp x))) = WithLp.toLp 2 (B.mulVec (A.mulVec (WithLp.ofLp x)))
    rw [mulVec_mulVec,mulVec_mulVec,comm.eq]
  let K := Module.End.Eigenvalues B.toEuclideanLin × Module.End.Eigenvalues A.toEuclideanLin
  let val (i : K) : ℂ × ℂ := (i.1.val,i.2.val)
  have inj : Function.Injective val := by rintro ⟨b,a⟩ ⟨d,c⟩ h; exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  let V (i : K) := Module.End.eigenspace A.toEuclideanLin (val i).2 ⊓ Module.End.eigenspace B.toEuclideanLin (val i).1
  have orth : OrthogonalFamily ℂ (fun i => V i) (fun i => (V i).subtypeₗᵢ) := (hA.orthogonalFamily_eigenspace_inf_eigenspace hB).comp inj
  have span : (⨆ i,V i)=⊤ := by
    apply top_unique
    rw [← hA.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute hB com]
    apply iSup_le; intro a; apply iSup_le; intro b
    by_cases l : Module.End.eigenspace A.toEuclideanLin a=⊥
    · simp [l]
    by_cases m : Module.End.eigenspace B.toEuclideanLin b=⊥
    · simp [m]
    exact le_iSup V (⟨⟨b,m⟩,⟨a,l⟩⟩ : K)
  have H : DirectSum.IsInternal V := orth.isInternal_iff.mpr (by rw [span]; exact Submodule.top_orthogonal_eq_bot)
  let dim := Fintype.card I
  have hd : Module.finrank ℂ (EuclideanSpace ℂ I)=dim := finrank_euclideanSpace
  let e := Fintype.equivFin I
  let base := (H.subordinateOrthonormalBasis hd orth).reindex e.symm
  let ix i := val (H.subordinateOrthonormalBasisIndex hd (e i) orth)
  have eig (i : I) : A.toEuclideanLin (base i)=(ix i).2 • base i ∧ B.toEuclideanLin (base i)=(ix i).1 • base i := by
    have h := H.subordinateOrthonormalBasis_subordinate hd (e i) orth
    simpa only [base,OrthonormalBasis.reindex_apply,Equiv.symm_symm,ix] using
      And.intro (Module.End.mem_eigenspace_iff.mp h.1) (Module.End.mem_eigenspace_iff.mp h.2)
  let U : Matrix.unitaryGroup I ℂ :=
    ⟨(EuclideanSpace.basisFun I ℂ).toBasis.toMatrix base.toBasis,(EuclideanSpace.basisFun I ℂ).toMatrix_orthonormalBasis_mem_unitary base⟩
  have un : U.val*U.valᴴ=1 := Unitary.coe_mul_star_self _
  have nu : U.valᴴ*U.val=1 := Unitary.coe_star_mul_self _
  have extract (M : Mat I) (hm : IsDensityMatrix M) (v : I → ℂ) (hv : ∀ i,M.toEuclideanLin (base i)=v i • base i) :
      ∃ p : I → ℝ, (∀ i,0≤p i) ∧ (∑ i,p i=1) ∧ M=rotate U.val (dmat p) := by
    have eq : M*U.val=U.val*diagonal v := by
      ext i j; rw [mul_diagonal,mul_comm]
      exact congrArg (fun w : EuclideanSpace ℂ I => w i) (hv j)
    have d : U.valᴴ*M*U.val=diagonal v := by rw [mul_assoc,eq,← mul_assoc,nu,one_mul]
    have pos := hm.1.conjTranspose_mul_mul_same U.val
    rw [d] at pos
    have nn := posSemidef_diagonal_iff.mp pos
    let p i := (v i).re
    have vd : diagonal v=dmat p := by
      congr 1
      exact funext (fun i => Complex.ext rfl ((Complex.nonneg_iff.mp (nn i)).2.symm))
    have sum : ∑ i,p i=1 := by
      have tr := congrArg (fun X : Mat I => X.trace.re) d
      rw [trace_mul_cycle,un,one_mul,hm.2,trace_diagonal,Complex.re_sum] at tr
      exact tr.symm
    refine ⟨p,fun i => (Complex.nonneg_iff.mp (nn i)).1,sum,?_⟩
    rw [rotate,← vd,← eq,mul_assoc,un,mul_one]
  obtain ⟨p,hp,mp,ep⟩ := extract A ha _ (fun i => (eig i).1)
  obtain ⟨q,hq,mq,eq⟩ := extract B hb _ (fun i => (eig i).2)
  exact ⟨U.val,un,nu,p,q,hp,hq,mp,mq,ep,eq⟩

theorem commuting_copy_converse {ρ σ : Mat I} (hr : IsDensityMatrix ρ) (hs : IsDensityMatrix σ)
    (comm : Commute ρ σ) {n : ℕ} (hn : 0<n) {ε : ℝ} (he : ε<1) :
    testingBits {copies n ρ} (copies n σ) ε / n ≤
      (relativeBits ρ σ + (n:ℝ≥0∞)⁻¹)/ENNReal.ofReal (1-ε) := by
  obtain ⟨U,un,nu,p,q,hp,hq,mp,mq,rfl,rfl⟩ := shared_basis hr hs comm
  exact common_basis_copy_bound U un nu p q hp hq mp mq hn he
end BinaryConverse
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60 Filter Topology
open scoped ENNReal
namespace BinaryConverse
open SteinGeometry
variable {a b : ℕ} {R : Set (Maps a b)} {N : Maps a b}
/-- For each probe one minimizing null channel has commuting outputs, or admits
binary measurement data processing on its repeated outputs. -/
def MinimizerTesting (r : ℕ) (R : Set (Maps a b)) (N : Maps a b) (k : ℕ) (c : Correlation) : Prop :=
  ∀ X : admissible r a k c, ∃ F ∈ R,
    (∀ G ∈ R, relativeBits (output r k F X.val) (output r k N X.val) ≤
      relativeBits (output r k G X.val) (output r k N X.val)) ∧
    (Commute (output r k F X.val) (output r k N X.val) ∨
     ∀ n : ℕ, 0<n → BinaryDPI (copies n (output r k F X.val)) (copies n (output r k N X.val)))

private theorem null_anti {I : Type*} [Fintype I] [DecidableEq I] {S T : Set (Mat I)}
    (h : S ⊆ T) (σ : Mat I) (ε : ℝ) : testingBits T σ ε ≤ testingBits S σ ε := by
  unfold testingBits
  apply iSup_le; intro t
  exact le_iSup_of_le ⟨t.val,t.property.1,fun ρ hρ => t.property.2 ρ (h hρ)⟩ le_rfl

set_option maxHeartbeats 350000 in
theorem minimizer_upper {r k : ℕ} {c : Correlation} (h : Setting R N) (hk : 0<k)
    (converse : MinimizerTesting r R N k c) (ε : ℝ) (hε : ε ∈ Set.Ioo (0:ℝ) 1) (m : ℕ) :
    blockRate r R N k (admissible r a k c) m ε ≤
      (finiteValue r R N k c + ((m+1:ℕ):ℝ≥0∞)⁻¹ / k) / ENNReal.ofReal (1-ε) := by
  unfold blockRate; rw [ENNReal.iSup_div]; apply iSup_le; intro X
  obtain ⟨F,hF,hmin,ht⟩ := converse X
  let ρ := output r k F X.val
  let σ := output r k N X.val
  have hr := ChannelOutputs.output_density r k F (h.2.2.2.2.2.1 F hF) X.val X.property.1
  have hs := ChannelOutputs.output_density r k N h.2.2.2.2.2.2.1 X.val X.property.1
  have atmin : relativeBits ρ σ / k ≤ finiteValue r R N k c := by
    let D (Y : admissible r a k c) (G : R) := relativeBits (output r k G.val Y.val) (output r k N Y.val)
    have lb : ∀ G : R, relativeBits ρ σ ≤ D X G := fun G => hmin G.val G.property
    have low : relativeBits ρ σ ≤ ⨅ G : R, D X G := le_iInf lb
    exact (ENNReal.div_le_div_right low (k:ℝ≥0∞)).trans
      (le_iSup (fun Y : admissible r a k c => (⨅ G : R, D Y G) / k) X)
  have single := null_anti (T:={Y | ∃ G ∈ R, Y = copies (m+1) (output r k G X.val)})
    (S:={copies (m+1) ρ}) (Set.singleton_subset_iff.mpr ⟨F,hF,rfl⟩) (copies (m+1) σ) ε
  have hn : ((m+1:ℕ):ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hkn : (k:ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Nat.cast_mul,div_eq_mul_inv,ENNReal.mul_inv (Or.inl hkn) (Or.inr hn),mul_comm ((k:ℝ≥0∞)⁻¹),← mul_assoc]
  apply (ENNReal.div_le_div_right ((ENNReal.div_le_div_right single _).trans
    (ht.elim (fun hc => commuting_copy_converse hr hs hc (Nat.succ_pos m) hε.2)
      (fun hd => copy_bound hr hs (Nat.succ_pos m) (hd (m+1) (Nat.succ_pos m)) hε.2))) _).trans
  rw [show ∀ x y z : ℝ≥0∞, x/y/z=x/z/y from fun x y z => by simp only [div_eq_mul_inv]; ac_rfl,ENNReal.add_div]
  exact ENNReal.div_le_div_right (add_le_add_left atmin _) _

theorem finiteLetter_of_minimizer {r k : ℕ} {c : Correlation} (h : Setting R N) (hk : 0<k)
    (direct : FixedProbeDirect r R N k c) (converse : MinimizerTesting r R N k c) :
    FiniteLetter r R N k c := by
  apply (finiteLetter_iff_stein h r k c).mpr
  let e := finiteValue r R N k c
  let g := blockRate r R N k (admissible r a k c)
  let f := nhdsWithin (0:ℝ) (Set.Ioo 0 1)
  letI : (nhdsWithin (0:ℝ) (Set.Ioo 0 1)).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0:ℝ)<1)]; infer_instance
  have hkn : (k:ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  have inner (ε : ℝ) (hε : ε ∈ Set.Ioo (0:ℝ) 1) :
      limsup (fun m => g m ε) atTop ≤ e / ENNReal.ofReal (1-ε) := by
    have hb := limsup_le_limsup (f:=atTop) (Eventually.of_forall (minimizer_upper (c:=c) h hk converse ε hε))
    apply hb.trans_eq
    apply Filter.Tendsto.limsup_eq
    have hz := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have hd := (ENNReal.continuous_div_const _ hkn).continuousAt.tendsto.comp hz
    have hn := (tendsto_const_nhds (x:=e)).add hd
    have he : ENNReal.ofReal (1-ε) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hε.2)
    simpa [Function.comp_def] using (ENNReal.continuous_div_const _ he).continuousAt.tendsto.comp hn
  have hden : Tendsto (fun ε : ℝ => ENNReal.ofReal (1-ε)) f (𝓝 1) := by
    have ht : Continuous (fun ε : ℝ => ENNReal.ofReal (1-ε)) := ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)
    simpa [ContinuousWithinAt,f] using ht.continuousWithinAt (s:=Set.Ioo (0:ℝ) 1) (x:=0)
  have topBound : limsup (fun ε => limsup (fun m => g m ε) atTop) f ≤ e := by
    apply (limsup_le_limsup (eventually_nhdsWithin_of_forall inner)).trans_eq
    apply Filter.Tendsto.limsup_eq
    simpa [f] using ENNReal.Tendsto.div (tendsto_const_nhds (x:=e)) (Or.inr one_ne_zero) hden (Or.inl ENNReal.one_ne_top)
  have botBound : e ≤ liminf (fun ε => liminf (fun m => g m ε) atTop) f := direct_lower direct
  have sandwich : ∀ᶠ ε in f, liminf (fun m => g m ε) atTop ≤ limsup (fun m => g m ε) atTop :=
    Eventually.of_forall fun _ => liminf_le_limsup
  exact ⟨tendsto_of_le_liminf_of_limsup_le botBound ((limsup_le_limsup sandwich).trans topBound),
    tendsto_of_le_liminf_of_limsup_le (botBound.trans (liminf_le_liminf sandwich)) topBound⟩
theorem product_stein_of_minimizer {a b : ℕ} (R : Set (Maps a b)) (N : Maps a b)
    (h : Setting R N) (k : ℕ) (hk : 0 < k)
    (direct : ∀ r ∈ ({1,a} : Set ℕ), FixedProbeDirect r R N k .product)
    (test : ∀ r ∈ ({1,a} : Set ℕ), MinimizerTesting r R N k .product) :
    ∀ r ∈ ({1, a} : Set ℕ),
      FiniteLetter r R N k .product ∧ blockExponent r R N k .product = productValue r R N k := by
  intro r hr
  have letter := finiteLetter_of_minimizer h hk (direct r hr) (test r hr)
  exact ⟨letter,letter.2.1.trans (ProductStein.product_value h (ProductEntropy.tensor_additivity r b k))⟩
end BinaryConverse
end


noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60 Filter Topology
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace CompositeDirect
open BinaryConverse
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem diag_calc (p : I → ℝ) (h : (dmat p).IsHermitian) (f : ℝ → ℝ) :
    cfc f (dmat p)=dmat (f ∘ p) := by
  simpa [dmat] using ProductEntropy.spectral_calc (U:=1) h p (by simp) (by simp [dmat]) f

theorem score_witness (p q : I → ℝ) (hp : ∀ i,0≤p i) (hq : ∀ i,0≤q i)
    (mp : ∑ i,p i=1) (mq : ∑ i,q i=1) {t : ℝ} (ht : 0≤t)
    (rate : ENNReal.ofReal (t / Real.log 2) < relativeBits (dmat p) (dmat q)) :
    ∃ f : I → ℝ, (∑ i,q i*Real.exp (f i)) ≤ 1 ∧ t < ∑ i,p i*f i := by
  classical
  by_cases guard : ∀ i,q i=0 → p i=0
  swap
  · push Not at guard; obtain ⟨i,qi,pi⟩ := guard
    let f j := if j=i then (t+1)/p i else 0
    refine ⟨f,?_,?_⟩
    · apply le_of_eq; apply Eq.trans _ mq; apply Finset.sum_congr rfl; intro j _
      by_cases h : j=i <;> simp [f,h,qi]
    · rw [Finset.sum_eq_single i]; simp [f,mul_div_cancel₀ _ pi]
      · intro j _ hj; simp [f,hj]
      · simp
  have ha := dmat_density _ hp mp
  have hb := dmat_density _ hq mq
  have ker : LinearMap.ker (dmat q).mulVecLin ≤ LinearMap.ker (dmat p).mulVecLin := by
    intro x hx
    change (diagonal (fun i => (p i : ℂ))).mulVec x=0
    change (diagonal (fun i => (q i : ℂ))).mulVec x=0 at hx
    funext i
    have eq := congrFun hx i
    simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply,ite_mul] at eq ⊢
    exact eq.imp (guard i) id
  let D := ∑ i,p i*(Real.log (p i)-Real.log (q i))
  have bits : relativeBits (dmat p) (dmat q)=ENNReal.ofReal (D/Real.log 2) := by
    simp only [relativeBits,ha,hb,and_self,dif_pos,QuantumLoss.umegakiEntropy,if_pos ker,
      diag_calc p ha.1.1,diag_calc q hb.1.1,ENNReal.ofReal_div_of_pos (Real.log_pos (by norm_num : (1:ℝ)<2))]
    congr 2
    simp only [D,dmat,ProductEntropy.diagR,Matrix.trace_sub,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,
      Function.comp_apply,Complex.sub_re,Complex.re_sum,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,← Finset.sum_sub_distrib,mul_sub]
  rw [bits] at rate
  have d := (div_lt_div_iff_of_pos_right (Real.log_pos (by norm_num : (1:ℝ)<2))).mp (ENNReal.ofReal_lt_ofReal_iff'.mp rate).1
  let a := Real.exp ((D-t)/2)-1
  have ap : 0<a := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  let u i := if p i=0 then a else p i/q i
  have up i : 0<u i := by
    by_cases h : p i=0
    · simpa [u,h] using ap
    · simpa [u,h] using div_pos ((hp i).lt_of_ne' h) ((hq i).lt_of_ne' (fun e => h (guard i e)))
  let f i := Real.log (u i)-Real.log (1+a)
  have b : 0<1+a := by linarith
  refine ⟨f,?_,?_⟩
  · have each i : q i*u i ≤ p i+a*q i := by
      by_cases h : p i=0
      · simp [u,h,mul_comm]
      · simp [u,h,mul_div_cancel₀ _ (fun e => h (guard i e)),mul_nonneg ap.le (hq i)]
    simp only [f,Real.exp_sub,Real.exp_log (up _),Real.exp_log b,mul_div_assoc',← Finset.sum_div]
    apply (div_le_one b).mpr
    simpa [Finset.sum_add_distrib,← Finset.mul_sum,mp,mq] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
  · have each i : p i*Real.log (u i)=p i*(Real.log (p i)-Real.log (q i)) := by
      by_cases h : p i=0
      · simp [h]
      · simp [u,h,Real.log_div h (fun e => h (guard i e))]
    simp only [f,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,mp,one_mul]
    have eq : (∑ i,p i*Real.log (u i))=D := Finset.sum_congr rfl fun i _ => each i
    rw [eq,show 1+a=Real.exp ((D-t)/2) by unfold a; ring,Real.log_exp]; linarith

theorem tilt {p f : I → ℝ} (mp : ∑ i,p i=1) {t : ℝ} (hm : t<∑ i,p i*f i) :
    ∃ s : ℝ, 0<s ∧ (∑ i,p i*Real.exp (s*(t-f i)))<1 := by
  let g s := ∑ i,p i*Real.exp (s*(t-f i))
  have dg : HasDerivAt g (∑ i,p i*(t-f i)) 0 := by
    apply HasDerivAt.fun_sum; intro i _
    simpa using ((((hasDerivAt_id (0:ℝ)).mul_const (t-f i)).exp).const_mul (p i))
  have neg : (∑ i,p i*(t-f i)) < 0 := by simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,mp,one_mul]; linarith
  have ep : ∀ᶠ s : ℝ in 𝓝[>] 0, 0<s := self_mem_nhdsWithin
  obtain ⟨s,pos,less⟩ := (ep.and (dg.tendsto_slope_zero_right.eventually_lt_const neg)).exists
  refine ⟨s,pos,?_⟩
  change s⁻¹*(g (0+s)-g 0)<0 at less
  have g0 : g 0=1 := by simpa [g] using mp
  rw [zero_add,g0] at less
  exact sub_neg.mp (neg_of_mul_neg_right less (inv_nonneg.mpr pos.le))
end CompositeDirect
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60 Filter Topology
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace CompositeDirect
open BinaryConverse
variable {I : Type*} [Fintype I] [DecidableEq I]
def wordMass (p : I → ℝ) {n : ℕ} (x : Fin n → I) : ℝ := ∏ i,p (x i)
def mean {n : ℕ} (f : I → ℝ) (x : Fin n → I) := ∑ i,f (x i)
private theorem factor_mgf (p f : I → ℝ) (n : ℕ) :
    (∑ x : Fin n → I,wordMass p x*Real.exp (mean f x))=(∑ i,p i*Real.exp (f i))^n := by
  simp only [wordMass,mean,Real.exp_sum,← Finset.prod_mul_distrib,← Fintype.prod_sum (fun (_ : Fin n) i => p i*Real.exp (f i)),Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem finite_test {J : Type*} (T : Finset J) (f : J → I → ℝ) (s : J → ℝ)
    (q : I → ℝ) (hq : ∀ i,0≤q i) (norm : ∀ j ∈ T,(∑ i,q i*Real.exp (f j i))≤1)
    (t : ℝ) (n : ℕ) :
    ∃ a : (Fin n → I) → ℝ, (∀ x,a x=0 ∨ a x=1) ∧
    (∑ x,wordMass q x*a x)≤T.card*Real.exp (-(n:ℝ)*t) ∧
    ∀ j ∈ T, 0<s j → ∀ p : I → ℝ, (∀ i,0≤p i) →
      (∑ x,wordMass p x*(1-a x))≤(∑ i,p i*Real.exp (s j*(t-f j i)))^n := by
  classical
  let a (x : Fin n → I) : ℝ := if ∃ j ∈ T, n*t ≤ mean (f j) x then 1 else 0
  refine ⟨a,fun x => by unfold a; split <;> simp,?_,?_⟩
  · have bound x : a x ≤ ∑ j ∈ T,Real.exp (mean (f j) x)*Real.exp (-(n:ℝ)*t) := by
      unfold a; split_ifs with h
      · obtain ⟨j,hj,ge⟩ := h
        exact (show 1 ≤ Real.exp (mean (f j) x)*Real.exp (-(n:ℝ)*t) by rw [← Real.exp_add]; apply Real.one_le_exp; linarith).trans
          (Finset.single_le_sum (f:=fun l => Real.exp (mean (f l) x)*Real.exp (-(n:ℝ)*t)) (fun l _ => by positivity) hj)
      · exact Finset.sum_nonneg fun _ _ => by positivity
    calc
      _ ≤ ∑ x : Fin n → I, wordMass q x * ∑ j ∈ T,Real.exp (mean (f j) x)*Real.exp (-(n:ℝ)*t) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (bound x) (Finset.prod_nonneg fun i _ => hq _)
      _ = ∑ j ∈ T,(∑ i,q i*Real.exp (f j i))^n*Real.exp (-(n:ℝ)*t) := by
        simp_rw [Finset.mul_sum,← mul_assoc]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul,factor_mgf]
      _ ≤ ∑ _j ∈ T,1*Real.exp (-(n:ℝ)*t) := by
        apply Finset.sum_le_sum; intro j hj; gcongr
        exact pow_le_one₀ (Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (Real.exp_pos _).le) (norm j hj)
      _ = _ := by simp
  · intro j hj pos p hp
    have per x : 1-a x ≤ Real.exp (mean (fun i => s j*(t-f j i)) x) := by
      unfold a; split_ifs with h
      · simp [le_of_lt (Real.exp_pos _)]
      · have lt : mean (f j) x < n*t := lt_of_not_ge fun ge => h ⟨j,hj,ge⟩
        rw [sub_zero,Real.one_le_exp_iff]; unfold mean
        simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        exact mul_nonneg pos.le (sub_nonneg.mpr lt.le)
    exact (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (per x) (Finset.prod_nonneg fun i _ => hp _)).trans_eq (factor_mgf p _ n)

theorem compact_test {X : Type*} [TopologicalSpace X] {S : Set X} (compact : IsCompact S)
    (p : X → I → ℝ) (cont : ∀ i,ContinuousOn (fun x => p x i) S)
    (hp : ∀ x ∈ S,∀ i,0≤p x i) (mp : ∀ x ∈ S,∑ i,p x i=1)
    (q : I → ℝ) (hq : ∀ i,0≤q i) (mq : ∑ i,q i=1) {t : ℝ} (ht : 0≤t)
    (rate : ∀ x ∈ S, ENNReal.ofReal (t/Real.log 2)<relativeBits (dmat (p x)) (dmat q)) :
    ∃ C : ℕ, ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, ∃ a : (Fin n → I) → ℝ,
      (∀ w,a w=0 ∨ a w=1) ∧ (∑ w,wordMass q w*a w)≤C*Real.exp (-(n:ℝ)*t) ∧
      ∀ x ∈ S,(∑ w,wordMass (p x) w*(1-a w))≤ε := by
  classical
  choose f norm good using fun x : S => score_witness (p x) q (hp _ x.property) hq (mp _ x.property) mq ht (rate _ x.property)
  choose s spos small using fun x : S => tilt (mp _ x.property) (good x)
  let m (x y : S) := ∑ i,p y i*Real.exp (s x*(t-f x i))
  let c (x : S) := (1+m x x)/2
  have mid (x : S) : m x x<c x ∧ c x<1 := by have z : m x x<1 := small x; unfold c; constructor <;> linarith
  let O (x : S) := {y : S | m x y<c x}
  have opened x : IsOpen (O x) := by
    apply isOpen_lt _ continuous_const; exact continuous_finsetSum _ fun i _ => ((cont i).restrict).mul continuous_const
  letI : CompactSpace S := isCompact_iff_compactSpace.mp compact
  obtain ⟨T,covers⟩ := isCompact_univ.elim_finite_subcover O opened (fun y _ => Set.mem_iUnion.mpr ⟨y,(mid y).1⟩)
  refine ⟨T.card,?_⟩; intro ε epos
  have ev : ∀ᶠ n : ℕ in atTop, ∀ x ∈ T,c x^n≤ε := by
    apply (Filter.eventually_all_finset T).mpr; intro x _
    have nn : 0 ≤ m x x := Finset.sum_nonneg fun i _ => mul_nonneg (hp _ x.property i) (Real.exp_pos _).le
    exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (nn.trans (mid x).1.le) (mid x).2).eventually_lt_const epos).mono fun _ h => h.le
  filter_upwards [ev] with n hn
  obtain ⟨a,bin,alt,null⟩ := finite_test T f s q hq (fun x _ => norm x) t n
  refine ⟨a,bin,alt,?_⟩; intro y hy
  obtain ⟨x,hx,mem⟩ := Set.mem_iUnion₂.mp (covers (Set.mem_univ (⟨y,hy⟩ : S)))
  have mc : m x ⟨y,hy⟩<c x := mem
  exact (null x hx (spos x) (p y) (hp y hy)).trans ((pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => mul_nonneg (hp y hy i) (Real.exp_pos _).le) mc.le n).trans (hn x hx))
end CompositeDirect
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60 Filter Topology
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace CompositeDirect
open BinaryConverse
variable {I : Type*} [Fintype I] [DecidableEq I]
def law (U A : Mat I) (i : I) := ((Uᴴ*A*U) i i).re
theorem law_nonneg (U : Mat I) {A : Mat I} (ha : IsDensityMatrix A) (i : I) : 0≤law U A i :=
  (Complex.nonneg_iff.mp ((ha.1.conjTranspose_mul_mul_same U).diag_nonneg (i:=i))).1
theorem law_mass {U A : Mat I} (un : U*Uᴴ=1) (ha : IsDensityMatrix A) : ∑ i,law U A i=1 := by
  unfold law; rw [← Complex.re_sum]
  change (Uᴴ*A*U).trace.re=1
  rw [trace_mul_cycle,un,one_mul,ha.2,Complex.one_re]
def measured (U A B : Mat I) := relativeBits (dmat (law U A)) (dmat (law U B))

private theorem copies_mul (A B : Mat I) (n : ℕ) : copies n A*copies n B=copies n (A*B) := by
  ext x y
  change (∑ z : Fin n → I, (∏ i,A (x i) (z i))*(∏ i,B (z i) (y i)))=∏ i,∑ j,A (x i) j*B j (y i)
  simp only [← Finset.prod_mul_distrib,Fintype.prod_sum]
private theorem copies_star (A : Mat I) (n : ℕ) : (copies n A)ᴴ=copies n Aᴴ := by
  ext x y; simp [copies,Matrix.conjTranspose_apply,star_prod]
private theorem copies_diag (p : I → ℝ) (n : ℕ) :
    copies n (dmat p)=dmat (fun x => ∏ i,p (x i)) := by
  ext x y
  by_cases h : x=y
  · subst y; simp [dmat,ProductEntropy.diagR,copies]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [show dmat (fun x : Fin n → I => ∏ i,p (x i)) x y=0 from diagonal_apply_ne _ h]
    apply Finset.prod_eq_zero (Finset.mem_univ i); exact diagonal_apply_ne _ hi
private theorem copies_one (n : ℕ) : copies n (1 : Mat I)=1 := by
  simpa [dmat,ProductEntropy.diagR] using copies_diag (fun _ : I => (1:ℝ)) n


private theorem law_copies (U A : Mat I) (ha : IsDensityMatrix A) (n : ℕ) (w : Fin n → I) :
    law (copies n U) (copies n A) w=wordMass (law U A) w := by
  unfold law; rw [copies_star,copies_mul,copies_mul]
  have diag i : (((Uᴴ*A*U) i i).re : ℂ)=(Uᴴ*A*U) i i :=
    Complex.conj_eq_iff_re.mp (congrArg (fun M : Mat I => M i i) (ha.1.conjTranspose_mul_mul_same U).1.eq)
  apply congrArg Complex.re (show (∏ i,(Uᴴ*A*U) (w i) (w i))=((∏ i,((Uᴴ*A*U) (w i) (w i)).re : ℝ):ℂ) from ?_)
  rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun i _ => (diag _).symm

private theorem diag_prob (U A : Mat I) (v : I → ℝ) :
    effectProb (rotate U (dmat v)) A=∑ i,law U A i*v i := by
  unfold effectProb rotate; rw [trace_mul_cycle,trace_mul_cycle]
  simp only [← mul_assoc,trace,Matrix.diag,dmat,ProductEntropy.diagR,mul_diagonal,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,law]

theorem measured_effect {U : Mat I} (un : U*Uᴴ=1) (n : ℕ) (a : (Fin n → I) → ℝ)
    (ha : ∀ x,a x=0 ∨ a x=1) :
    ∃ E : Mat (Fin n → I), IsEffect E ∧ ∀ A : Mat I, IsDensityMatrix A →
      effectProb E (copies n A) = ∑ w,wordMass (law U A) w*a w ∧
      effectProb (1-E) (copies n A) = ∑ w,wordMass (law U A) w*(1-a w) := by
  let V := copies n U
  have unit : V*Vᴴ=1 := by unfold V; rw [copies_star,copies_mul,un,copies_one]
  have pos (v : (Fin n → I) → ℝ) (hv : ∀ i,0≤v i) : (rotate V (dmat v)).PosSemidef :=
    (posSemidef_diagonal_iff.mpr (fun i => by exact_mod_cast hv i)).mul_mul_conjTranspose_same V
  have eq : 1-rotate V (dmat a)=rotate V (dmat (fun x => 1-a x)) := by
    have ee : dmat (fun x => 1-a x)=1-dmat a := by
      ext i j; by_cases h : i=j <;> simp [dmat,ProductEntropy.diagR,Matrix.diagonal_apply,Matrix.one_apply,h]
    rw [ee,rotate,rotate,Matrix.mul_sub,Matrix.sub_mul,mul_one,unit]
  refine ⟨rotate V (dmat a),⟨pos a (fun i => by rcases ha i with e|e <;> simp [e]),eq ▸ pos _ (fun i => by rcases ha i with e|e <;> simp [e])⟩,?_⟩
  intro A hA; rw [eq,diag_prob,diag_prob]; simp only [V,law_copies U A hA]
  exact ⟨True.intro,True.intro⟩
end CompositeDirect
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60 Filter Topology
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace CompositeDirect
open BinaryConverse
private theorem output_cont {a b : ℕ} (r k : ℕ) (X : Mat (Reg r a k)) :
    Continuous (fun F : Maps a b => output r k F X) := by
  apply continuous_matrix; intro i j
  unfold output idTensorSuperop piSuperop; simp only [Matrix.of_apply]
  apply continuous_finsetSum; intro u _
  apply continuous_finsetSum; intro v _
  apply continuous_const.mul; apply continuous_finsetProd; intro t _
  exact (continuous_apply_apply _ _).comp (continuous_id.clm_apply continuous_const)


private theorem absorb (C : ℕ) {u v : ℝ} (lt : u<v) :
    ∀ᶠ n : ℕ in atTop, C*Real.exp (-(n:ℝ)*v) ≤ Real.exp (-(n:ℝ)*u) := by
  have tend := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (u-v)).le (Real.exp_lt_one_iff.mpr (sub_neg.mpr lt))
  have h : Tendsto (fun n : ℕ => (C:ℝ)*Real.exp (u-v)^n) atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x:=(C:ℝ))).mul tend
  filter_upwards [h.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n hn
  have e : Real.exp (-(n:ℝ)*v) = Real.exp (u-v)^n*Real.exp (-(n:ℝ)*u) := by rw [← Real.exp_nat_mul,← Real.exp_add]; congr 1; ring
  rw [e,← mul_assoc]; simpa using mul_le_mul_of_nonneg_right hn.le (Real.exp_pos (-(n:ℝ)*u)).le

/-- A fixed measurement basis gives an achievable composite exponent even for noncommuting outputs. -/
theorem measured_direct {r a b k : ℕ} {R : Set (Maps a b)} {N : Maps a b}
    (h : Setting R N) (hk : 0<k) (X : Mat (Reg r a k)) (hX : IsDensityMatrix X)
    (U : Mat (Reg r b k)) (un : U*Uᴴ=1) :
    (⨅ F : R, measured U (output r k F.val X) (output r k N X))/(k:ℕ) ≤
      operational (blockRate r R N k {X}) := by
  classical
  let p (F : Maps a b) := law U (output r k F X)
  let q := law U (output r k N X)
  have hr F (hF : F∈R) := ChannelOutputs.output_density r k F (h.2.2.2.2.2.1 F hF) X hX
  have hs := ChannelOutputs.output_density r k N h.2.2.2.2.2.2.1 X hX
  have cont i : ContinuousOn (fun F => p F i) R := by
    have l : Continuous (fun A : Mat (Reg r b k) => law U A i) := by unfold law; fun_prop
    exact (l.comp (output_cont r k X)).continuousOn
  let d := ⨅ F : R, measured U (output r k F.val X) (output r k N X)
  have nz : (k:ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  apply (ENNReal.div_le_iff_le_mul (Or.inl nz) (Or.inl (ENNReal.natCast_ne_top k))).mpr
  apply ENNReal.le_of_forall_pos_nnreal_lt
  intro u hu hd
  obtain ⟨v,uv,vd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hd
  let L := Real.log 2
  have lpos : 0<L := Real.log_pos (by norm_num)
  have uv' : (u:ℝ)<v := by exact_mod_cast uv
  have rate F (hF : F ∈ R) : ENNReal.ofReal ((v:ℝ)*L/L)<relativeBits (dmat (p F)) (dmat q) := by
    rw [mul_div_cancel_right₀ _ lpos.ne',ENNReal.ofReal_coe_nnreal]
    exact vd.trans_le (iInf_le (fun F : R => measured U (output r k F.val X) (output r k N X)) ⟨F,hF⟩)
  obtain ⟨C,tests⟩ := compact_test (SteinGeometry.compact_null h) p cont (fun F hF => law_nonneg U (hr F hF))
    (fun F hF => law_mass un (hr F hF)) q (law_nonneg U hs) (law_mass un hs) (mul_nonneg v.coe_nonneg lpos.le) rate
  apply (ENNReal.div_le_iff_le_mul (Or.inl nz) (Or.inl (ENNReal.natCast_ne_top k))).mp
  unfold operational
  apply le_liminf_of_le (by isBoundedDefault); apply eventually_nhdsWithin_of_forall; intro ε hε
  apply le_liminf_of_le (by isBoundedDefault)
  have both := (tests ε hε.1).and (absorb C (mul_lt_mul_of_pos_right uv' lpos))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually both] with m hm
  obtain ⟨aa,bin,alt,null⟩ := hm.1
  obtain ⟨E,eff,prob⟩ := measured_effect un (m+1) aa bin
  unfold blockRate
  rw [Nat.cast_mul]
  have mens : ((m+1:ℕ):ℝ≥0∞)≠0 := by exact_mod_cast Nat.succ_ne_zero m
  apply (ENNReal.le_div_iff_mul_le (Or.inl (mul_ne_zero nz mens)) (Or.inl (ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top (m+1))))).mpr
  apply le_iSup_of_le (⟨X,Set.mem_singleton X⟩ : ({X} : Set (Mat (Reg r a k))))
  unfold testingBits
  refine le_iSup_of_le ⟨E,eff,by
    rintro _ ⟨F,hF,rfl⟩
    exact ((prob _ (hr F hF)).2).le.trans (null F hF)⟩ ?_
  · have alt' := ((prob _ hs).1).le.trans (alt.trans hm.2)
    split_ifs with zero
    · exact le_top
    · have pos : 0 < effectProb E (copies (m+1) (output r k N X)) :=
        lt_of_le_of_ne (BinaryConverse.prob_interval eff (copies_density _ hs)).1 (Ne.symm zero)
      have logb := Real.log_le_log pos alt'; rw [Real.log_exp] at logb
      rw [← mul_assoc,ENNReal.div_mul_cancel nz (by simp),← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul u.coe_nonneg]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.logb,le_neg,div_le_iff₀ lpos]
      dsimp [L] at logb; push_cast at *; linarith only [logb]
end CompositeDirect
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60 Filter Topology
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace CompositeDirect
open BinaryConverse SteinGeometry
variable {I : Type*} [Fintype I] [DecidableEq I]
private theorem rotate_trace (U A : Mat I) (nu : Uᴴ*U=1) : (rotate U A).trace=A.trace := by
  rw [rotate,trace_mul_cycle,nu,one_mul]
private theorem rotate_state (U : Mat I) (nu : Uᴴ*U=1) {A : Mat I} (h : IsDensityMatrix A) :
    IsDensityMatrix (rotate U A) := ⟨h.1.mul_mul_conjTranspose_same U,(rotate_trace _ _ nu).trans h.2⟩
private theorem conjugate_support (U : Mat I) (nu : Uᴴ*U=1) {A B : Mat I}
    (h : LinearMap.ker (rotate U B).mulVecLin ≤ LinearMap.ker (rotate U A).mulVecLin) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  intro x hx
  have act (M : Mat I) : (rotate U M).mulVec (U.mulVec x)=U.mulVec (M.mulVec x) := by
    simp only [rotate,mulVec_mulVec,mul_assoc,nu,mul_one]
  have bz : (rotate U B).mulVec (U.mulVec x)=0 := by rw [act,show B.mulVec x=0 from hx,mulVec_zero]
  have az : (rotate U A).mulVec (U.mulVec x)=0 := h (show U.mulVec x ∈ LinearMap.ker (rotate U B).mulVecLin from bz)
  rw [act] at az
  simpa [mulVec_mulVec,← mul_assoc,nu] using congrArg (fun v => Uᴴ.mulVec v) az


private theorem relative_basis (U : Mat I) (un : U*Uᴴ=1) (nu : Uᴴ*U=1) (p q : I → ℝ)
    (ha : IsDensityMatrix (dmat p)) (hb : IsDensityMatrix (dmat q)) :
    relativeBits (dmat p) (dmat q)=relativeBits (rotate U (dmat p)) (rotate U (dmat q)) := by
  have ra := rotate_state U nu ha
  have rb := rotate_state U nu hb
  have inv (M : Mat I) : rotate Uᴴ (rotate U M)=M := by
    simp only [rotate,conjTranspose_conjTranspose,mul_assoc]; rw [← mul_assoc Uᴴ U,nu,one_mul,mul_one]
  have guard : LinearMap.ker (dmat q).mulVecLin ≤ LinearMap.ker (dmat p).mulVecLin ↔
      LinearMap.ker (rotate U (dmat q)).mulVecLin ≤ LinearMap.ker (rotate U (dmat p)).mulVecLin := by
    refine ⟨fun h => ?_,conjugate_support U nu⟩
    apply conjugate_support Uᴴ (by simpa using un)
    simpa only [inv] using h
  by_cases hs : LinearMap.ker (rotate U (dmat q)).mulVecLin ≤ LinearMap.ker (rotate U (dmat p)).mulVecLin
  swap
  · simp [relativeBits,ha,hb,ra,rb,QuantumLoss.umegakiEntropy,if_neg hs,if_neg (fun z => hs (guard.mp z))]
  have cf (x : I → ℝ) (h : IsDensityMatrix (dmat x)) (f : ℝ → ℝ) :
      cfc f (rotate U (dmat x))=rotate U (cfc f (dmat x)) := by
    have eig : rotate U (dmat x)*U=U*dmat x := by rw [rotate,mul_assoc,nu,mul_one]
    rw [ProductEntropy.spectral_calc (rotate_state U nu h).1.1 x un eig]
    have diag : cfc f (dmat x)=dmat (f ∘ x) := by
      simpa [dmat] using ProductEntropy.spectral_calc (U:=1) h.1.1 x (by simp) (by simp [dmat]) f
    rw [diag]; rfl
  have rm (A B : Mat I) : rotate U A*rotate U B=rotate U (A*B) := by simp only [rotate,mul_assoc]; rw [← mul_assoc Uᴴ U,nu,one_mul]
  simp only [relativeBits,ha,hb,ra,rb,and_self,dif_pos,QuantumLoss.umegakiEntropy,
    if_pos hs,if_pos (conjugate_support U nu hs),cf p ha,cf q hb,rm,trace_sub,rotate_trace _ _ nu]


/-- The basis may depend on the probe. It must diagonalize the alternative and
every null output for that probe. -/
def CommonOutputBasis {a b} (r : ℕ) (R : Set (Maps a b)) (N : Maps a b)
    (k : ℕ) (c : Correlation) : Prop :=
  ∀ X : admissible r a k c, ∃ U : Mat (Reg r b k), U*Uᴴ=1 ∧ Uᴴ*U=1 ∧
    (output r k N X.val=rotate U (dmat (law U (output r k N X.val)))) ∧
    ∀ F ∈ R,output r k F X.val=rotate U (dmat (law U (output r k F X.val)))

theorem common_basis_stein {a b r k : ℕ} {R : Set (Maps a b)} {N : Maps a b} {c : Correlation}
    (h : Setting R N) (hk : 0<k) (basis : CommonOutputBasis r R N k c) : FiniteLetter r R N k c := by
  apply BinaryConverse.finiteLetter_of_minimizer h hk
  · intro X; obtain ⟨U,un,nu,eqN,eqF⟩ := basis X
    apply le_trans _ (measured_direct h hk X.val X.property.1 U un)
    apply ENNReal.div_le_div_right; apply le_iInf; intro F
    apply (iInf_le (fun G : R => relativeBits (output r k G.val X.val) (output r k N X.val)) F).trans_eq
    have hr := ChannelOutputs.output_density r k F.val (h.2.2.2.2.2.1 _ F.property) X.val X.property.1
    have hs := ChannelOutputs.output_density r k N h.2.2.2.2.2.2.1 X.val X.property.1
    exact (congrArg₂ relativeBits (eqF _ F.property) eqN).trans
      (relative_basis U un nu _ _ (dmat_density _ (law_nonneg U hr) (law_mass un hr))
        (dmat_density _ (law_nonneg U hs) (law_mass un hs))).symm
  · intro X; obtain ⟨U,un,nu,eqN,eqF⟩ := basis X
    obtain ⟨F,hF,least⟩ := minimum_attained h r k c X.val X.property
    refine ⟨F,hF,least,Or.inl ?_⟩
    let P := dmat (law U (output r k F X.val))
    let Q := dmat (law U (output r k N X.val))
    have cm : P*Q=Q*P := by simp only [P,Q,dmat,ProductEntropy.diagR,diagonal_mul_diagonal,mul_comm]
    have rm (A B : Mat (Reg r b k)) : rotate U A*rotate U B=rotate U (A*B) := by simp only [rotate,mul_assoc]; rw [← mul_assoc Uᴴ U,nu,one_mul]
    have calcCommute : Commute (rotate U P) (rotate U Q) := by change _ * _ = _ * _; rw [rm,rm,cm]
    exact (congrArg₂ (fun A B : Mat (Reg r b k) => Commute A B) (eqF F hF) eqN).mpr calcCommute

theorem product_stein_of_common_output_basis {a b : ℕ} (R : Set (Maps a b)) (N : Maps a b)
    (h : Setting R N) (k : ℕ) (hk : 0 < k)
    (basis : ∀ r ∈ ({1,a} : Set ℕ), CommonOutputBasis r R N k .product) :
    ∀ r ∈ ({1, a} : Set ℕ),
      FiniteLetter r R N k .product ∧ blockExponent r R N k .product = productValue r R N k := by
  intro r hr
  have letter := common_basis_stein h hk (basis r hr)
  exact ⟨letter,letter.2.1.trans (ProductStein.product_value h (ProductEntropy.tensor_additivity r b k))⟩

theorem biid_stein_of_common_output_basis {a b : ℕ} (R : Set (Maps a b)) (N : Maps a b)
    (h : Setting R N) (k : ℕ) (hk : 0 < k)
    (ref : CommonOutputBasis a R N k .unrestricted)
    (plain : CommonOutputBasis 1 R N k .unrestricted) :
    FiniteLetter a R N k .unrestricted ∧ FiniteLetter 1 R N k .unrestricted := 
  ⟨common_basis_stein h hk ref,common_basis_stein h hk plain⟩

theorem iid_stein_of_common_output_basis {a b : ℕ} (R : Set (Maps a b)) (N : Maps a b) (h : Setting R N)
    (ref : CommonOutputBasis a R N 1 .unrestricted)
    (plain : CommonOutputBasis 1 R N 1 .unrestricted) :
    FiniteLetter a R N 1 .unrestricted ∧ FiniteLetter 1 R N 1 .unrestricted := 
  ⟨common_basis_stein h Nat.zero_lt_one ref,common_basis_stein h Nat.zero_lt_one plain⟩
end CompositeDirect
end


noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
namespace QuantumUnion
variable {I : Type*} [Fintype I] [DecidableEq I]
def soft (t : ℝ) (A : Mat I) : Mat I := 1-Ring.inverse (1+t • A)
private def g (t x : ℝ) := 1-(1+t*x)⁻¹
private theorem cont {A : Mat I} (ha : 0 ≤ A) {t : ℝ} (ht : 0≤t) :
    ContinuousOn (g t) (spectrum ℝ A) := by
  apply continuousOn_const.sub
  apply ContinuousOn.inv₀ (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  intro x hx
  have h := mul_nonneg ht (spectrum_nonneg_of_nonneg ha hx)
  exact (by linarith : (1:ℝ)+t*x≠0)
private theorem calc_soft {A : Mat I} (ha : 0 ≤ A) {t : ℝ} (ht : 0≤t) :
    cfc (g t) A=soft t A := by
  have herm : IsSelfAdjoint A := (Matrix.nonneg_iff_posSemidef.mp ha).1
  have nz x (hx : x ∈ spectrum ℝ A) : 1+t*x≠0 := by have h := mul_nonneg ht (spectrum_nonneg_of_nonneg ha hx); linarith
  have hc : ContinuousOn (fun x : ℝ => 1+t*x) (spectrum ℝ A) := by fun_prop
  unfold g soft
  rw [cfc_sub (fun _ : ℝ => (1:ℝ)) (fun x : ℝ => (1+t*x)⁻¹) A continuousOn_const (hc.inv₀ nz),cfc_const_one ℝ A herm,cfc_inv _ A nz hc herm,cfc_add A (fun _ : ℝ => (1:ℝ)) (fun x : ℝ => t*x),
    cfc_const_one ℝ A herm]
  rw [show cfc (fun x : ℝ => t*x) A=t • A from cfc_smul_id (R:=ℝ) t A herm]

private theorem bounds {A : Mat I} (ha : 0 ≤ A) {t : ℝ} (ht : 0≤t) :
    IsEffect (soft t A) ∧ soft t A ≤ t • A := by
  have herm : IsSelfAdjoint A := (Matrix.nonneg_iff_posSemidef.mp ha).1
  have eq := calc_soft ha ht
  have scalar x (hx : x ∈ spectrum ℝ A) : 0 ≤ g t x ∧ g t x ≤ 1 ∧ g t x ≤ t*x := by
    have nn := mul_nonneg ht (spectrum_nonneg_of_nonneg ha hx)
    have pos : 0<1+t*x := by linarith
    unfold g
    constructor
    · rw [sub_nonneg,inv_le_one₀ pos]; linarith
    constructor
    · linarith [inv_nonneg.mpr pos.le]
    · field_simp
      nlinarith [sq_nonneg (t*x)]
  have lo := (cfc_nonneg_iff (g t) A (cont ha ht) herm).mpr (fun x hx => (scalar x hx).1)
  have hi := (cfc_le_iff (g t) (fun _ => (1:ℝ)) A (cont ha ht) continuousOn_const herm).mpr (fun x hx => (scalar x hx).2.1)
  have up := (cfc_le_iff (g t) (fun x => t*x) A (cont ha ht) (by fun_prop) herm).mpr (fun x hx => (scalar x hx).2.2)
  rw [eq,cfc_const_one ℝ A herm] at hi
  rw [eq] at lo up
  exact ⟨⟨Matrix.nonneg_iff_posSemidef.mp lo,Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hi)⟩,
    up.trans_eq (cfc_smul_id (R:=ℝ) t A herm)⟩

private theorem lower {E : Mat I} (he : IsEffect E) {t : ℝ} (ht : 0≤t) :
    (t/(1+t)) • E ≤ soft t E := by
  have herm : IsSelfAdjoint E := he.1.1
  have cap : cfc (fun x : ℝ => x) E ≤ cfc (fun _ : ℝ => (1:ℝ)) E := by
    rw [cfc_id' ℝ E herm,cfc_const_one ℝ E herm]; exact sub_nonneg.mp he.2.nonneg
  have bound := (cfc_le_iff _ _ E (by fun_prop) continuousOn_const herm).mp cap
  rw [← calc_soft he.1.nonneg ht,← cfc_smul_id (R:=ℝ) (t/(1+t)) E herm]
  apply (cfc_le_iff _ _ E (by fun_prop) (cont he.1.nonneg ht) herm).mpr
  intro x hx
  have nx := spectrum_nonneg_of_nonneg he.1.nonneg hx
  have lx : x≤1 := bound x hx
  change t/(1+t)*x ≤ 1-(1+t*x)⁻¹
  have p : 0<1+t*x := by nlinarith [mul_nonneg ht nx]
  have q : 0<1+t := by linarith
  field_simp
  nlinarith [mul_nonneg (sq_nonneg t) (mul_nonneg nx (sub_nonneg.mpr lx))]

theorem union_effect {J : Type*} (T : Finset J) (E : J → Mat I)
    (hE : ∀ j ∈ T,IsEffect (E j)) {t : ℝ} (ht : 0≤t) :
    ∃ G : Mat I, IsEffect G ∧ G ≤ t • (∑ j ∈ T,E j) ∧ ∀ j ∈ T, (t/(1+t)) • E j ≤ G := by
  let A := ∑ j ∈ T,E j
  have pos : 0 ≤ A := Finset.sum_nonneg fun j hj => (hE j hj).1.nonneg
  refine ⟨soft t A,(bounds pos ht).1,(bounds pos ht).2,?_⟩
  intro j hj; apply (lower (hE j hj) ht).trans; unfold soft; apply sub_le_sub_left
  apply CStarAlgebra.ringInverse_le_ringInverse
  · exact add_le_add_right (smul_le_smul_of_nonneg_left (Finset.single_le_sum (fun i hi => (hE i hi).1.nonneg) hj) ht) _
  · exact (show IsStrictlyPositive (1:Mat I) from by cfc_tac).add_nonneg (smul_nonneg ht (hE j hj).1.nonneg)
end QuantumUnion
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60 Filter Topology
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace QuantumUnion
open BinaryConverse CompositeDirect
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem prob_mono {A B ρ : Mat I} (h : A≤B) (hr : IsDensityMatrix ρ) :
    effectProb A ρ ≤ effectProb B ρ := by
  have hn : 0 ≤ effectProb (B-A) ρ := by
    unfold effectProb
    obtain ⟨X,hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr h)
    rw [hX,Matrix.mul_assoc,trace_mul_comm]
    exact (Complex.nonneg_iff.mp (hr.1.mul_mul_conjTranspose_same X).trace_nonneg).1
  simpa [effectProb,Matrix.sub_mul,trace_sub] using hn
private theorem prob_scale (s : ℝ) (A ρ : Mat I) :
    effectProb (s • A) ρ = s*effectProb A ρ := by
  simp [effectProb,Matrix.smul_mul]
private theorem prob_adds {J : Type*} (T : Finset J) (A : J → Mat I) (ρ : Mat I) :
    effectProb (∑ j ∈ T,A j) ρ = ∑ j ∈ T,effectProb (A j) ρ := by
  simp [effectProb,Matrix.sum_mul,trace_sum,Complex.re_sum]
private theorem compl (A : Mat I) {ρ : Mat I} (hr : IsDensityMatrix ρ) :
    effectProb (1-A) ρ = 1-effectProb A ρ := by simp [effectProb,Matrix.sub_mul,trace_sub,hr.2]

theorem varying_test {X : Type*} [TopologicalSpace X] {S : Set X} (compact : IsCompact S)
    (ρ : X → Mat I) (cont : ContinuousOn ρ S) (hr : ∀ x ∈ S, IsDensityMatrix (ρ x))
    (σ : Mat I) (hs : IsDensityMatrix σ) (U : S → Mat I) (un : ∀ x, U x*(U x)ᴴ=1)
    {t : ℝ} (ht : 0≤t) (rate : ∀ x : S, ENNReal.ofReal (t/Real.log 2) < measured (U x) (ρ x) σ)
    (ε : ℝ) (epos : 0<ε) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ E : Mat (Fin n → I), IsEffect E ∧
      effectProb E (copies n σ) ≤ C*Real.exp (-(n:ℝ)*t) ∧
      ∀ y ∈ S,effectProb (1-E) (copies n (ρ y))≤ε := by
  classical
  let p (x y : S) := law (U x) (ρ y)
  let q (x : S) := law (U x) σ
  have hp x y i : 0≤p x y i := law_nonneg _ (hr _ y.property) _
  have mp x y : ∑ i,p x y i=1 := law_mass (un x) (hr _ y.property)
  have hq x i : 0≤q x i := law_nonneg _ hs _
  choose f norm good using fun x : S => score_witness (p x x) (q x) (hp x x) (hq x) (mp x x) (law_mass (un x) hs) ht (rate x)
  choose s spos small using fun x : S => tilt (mp x x) (good x)
  let m (x y : S) := ∑ i,p x y i*Real.exp (s x*(t-f x i))
  let c (x : S) := (1+m x x)/2
  have mid (x : S) : m x x<c x ∧ c x<1 := by have z : m x x<1 := small x; unfold c; constructor <;> linarith
  have nn x y : 0 ≤ m x y := Finset.sum_nonneg fun i _ => mul_nonneg (hp x y i) (Real.exp_pos _).le
  let O (x : S) := {y : S | m x y<c x}
  have opened x : IsOpen (O x) := by
    apply isOpen_lt _ continuous_const; apply continuous_finsetSum; intro i _
    have l : Continuous (fun A : Mat I => law (U x) A i) := by unfold law; fun_prop
    exact (l.comp cont.restrict).mul continuous_const
  letI : CompactSpace S := isCompact_iff_compactSpace.mp compact
  obtain ⟨T,covers⟩ := isCompact_univ.elim_finite_subcover O opened (fun y _ => Set.mem_iUnion.mpr ⟨y,(mid y).1⟩)
  let z := 2/ε
  have zp : 0<z := by dsimp [z]; positivity
  have ev : ∀ᶠ n : ℕ in atTop, ∀ x ∈ T,c x^n≤ε/2 := by
    apply (Filter.eventually_all_finset T).mpr; intro x _
    exact ((tendsto_pow_atTop_nhds_zero_of_lt_one ((nn x x).trans (mid x).1.le) (mid x).2).eventually_lt_const (half_pos epos)).mono fun _ h => h.le
  refine ⟨z*T.card,?_⟩
  filter_upwards [ev] with n hn
  have one_test (x : S) : ∃ E : Mat (Fin n → I), IsEffect E ∧
      effectProb E (copies n σ) ≤ Real.exp (-(n:ℝ)*t) ∧
      ∀ y : S,effectProb (1-E) (copies n (ρ y)) ≤ m x y^n := by
    obtain ⟨a,bin,alt,null⟩ := finite_test ({x} : Finset S) f s (q x) (hq x)
      (by intro j hj; simpa only [Finset.mem_singleton.mp hj] using norm x) t n
    obtain ⟨E,eff,prob⟩ := measured_effect (un x) n a bin
    refine ⟨E,eff,((prob _ hs).1).le.trans (by simpa using alt),fun y => ?_⟩
    exact ((prob _ (hr _ y.property)).2).le.trans (null x (Finset.mem_singleton_self _) (spos x) _ (hp x y))
  choose E eff alt null using one_test
  obtain ⟨G,hG,upper,lower⟩ := union_effect T E (fun x _ => eff x) zp.le
  refine ⟨G,hG,?_,?_⟩
  · have up := prob_mono upper (copies_density n hs)
    rw [prob_scale,prob_adds] at up
    apply up.trans; rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ zp.le
    exact (Finset.sum_le_sum (fun x (_ : x∈T) => alt x)).trans_eq (by simp)
  · intro y hy
    let w : S := ⟨y,hy⟩
    obtain ⟨x,hx,mem⟩ := Set.mem_iUnion₂.mp (covers (Set.mem_univ w))
    have mc : m x w<c x := mem
    have fail := (null x w).trans ((pow_le_pow_left₀ (nn x w) mc.le n).trans (hn x hx))
    have hd := copies_density n (hr y hy)
    change effectProb (1-E x) (copies n (ρ y))≤ε/2 at fail
    rw [compl _ hd] at fail ⊢
    have lo := prob_mono (lower x hx) hd
    rw [prob_scale] at lo
    have cap := (prob_interval (eff x) hd).2
    have cost : 1/(1+z)≤ε/2 := by
      apply (div_le_iff₀ (by linarith : 0<1+z)).mpr
      dsimp [z]; field_simp; nlinarith
    have loss : effectProb (E x) (copies n (ρ y)) / (1+z) ≤ 1/(1+z) :=
      div_le_div_of_nonneg_right cap (by linarith)
    have alg (v : ℝ) : z/(1+z)*v = v-v/(1+z) := by field_simp [show 1+z≠0 by linarith]; ring
    rw [alg] at lo; linarith
end QuantumUnion
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60 Filter Topology
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace QuantumUnion
open BinaryConverse CompositeDirect
private theorem absorb (C : ℝ) {u v : ℝ} (lt : u<v) :
    ∀ᶠ n : ℕ in atTop, C*Real.exp (-(n:ℝ)*v) ≤ Real.exp (-(n:ℝ)*u) := by
  have tend := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (u-v)).le (Real.exp_lt_one_iff.mpr (sub_neg.mpr lt))
  have h : Tendsto (fun n : ℕ => C*Real.exp (u-v)^n) atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x:=C)).mul tend
  filter_upwards [h.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n hn
  have e : Real.exp (-(n:ℝ)*v) = Real.exp (u-v)^n*Real.exp (-(n:ℝ)*u) := by rw [← Real.exp_nat_mul,← Real.exp_add]; congr 1; ring
  rw [e,← mul_assoc]; simpa using mul_le_mul_of_nonneg_right hn.le (Real.exp_pos (-(n:ℝ)*u)).le

abbrev BasisMatrix (I : Type*) [Fintype I] [DecidableEq I] :=
  {U : Mat I // U*Uᴴ=1 ∧ Uᴴ*U=1}

def bestMeasured {I : Type*} [Fintype I] [DecidableEq I] (A B : Mat I) : ℝ≥0∞ :=
  ⨆ V : BasisMatrix I, measured V.val A B

/-- The measurement basis in the lower bound may be optimized for each null output. -/
theorem adaptive_direct {r a b k : ℕ} {R : Set (Maps a b)} {N : Maps a b}
    (h : Setting R N) (hk : 0<k) (X : Mat (Reg r a k)) (hX : IsDensityMatrix X) :
    (⨅ F : R, bestMeasured (output r k F.val X) (output r k N X))/(k:ℕ) ≤
      operational (blockRate r R N k {X}) := by
  classical
  have hr F (hF : F∈R) := ChannelOutputs.output_density r k F (h.2.2.2.2.2.1 F hF) X hX
  have hs := ChannelOutputs.output_density r k N h.2.2.2.2.2.2.1 X hX
  have nz : (k:ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  apply (ENNReal.div_le_iff_le_mul (Or.inl nz) (Or.inl (ENNReal.natCast_ne_top k))).mpr
  apply ENNReal.le_of_forall_pos_nnreal_lt
  intro u hu hd
  obtain ⟨v,uv,vd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hd
  let L := Real.log 2
  have lpos : 0<L := Real.log_pos (by norm_num)
  have uv' : (u:ℝ)<v := by exact_mod_cast uv
  have choiceF (F : R) : ∃ V : BasisMatrix (Reg r b k),
      ENNReal.ofReal ((v:ℝ)*L/L) < measured V.val (output r k F.val X) (output r k N X) := by
    rw [mul_div_cancel_right₀ _ lpos.ne',ENNReal.ofReal_coe_nnreal]
    exact lt_iSup_iff.mp (vd.trans_le (iInf_le (fun F : R => bestMeasured (output r k F.val X) (output r k N X)) F))
  choose V rate using choiceF
  apply (ENNReal.div_le_iff_le_mul (Or.inl nz) (Or.inl (ENNReal.natCast_ne_top k))).mp
  unfold operational
  apply le_liminf_of_le (by isBoundedDefault); apply eventually_nhdsWithin_of_forall; intro ε hε
  apply le_liminf_of_le (by isBoundedDefault)
  obtain ⟨C,tests⟩ := varying_test (SteinGeometry.compact_null h) (fun F => output r k F X)
    (CompositeDirect.output_cont r k X).continuousOn hr _ hs (fun F => (V F).val) (fun F => (V F).property.1)
    (mul_nonneg v.coe_nonneg lpos.le) rate ε hε.1
  have both := tests.and (QuantumUnion.absorb C (mul_lt_mul_of_pos_right uv' lpos))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually both] with m hm
  obtain ⟨E,eff,alt,null⟩ := hm.1
  unfold blockRate
  rw [Nat.cast_mul]
  have mens : ((m+1:ℕ):ℝ≥0∞)≠0 := by exact_mod_cast Nat.succ_ne_zero m
  apply (ENNReal.le_div_iff_mul_le (Or.inl (mul_ne_zero nz mens)) (Or.inl (ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top (m+1))))).mpr
  apply le_iSup_of_le (⟨X,Set.mem_singleton X⟩ : ({X} : Set (Mat (Reg r a k))))
  unfold testingBits
  refine le_iSup_of_le ⟨E,eff,by
    rintro _ ⟨F,hF,rfl⟩
    exact null F hF⟩ ?_
  · have alt' := alt.trans hm.2
    split_ifs with zero
    · exact le_top
    · have pos : 0 < effectProb E (copies (m+1) (output r k N X)) :=
        lt_of_le_of_ne (BinaryConverse.prob_interval eff (copies_density _ hs)).1 (Ne.symm zero)
      have logb := Real.log_le_log pos alt'; rw [Real.log_exp] at logb
      rw [← mul_assoc,ENNReal.div_mul_cancel nz (by simp),← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul u.coe_nonneg]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.logb,le_neg,div_le_iff₀ lpos]
      dsimp [L] at logb; push_cast at *; linarith only [logb]
end QuantumUnion
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60 Filter Topology
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace QuantumUnion
open BinaryConverse SteinGeometry CompositeDirect
variable {I : Type*} [Fintype I] [DecidableEq I]
theorem relative_le_best_of_commute {A B : Mat I} (ha : IsDensityMatrix A)
    (hb : IsDensityMatrix B) (comm : Commute A B) : relativeBits A B ≤ bestMeasured A B := by
  obtain ⟨U,un,nu,p,q,hp,hq,mp,mq,rfl,rfl⟩ := BinaryConverse.shared_basis ha hb comm
  refine le_trans ?_ (le_iSup (fun V : BasisMatrix I => measured V.val (rotate U (dmat p)) (rotate U (dmat q))) ⟨U,un,nu⟩)
  have diag (v : I → ℝ) : law U (rotate U (dmat v))=v := by
    funext i; unfold law rotate
    rw [← mul_assoc Uᴴ,← mul_assoc Uᴴ U,nu,one_mul,mul_assoc,nu,mul_one]
    simp [dmat,ProductEntropy.diagR]
  simp only [measured,diag]
  exact (CompositeDirect.relative_basis U un nu p q (dmat_density p hp mp) (dmat_density q hq mq)).symm.le

def CommutingOutputs {a b} (r : ℕ) (R : Set (Maps a b)) (N : Maps a b)
    (k : ℕ) (c : Correlation) : Prop :=
  ∀ X : admissible r a k c, ∀ F ∈ R, Commute (output r k F X.val) (output r k N X.val)

theorem commuting_outputs_stein {a b r k : ℕ} {R : Set (Maps a b)} {N : Maps a b} {c : Correlation}
    (h : Setting R N) (hk : 0<k) (comm : CommutingOutputs r R N k c) : FiniteLetter r R N k c := by
  apply BinaryConverse.finiteLetter_of_minimizer h hk
  · intro X; apply le_trans _ (adaptive_direct h hk X.val X.property.1)
    apply ENNReal.div_le_div_right; apply le_iInf; intro F
    apply (iInf_le (fun G : R => relativeBits (output r k G.val X.val) (output r k N X.val)) F).trans
    exact relative_le_best_of_commute
      (ChannelOutputs.output_density r k F.val (h.2.2.2.2.2.1 _ F.property) X.val X.property.1)
      (ChannelOutputs.output_density r k N h.2.2.2.2.2.2.1 X.val X.property.1) (comm X _ F.property)
  · intro X; obtain ⟨F,hF,least⟩ := minimum_attained h r k c X.val X.property
    exact ⟨F,hF,least,Or.inl (comm X F hF)⟩

theorem product_stein_of_commuting_outputs {a b : ℕ} (R : Set (Maps a b)) (N : Maps a b)
    (h : Setting R N) (k : ℕ) (hk : 0 < k)
    (basis : ∀ r ∈ ({1,a} : Set ℕ), CommutingOutputs r R N k .product) :
    ∀ r ∈ ({1, a} : Set ℕ),
      FiniteLetter r R N k .product ∧ blockExponent r R N k .product = productValue r R N k := by
  intro r hr
  have letter := commuting_outputs_stein h hk (basis r hr)
  exact ⟨letter,letter.2.1.trans (ProductStein.product_value h (ProductEntropy.tensor_additivity r b k))⟩

theorem biid_stein_of_commuting_outputs {a b : ℕ} (R : Set (Maps a b)) (N : Maps a b)
    (h : Setting R N) (k : ℕ) (hk : 0 < k)
    (ref : CommutingOutputs a R N k .unrestricted)
    (plain : CommutingOutputs 1 R N k .unrestricted) :
    FiniteLetter a R N k .unrestricted ∧ FiniteLetter 1 R N k .unrestricted := 
  ⟨commuting_outputs_stein h hk ref,commuting_outputs_stein h hk plain⟩

theorem iid_stein_of_commuting_outputs {a b : ℕ} (R : Set (Maps a b)) (N : Maps a b) (h : Setting R N)
    (ref : CommutingOutputs a R N 1 .unrestricted)
    (plain : CommutingOutputs 1 R N 1 .unrestricted) :
    FiniteLetter a R N 1 .unrestricted ∧ FiniteLetter 1 R N 1 .unrestricted := 
  ⟨commuting_outputs_stein h Nat.zero_lt_one ref,commuting_outputs_stein h Nat.zero_lt_one plain⟩
end QuantumUnion
end


noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace CollectiveStein
open BinaryConverse
variable {I : Type*} [Fintype I] [DecidableEq I]
private def sites (n l : ℕ) : Fin n ≃ ((Fin (n/l) × Fin l) ⊕ Fin (n%l)) :=
  Fintype.equivOfCardEq (by simpa only [Fintype.card_fin,Fintype.card_sum,Fintype.card_prod] using (Nat.div_add_mod' n l).symm)
private def groupSites (n l : ℕ) : (Fin n → I) ≃ ((Fin (n/l) → Fin l → I) × (Fin (n%l) → I)) :=
  (Equiv.arrowCongr (sites n l) (Equiv.refl I)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _)))
private theorem factor (n l : ℕ) (A : Mat I) :
    copies n A = pull (groupSites n l) ((copies (n/l) (copies l A)) ⊗ₖ (copies (n%l) A)) := by
  ext x y
  let f (i : (Fin (n/l) × Fin l) ⊕ Fin (n%l)) := A (x ((sites n l).symm i)) (y ((sites n l).symm i))
  change (∏ i,A (x i) (y i)) = (∏ i,∏ j,f (.inl (i,j))) * (∏ j,f (.inr j))
  rw [← Fintype.prod_prod_type',← Fintype.prod_sum_type]
  exact ((sites n l).symm.prod_comp (fun i => A (x i) (y i))).symm

/-- Ignore leftover copies after grouping into blocks. Both outcome probabilities are exact. -/
theorem lift_test (n l : ℕ) (E : Mat (Fin (n/l) → Fin l → I)) (he : IsEffect E) :
    ∃ G : Mat (Fin n → I), IsEffect G ∧ ∀ A : Mat I, IsDensityMatrix A →
    effectProb G (copies n A)=effectProb E (copies (n/l) (copies l A)) ∧
    effectProb (1-G) (copies n A)=effectProb (1-E) (copies (n/l) (copies l A)) := by
  let e := groupSites (I:=I) n l
  let idM : Mat (Fin (n%l) → I) := 1
  let L (M : Mat (Fin (n/l) → Fin l → I)) := pull e (M ⊗ₖ idM)
  have diff : 1-L E=L (1-E) := by
    have eq : (1-E) ⊗ₖ idM = 1-E ⊗ₖ idM := by
      have h : (1-E) ⊗ₖ idM = (1 : Mat (Fin (n/l) → Fin l → I)) ⊗ₖ idM - E ⊗ₖ idM := by ext i j; exact sub_mul _ _ _
      rw [h]; simp [idM]
    unfold L pull; simp only [eq,submatrix_sub,Pi.sub_apply,submatrix_one_equiv]
  have pos : idM.PosSemidef := Matrix.PosSemidef.one
  refine ⟨L E,⟨(he.1.kronecker pos).submatrix _,diff ▸ (he.2.kronecker pos).submatrix _⟩,?_⟩
  intro A hA
  have prob (M : Mat (Fin (n/l) → Fin l → I)) : effectProb (L M) (copies n A)=effectProb M (copies (n/l) (copies l A)) := by
    rw [factor n l A]; unfold L pull effectProb
    rw [submatrix_mul_equiv,show ∀ B : Mat _, (B.submatrix e e).trace=B.trace from fun B => e.sum_comp (fun i => B i i)]
    rw [← mul_kronecker_mul,show idM * copies (n%l) A = copies (n%l) A from one_mul _,trace_kronecker,(copies_density _ hA).2,mul_one]
  exact ⟨prob E,diff ▸ prob (1-E)⟩
end CollectiveStein
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60 Filter Topology
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace CollectiveStein
open BinaryConverse CompositeDirect QuantumUnion
/-- The measurement basis in the lower bound may be optimized for each null output. -/
theorem collective_direct {r a b k : ℕ} {R : Set (Maps a b)} {N : Maps a b}
    (h : Setting R N) (hk : 0<k) (l : ℕ) (hl : 0<l) (X : Mat (Reg r a k)) (hX : IsDensityMatrix X) :
    (⨅ F : R, bestMeasured (copies l (output r k F.val X)) (copies l (output r k N X)) / (l:ℕ))/(k:ℕ) ≤
      operational (blockRate r R N k {X}) := by
  classical
  have hr F (hF : F∈R) := ChannelOutputs.output_density r k F (h.2.2.2.2.2.1 F hF) X hX
  have hs := ChannelOutputs.output_density r k N h.2.2.2.2.2.2.1 X hX
  have nz : (k:ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  apply (ENNReal.div_le_iff_le_mul (Or.inl nz) (Or.inl (ENNReal.natCast_ne_top k))).mpr
  apply ENNReal.le_of_forall_pos_nnreal_lt
  intro u hu hd
  obtain ⟨v,uv,vd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hd
  let L := Real.log 2
  have lpos : 0<L := Real.log_pos (by norm_num)
  have uv' : (u:ℝ)<v := by exact_mod_cast uv
  have choiceF (F : R) : ∃ V : BasisMatrix (Fin l → Reg r b k),
      ENNReal.ofReal ((v:ℝ)*l*L/L) < measured V.val (copies l (output r k F.val X)) (copies l (output r k N X)) := by
    rw [mul_div_cancel_right₀ _ lpos.ne',ENNReal.ofReal_mul v.coe_nonneg,ENNReal.ofReal_natCast,ENNReal.ofReal_coe_nnreal]
    have hlt := vd.trans_le (iInf_le (fun F : R => bestMeasured (copies l (output r k F.val X)) (copies l (output r k N X)) / (l:ℕ)) F)
    apply lt_iSup_iff.mp
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl (by exact_mod_cast hl.ne')) (Or.inl (ENNReal.natCast_ne_top l))).mp hlt
  choose V rate using choiceF
  apply (ENNReal.div_le_iff_le_mul (Or.inl nz) (Or.inl (ENNReal.natCast_ne_top k))).mp
  unfold operational
  apply le_liminf_of_le (by isBoundedDefault); apply eventually_nhdsWithin_of_forall; intro ε hε
  apply le_liminf_of_le (by isBoundedDefault)
  have cc : Continuous (fun F : Maps a b => copies l (output r k F X)) := by
    apply continuous_matrix; intro i j
    change Continuous (fun F : Maps a b => ∏ t, output r k F X (i t) (j t))
    exact continuous_finsetProd _ fun t _ => (continuous_apply_apply _ _).comp (CompositeDirect.output_cont r k X)
  obtain ⟨C,tests⟩ := varying_test (SteinGeometry.compact_null h) _ cc.continuousOn
    (fun F hF => copies_density l (hr F hF)) _ (copies_density l hs)
    (fun F => (V F).val) (fun F => (V F).property.1)
    (mul_nonneg (mul_nonneg v.coe_nonneg (Nat.cast_nonneg l)) lpos.le) rate ε hε.1
  let D := max 0 C * Real.exp (l*(v:ℝ)*L)
  have both := ((Nat.tendsto_div_const_atTop hl.ne').eventually tests).and (QuantumUnion.absorb D (mul_lt_mul_of_pos_right uv' lpos))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually both] with m hm
  obtain ⟨B,hB,altB,nullB⟩ := hm.1
  obtain ⟨E,eff,matchB⟩ := lift_test (m+1) l B hB
  have null F (hF : F ∈ R) := ((matchB _ (hr F hF)).2).le.trans (nullB F hF)
  have alt : effectProb E (copies (m+1) (output r k N X)) ≤ D*Real.exp (-((m+1:ℕ):ℝ)*((v:ℝ)*L)) := by
    apply ((matchB _ hs).1).le.trans (altB.trans _)
    unfold D; rw [mul_assoc (max 0 C),← Real.exp_add]
    apply mul_le_mul (le_max_right _ _) _ (Real.exp_pos _).le (le_max_left _ _)
    apply Real.exp_le_exp.mpr
    have hdiv : ((m+1)/l:ℕ)*(l:ℝ) + ((m+1)%l:ℕ) = ((m+1:ℕ):ℝ) := by exact_mod_cast (Nat.div_add_mod' (m+1) l)
    have hrem : (((m+1)%l:ℕ):ℝ) ≤ (l:ℝ) := by exact_mod_cast (Nat.mod_lt (m+1) hl).le
    rw [← hdiv]; nlinarith only [mul_nonneg (sub_nonneg.mpr hrem) (mul_nonneg v.coe_nonneg lpos.le)]
  unfold blockRate
  rw [Nat.cast_mul]
  have mens : ((m+1:ℕ):ℝ≥0∞)≠0 := by exact_mod_cast Nat.succ_ne_zero m
  apply (ENNReal.le_div_iff_mul_le (Or.inl (mul_ne_zero nz mens)) (Or.inl (ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top (m+1))))).mpr
  apply le_iSup_of_le (⟨X,Set.mem_singleton X⟩ : ({X} : Set (Mat (Reg r a k))))
  unfold testingBits
  refine le_iSup_of_le ⟨E,eff,by
    rintro _ ⟨F,hF,rfl⟩
    exact null F hF⟩ ?_
  · have alt' := alt.trans hm.2
    split_ifs with zero
    · exact le_top
    · have pos : 0 < effectProb E (copies (m+1) (output r k N X)) :=
        lt_of_le_of_ne (BinaryConverse.prob_interval eff (copies_density _ hs)).1 (Ne.symm zero)
      have logb := Real.log_le_log pos alt'; rw [Real.log_exp] at logb
      rw [← mul_assoc,ENNReal.div_mul_cancel nz (by simp),← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul u.coe_nonneg]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.logb,le_neg,div_le_iff₀ lpos]
      dsimp [L] at logb; push_cast at *; linarith only [logb]
end CollectiveStein
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace CollectiveStein
open BinaryConverse QuantumUnion SteinGeometry
/-- Uniform finite-copy loss in bits per copy, for a fixed probe. -/
def MeasurementLoss {I J : Type*} [Fintype I] [DecidableEq I] (ρ : J → Mat I) (σ : Mat I) : Prop :=
  ∃ δ : ℕ+ → ℝ≥0∞, (⨅ l, δ l)=0 ∧ ∀ (l : ℕ+) j, relativeBits (ρ j) σ ≤
    bestMeasured (copies l.val (ρ j)) (copies l.val σ) / (l.val : ℕ) + δ l

theorem direct_of_measurement_loss {a b r k : ℕ} {R : Set (Maps a b)} {N : Maps a b} {c : Correlation}
    (h : Setting R N) (hk : 0<k)
    (loss : ∀ X : admissible r a k c, MeasurementLoss (fun F : R => output r k F.val X.val) (output r k N X.val)) :
    FixedProbeDirect r R N k c := by
  intro X
  obtain ⟨δ,zero,bound⟩ := loss X
  let op := operational (blockRate r R N k {X.val})
  have nz : (k:ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  apply (ENNReal.div_le_iff_le_mul (Or.inl nz) (Or.inl (ENNReal.natCast_ne_top k))).mpr
  change _ ≤ op*k
  rw [← add_zero (op*k),← zero,ENNReal.add_iInf]
  apply le_iInf; intro l
  have main := collective_direct h hk l.val l.property X.val X.property.1
  have ub := (ENNReal.div_le_iff_le_mul (Or.inl nz) (Or.inl (ENNReal.natCast_ne_top k))).mp main
  apply le_trans _ (add_le_add ub (le_refl (δ l)))
  rw [ENNReal.iInf_add]
  exact iInf_mono (bound l)

theorem finiteLetter_of_measurement_loss {a b r k : ℕ} {R : Set (Maps a b)} {N : Maps a b} {c : Correlation}
    (h : Setting R N) (hk : 0<k)
    (loss : ∀ X : admissible r a k c, MeasurementLoss (fun F : R => output r k F.val X.val) (output r k N X.val))
    (converse : MinimizerTesting r R N k c) : FiniteLetter r R N k c :=
  finiteLetter_of_minimizer h hk (direct_of_measurement_loss h hk loss) converse

def CollectiveBounds {a b : ℕ} (r : ℕ) (R : Set (Maps a b)) (N : Maps a b) (k : ℕ) (c : Correlation) : Prop :=
  (∀ X : admissible r a k c, MeasurementLoss (fun F : R => output r k F.val X.val) (output r k N X.val)) ∧
    MinimizerTesting r R N k c

theorem product_stein_of_collective_bounds {a b : ℕ} (R : Set (Maps a b)) (N : Maps a b)
    (h : Setting R N) (k : ℕ) (hk : 0 < k)
    (basis : ∀ r ∈ ({1,a} : Set ℕ), CollectiveBounds r R N k .product) :
    ∀ r ∈ ({1, a} : Set ℕ),
      FiniteLetter r R N k .product ∧ blockExponent r R N k .product = productValue r R N k := by
  intro r hr
  have letter := finiteLetter_of_measurement_loss h hk (basis r hr).1 (basis r hr).2
  exact ⟨letter,letter.2.1.trans (ProductStein.product_value h (ProductEntropy.tensor_additivity r b k))⟩

theorem biid_stein_of_collective_bounds {a b : ℕ} (R : Set (Maps a b)) (N : Maps a b)
    (h : Setting R N) (k : ℕ) (hk : 0 < k)
    (ref : CollectiveBounds a R N k .unrestricted)
    (plain : CollectiveBounds 1 R N k .unrestricted) :
    FiniteLetter a R N k .unrestricted ∧ FiniteLetter 1 R N k .unrestricted := 
  ⟨finiteLetter_of_measurement_loss h hk ref.1 ref.2,finiteLetter_of_measurement_loss h hk plain.1 plain.2⟩

theorem iid_stein_of_collective_bounds {a b : ℕ} (R : Set (Maps a b)) (N : Maps a b) (h : Setting R N)
    (ref : CollectiveBounds a R N 1 .unrestricted)
    (plain : CollectiveBounds 1 R N 1 .unrestricted) :
    FiniteLetter a R N 1 .unrestricted ∧ FiniteLetter 1 R N 1 .unrestricted := 
  ⟨finiteLetter_of_measurement_loss h Nat.zero_lt_one ref.1 ref.2,finiteLetter_of_measurement_loss h Nat.zero_lt_one plain.1 plain.2⟩
end CollectiveStein
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60 Filter Topology
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TensorTypes
open BinaryConverse
variable {I : Type*} [Fintype I] [DecidableEq I]
private theorem copies_mul (A B : Mat I) (n : ℕ) : copies n A*copies n B=copies n (A*B) := by
  ext x y
  change (∑ z : Fin n → I, (∏ i,A (x i) (z i))*(∏ i,B (z i) (y i)))=∏ i,∑ j,A (x i) j*B j (y i)
  simp only [← Finset.prod_mul_distrib,Fintype.prod_sum]
private theorem copies_star (A : Mat I) (n : ℕ) : (copies n A)ᴴ=copies n Aᴴ := by
  ext x y; simp [copies,Matrix.conjTranspose_apply,star_prod]
private theorem copies_diag (p : I → ℝ) (n : ℕ) :
    copies n (dmat p)=dmat (fun x => ∏ i,p (x i)) := by
  ext x y
  by_cases h : x=y
  · subst y; simp [dmat,ProductEntropy.diagR,copies]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [show dmat (fun x : Fin n → I => ∏ i,p (x i)) x y=0 from diagonal_apply_ne _ h]
    apply Finset.prod_eq_zero (Finset.mem_univ i); exact diagonal_apply_ne _ hi
private theorem copies_one (n : ℕ) : copies n (1 : Mat I)=1 := by
  simpa [dmat,ProductEntropy.diagR] using copies_diag (fun _ : I => (1:ℝ)) n



/-- A measurement outcome word determines a type with at most (l+1)^d possibilities. -/
def histogram {l : ℕ} (x : Fin l → I) (i : I) : Fin (l+1) :=
  ⟨Fintype.card {j // x j=i},Nat.lt_succ_of_le (by simpa using Fintype.card_subtype_le (fun j => x j=i))⟩

theorem type_count (l : ℕ) : Fintype.card (I → Fin (l+1)) = (l+1)^Fintype.card I := by simp

theorem type_product (p : I → ℝ) {l : ℕ} (x : Fin l → I) :
    (∏ j,p (x j)) = ∏ i,p i ^ (histogram x i).val := by
  simpa [histogram] using (Fintype.prod_fiberwise' x p).symm

/-- A tensor power has a unitary diagonalization whose diagonal factors through its histogram. -/
theorem copies_by_type (l : ℕ) (A : Mat I) (hA : IsDensityMatrix A) :
    ∃ U : Mat (Fin l → I), U*Uᴴ=1 ∧ Uᴴ*U=1 ∧ ∃ v : (I → Fin (l+1)) → ℝ,
      copies l A = rotate U (dmat (fun x => v (histogram x))) := by
  let h := hA.1.1
  let V := h.eigenvectorUnitary.val
  have un : V*Vᴴ=1 := Unitary.coe_mul_star_self _
  have nu : Vᴴ*V=1 := Unitary.coe_star_mul_self _
  refine ⟨copies l V,by rw [copies_star,copies_mul,un,copies_one],by rw [copies_star,copies_mul,nu,copies_one],
    fun z => ∏ i,h.eigenvalues i ^ (z i).val,?_⟩
  have eq : A=V*dmat h.eigenvalues*Vᴴ := h.spectral_theorem
  conv_lhs => rw [eq]
  rw [rotate,← copies_mul,← copies_mul,copies_diag,copies_star]
  simp_rw [type_product]
end TensorTypes
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TensorTypes
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
/-- Cauchy-Schwarz in operator order for a finite resolution of the identity. -/
theorem pinching_order (P : J → Mat I) (res : ∑ j,P j=1) (A : Mat I) (ha : A.PosSemidef) :
    A ≤ (Fintype.card J : ℝ) • ∑ j,P j*A*(P j)ᴴ := by
  classical
  let m : ℝ := Fintype.card J
  have hm : 0 < m := by dsimp [m]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  let c := m⁻¹
  have cm : m*c=1 := mul_inv_cancel₀ hm.ne'
  have scaled : (∑ j,(P j - c • (1 : Mat I))*A*(P j - c • (1 : Mat I))ᴴ).PosSemidef :=
    posSemidef_sum _ (fun j _ => ha.mul_mul_conjTranspose_same _)
  have expand (j : J) : (P j-c • (1 : Mat I))*A*(P j-c • (1 : Mat I))ᴴ =
      P j*A*(P j)ᴴ - c • (A*(P j)ᴴ) - c • (P j*A) + (c*c) • A := by
    simp [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,smul_smul,sub_smul,smul_sub]
    abel
  have adj : ∑ j,(P j)ᴴ=1 := by rw [← conjTranspose_sum,res,conjTranspose_one]
  have alg : (Fintype.card J) • ((c*c) • A)=c • A := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,← mul_assoc,cm,one_mul]
  simp only [expand,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.smul_sum,
    ← Matrix.mul_sum,← Matrix.sum_mul,res,adj,mul_one,one_mul,Finset.sum_const,Finset.card_univ,alg,
    sub_add_cancel] at scaled
  rw [smul_comm (c*c) (Fintype.card J),alg,sub_add_cancel] at scaled
  have lower : c • A ≤ ∑ j,P j*A*(P j)ᴴ := sub_nonneg.mp scaled.nonneg
  have mul := smul_le_smul_of_nonneg_left lower hm.le
  simpa only [smul_smul,cm,one_smul] using mul
end TensorTypes
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TensorTypes
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
def pinch (color : I → J) (A : Mat I) : Mat I := fun i j => if color i=color j then A i j else 0

/-- Pinching is self-adjoint for the trace pairing. -/
theorem pinch_trace_pair (color : I → J) (A B : Mat I) :
    (pinch color A * B).trace = (A * pinch color B).trace := by
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  change (if color i=color j then A i j else 0)*B j i =
    A i j*(if color j=color i then B j i else 0)
  by_cases h : color i=color j <;> simp [h,eq_comm]

theorem pinch_properties [Nonempty J] (color : I → J) {A : Mat I} (ha : A.PosSemidef) :
    (pinch color A).PosSemidef ∧ (pinch color A).trace=A.trace ∧
    A ≤ (Fintype.card J : ℝ) • pinch color A ∧
    ∀ v : J → ℂ, Commute (pinch color A) (diagonal (v ∘ color)) := by
  classical
  let P (s : J) : Mat I := diagonal (fun i => if s=color i then 1 else 0)
  have herm s : (P s)ᴴ=P s := by ext i j; by_cases h : i=j <;> simp [P,Matrix.conjTranspose_apply,diagonal_apply,h,eq_comm]
  have res : ∑ s,P s=1 := by
    ext i j; by_cases h : i=j <;> simp [P,Matrix.sum_apply,diagonal_apply,Matrix.one_apply,h]
  have eq : ∑ s,P s*A*(P s)ᴴ=pinch color A := by
    ext i j; simp only [Matrix.sum_apply,herm,P,mul_diagonal,diagonal_mul]
    by_cases h : color i=color j
    · simp [pinch,h,ite_mul,mul_ite]
    · simp [pinch,h,Ne.symm h,ite_mul,mul_ite]
  refine ⟨eq ▸ posSemidef_sum _ (fun s _ => ha.mul_mul_conjTranspose_same (P s)),?_,
    eq ▸ pinching_order P res A ha,?_⟩
  · simp [trace,Matrix.diag,pinch]
  · intro v; change _ * _ = _ * _
    ext i j; simp only [mul_diagonal,diagonal_mul,Function.comp_apply]
    by_cases h : color i=color j <;> simp [pinch,h,mul_comm]
end TensorTypes
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TensorTypes
variable {I : Type*} [Fintype I] [DecidableEq I]
/-- Uniform operator logarithm loss at any positive regularization parameter. -/
theorem regularized_log_loss {A B : Mat I} (ha : 0≤A) (hb : 0≤B) {m δ : ℝ}
    (hm : 1 ≤ m) (hd : 0<δ) (bound : A ≤ m • B) :
    CFC.log (A+δ • 1) ≤ algebraMap ℝ (Mat I) (Real.log m) + CFC.log (B+δ • 1) := by
  let D : Mat I := δ • 1
  have p : IsStrictlyPositive D := IsStrictlyPositive.smul hd isStrictlyPositive_one
  have pa : IsStrictlyPositive (A+D) := by rw [add_comm]; exact p.add_nonneg ha
  have pb : IsStrictlyPositive (B+D) := by rw [add_comm]; exact p.add_nonneg hb
  have le : A+D ≤ m • (B+D) := by
    rw [smul_add]
    exact add_le_add bound (by simpa using smul_le_smul_of_nonneg_right hm p.nonneg)
  exact (CFC.log_le_log le pa).trans_eq (CFC.log_smul' _ (lt_of_lt_of_le zero_lt_one hm) pb)

/-- The type pinching pays at most d log(l+1) in the regularized operator logarithm. -/
theorem type_log_loss (l : ℕ) {A : Mat (Fin l → I)} (ha : A.PosSemidef)
    {δ : ℝ} (hd : 0<δ) :
    CFC.log (A+δ • 1) ≤ algebraMap ℝ _ (Fintype.card I * Real.log (l+1)) +
      CFC.log (pinch histogram A+δ • 1) := by
  have prop := pinch_properties (histogram (I:=I) (l:=l)) ha
  have hcard : 1 ≤ (Fintype.card (I → Fin (l+1)) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card (I → Fin (l+1))))
  have z := regularized_log_loss ha.nonneg prop.1.nonneg hcard hd prop.2.2.1
  simpa [type_count,Real.log_pow] using z
end TensorTypes
end


noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60 Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
namespace EntropyPinch
open TensorTypes ProductEntropy
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]
set_option maxHeartbeats 900000 in
theorem shifted_log {B : Mat I} (hb : B.PosSemidef) {δ : ℝ} (hδ : 0≤δ) :
    CFC.log (B+δ • 1) = cfc (fun x : ℝ => Real.log (x+δ)) B := by
  let U := hb.1.eigenvectorUnitary.val
  let q := hb.1.eigenvalues
  have hu : U*Uᴴ=1 := Unitary.coe_mul_star_self _
  have nu : Uᴴ*U=1 := Unitary.coe_star_mul_self _
  have spec : B=U*diagR q*Uᴴ := hb.1.spectral_theorem
  have ev : B*U=U*diagR q := by rw [spec,mul_assoc,nu,mul_one]
  have herm : (B+δ • 1).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (add_nonneg hb.nonneg (smul_nonneg hδ zero_le_one))).1
  have diag : diagR (fun i => q i+δ) = diagR q + δ • 1 := by
    ext i j; by_cases h : i=j <;> simp [diagR,diagonal_apply,Matrix.one_apply,h,Complex.real_smul]
  have shift : (B+δ • 1)*U=U*diagR (fun i => q i+δ) := by rw [diag,Matrix.add_mul,Matrix.mul_add,ev]; simp
  change cfc Real.log (B+δ • 1) = _
  rw [spectral_calc herm _ hu shift Real.log,spectral_calc hb.1 _ hu ev (fun x : ℝ => Real.log (x+δ))]; rfl

/-- Kernel directions have zero weight in the trace, even for singular states. -/
theorem log_trace_limit {A B : Mat I} (hb : B.PosSemidef)
    (supp : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) :
    Tendsto (fun δ : ℝ => (A*CFC.log (B+δ • 1)).trace.re) (𝓝[>] 0)
      (𝓝 (A*cfc Real.log B).trace.re) := by
  let U := hb.1.eigenvectorUnitary.val
  let q := hb.1.eigenvalues
  have hu : U*Uᴴ=1 := Unitary.coe_mul_star_self _
  have nu : Uᴴ*U=1 := Unitary.coe_star_mul_self _
  have spec : B=U*diagR q*Uᴴ := hb.1.spectral_theorem
  have ev : B*U=U*diagR q := by rw [spec,mul_assoc,nu,mul_one]
  have moment (f : ℝ → ℝ) : (A*cfc f B).trace.re=∑ j,((Uᴴ*A*U) j j).re*f (q j) := by
    rw [spectral_calc hb.1 q hu ev,← mul_assoc,trace_mul_comm _ Uᴴ]
    simp only [← mul_assoc,Matrix.trace,Matrix.diag,diagR,Matrix.mul_diagonal,Function.comp_apply,
      Complex.re_sum,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero]
  rw [moment]
  apply Tendsto.congr' (f₁:=fun δ : ℝ => ∑ j,((Uᴴ*A*U) j j).re*Real.log (q j+δ))
  · filter_upwards [self_mem_nhdsWithin] with δ hd
    rw [shifted_log hb (le_of_lt (show 0<δ from hd)),moment]
  apply tendsto_finsetSum; intro j _
  by_cases z : q j=0
  · simp [weight_vanish q ev supp z]
  · apply tendsto_const_nhds.mul
    apply (Real.continuousAt_log z).tendsto.comp
    simpa using (tendsto_const_nhds (x:=q j)).add (continuousWithinAt_id (s:=Set.Ioi (0:ℝ)) (x:=(0:ℝ))).tendsto

theorem pinch_cfc (color : I → J) {A : Mat I} (ha : A.PosSemidef) (f : ℝ → ℝ) :
    pinch color (cfc f (pinch color A))=cfc f (pinch color A) := by
  ext i j; by_cases h : color i=color j
  · simp [pinch,h]
  · let v (s : J) : ℂ := if s=color j then 1 else 0
    have cm := ((pinch_properties color ha).2.2.2 v).cfc_real f
    have eq := congrArg (fun M : Mat I => M i j) cm.eq
    simp only [mul_diagonal,diagonal_mul,Function.comp_apply,v,if_pos rfl,if_neg h,mul_one,zero_mul] at eq
    change (if color i=color j then _ else 0)=_
    rw [if_neg h]; simpa using eq.symm

private theorem trace_mono {A B ρ : Mat I} (h : A≤B) (hr : IsDensityMatrix ρ) :
    (ρ*A).trace.re ≤ (ρ*B).trace.re := by
  have hn : 0≤effectProb (B-A) ρ := by
    unfold effectProb
    obtain ⟨X,hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr h)
    rw [hX,Matrix.mul_assoc,trace_mul_comm]
    exact (Complex.nonneg_iff.mp (hr.1.mul_mul_conjTranspose_same X).trace_nonneg).1
  rw [trace_mul_comm ρ,trace_mul_comm ρ]
  simpa [effectProb,Matrix.sub_mul,trace_sub] using hn

theorem entropy_loss (color : I → J) {A : Mat I} (ha : IsDensityMatrix A) :
    (A*cfc Real.log A).trace.re ≤ Real.log (Fintype.card J) +
      ((pinch color A)*cfc Real.log (pinch color A)).trace.re := by
  let B := pinch color A
  have pr := pinch_properties color ha.1
  have hb : B.PosSemidef := pr.1
  have hm : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0<Fintype.card J))
  apply le_of_tendsto_of_tendsto (log_trace_limit ha.1 le_rfl)
    (tendsto_const_nhds.add (log_trace_limit hb le_rfl))
  filter_upwards [self_mem_nhdsWithin] with δ hpos
  by_cases hd : 0<δ
  · have h := trace_mono (regularized_log_loss ha.1.nonneg hb.nonneg hm hd pr.2.2.1) ha
    have fixed := (pinch_trace_pair color A (CFC.log (B+δ • 1)))
    rw [shifted_log hb hd.le,pinch_cfc color ha.1] at fixed
    rw [← shifted_log hb hd.le] at fixed
    rw [Matrix.mul_add,trace_add,Complex.add_re,← fixed] at h
    have e (t : ℝ) : (A*algebraMap ℝ (Mat I) t).trace.re=t := by simp [Algebra.algebraMap_eq_smul_one,ha.2]
    rwa [e] at h
  · exact (hd hpos).elim
end EntropyPinch
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
namespace EntropyPinch
open TensorTypes ProductEntropy BinaryConverse
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]
theorem kernel_of_domination {A B : Mat I} (ha : A.PosSemidef) {m : ℝ} (h : A ≤ m • B) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  intro x hx
  have bz : B *ᵥ x=0 := hx
  apply (ha.dotProduct_mulVec_zero_iff x).mp
  apply le_antisymm _ (ha.dotProduct_mulVec_nonneg x)
  have hn := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).dotProduct_mulVec_nonneg x
  simpa [sub_mulVec,smul_mulVec,bz,dotProduct_sub] using hn

theorem relative_pinch (color : I → J) {A σ : Mat I} (ha : IsDensityMatrix A) (hs : IsDensityMatrix σ)
    (fixed : pinch color (cfc Real.log σ)=cfc Real.log σ) :
    relativeBits A σ ≤ relativeBits (pinch color A) σ +
      ENNReal.ofReal (Real.log (Fintype.card J))/ENNReal.ofReal (Real.log 2) := by
  let B := pinch color A
  have pr := pinch_properties color ha.1
  have hb : IsDensityMatrix B := ⟨pr.1,pr.2.1.trans ha.2⟩
  have hz := kernel_of_domination ha.1 pr.2.2.1
  change relativeBits A σ ≤ relativeBits B σ + _
  simp only [relativeBits,ha,hb,hs,and_self,dif_pos,QuantumLoss.umegakiEntropy]
  by_cases sB : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker B.mulVecLin
  swap
  · simp [sB,ENNReal.top_div_of_ne_top]
  have sA := sB.trans hz
  rw [if_pos sA,if_pos sB,← ENNReal.add_div]
  apply ENNReal.div_le_div_right
  apply le_trans _ ENNReal.ofReal_add_le
  apply ENNReal.ofReal_le_ofReal
  rw [xlog_moment ha.1.1,xlog_moment hb.1.1,trace_sub,trace_sub,Complex.sub_re,Complex.sub_re]
  have eq := pinch_trace_pair color A (cfc Real.log σ)
  rw [fixed] at eq
  have cross : (B*cfc Real.log σ).trace.re=(A*cfc Real.log σ).trace.re := congrArg Complex.re eq
  have loss := entropy_loss color ha
  change (A*cfc Real.log A).trace.re ≤ _ + (B*cfc Real.log B).trace.re at loss
  linarith only [cross,loss]

theorem relative_pinch_diagonal (color : I → J) (v : I → ℝ) {A : Mat I}
    (ha : IsDensityMatrix A) (hs : IsDensityMatrix (dmat v)) :
    relativeBits A (dmat v) ≤ relativeBits (pinch color A) (dmat v) +
      ENNReal.ofReal (Real.log (Fintype.card J))/ENNReal.ofReal (Real.log 2) := by
  apply relative_pinch color ha hs
  have eq : cfc Real.log (dmat v)=dmat (Real.log ∘ v) := by
    simpa [dmat] using ProductEntropy.spectral_calc (U:=1) hs.1.1 v (by simp) (by simp [dmat]) Real.log
  rw [eq]; ext i j; by_cases h : i=j <;> simp [pinch,dmat,diagR,diagonal_apply,h]
end EntropyPinch
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
namespace EntropyPinch
open BinaryConverse ProductEntropy
variable {I : Type*} [Fintype I] [DecidableEq I]
theorem rotate_density {U A : Mat I} (nu : Uᴴ*U=1) (ha : IsDensityMatrix A) :
    IsDensityMatrix (rotate U A) := ⟨ha.1.mul_mul_conjTranspose_same _,by rw [rotate,trace_mul_cycle,nu,one_mul,ha.2]⟩
theorem unrotate {U : Mat I} (nu : Uᴴ*U=1) (A : Mat I) : rotate Uᴴ (rotate U A)=A := by
  simp only [rotate,conjTranspose_conjTranspose,mul_assoc]; rw [← mul_assoc Uᴴ U,nu,one_mul,mul_one]
private theorem support_back {U A B : Mat I} (nu : Uᴴ*U=1)
    (s : LinearMap.ker (rotate U B).mulVecLin ≤ LinearMap.ker (rotate U A).mulVecLin) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  intro x hx
  have act (M : Mat I) : (rotate U M).mulVec (U.mulVec x)=U.mulVec (M.mulVec x) := by
    simp only [rotate,mulVec_mulVec,mul_assoc,nu,mul_one]
  have bz : (rotate U B).mulVec (U.mulVec x)=0 := by rw [act,show B.mulVec x=0 from hx,mulVec_zero]
  have az : (rotate U A).mulVec (U.mulVec x)=0 := s (show U.mulVec x ∈ LinearMap.ker (rotate U B).mulVecLin from bz)
  rw [act] at az
  simpa [mulVec_mulVec,← mul_assoc,nu] using congrArg (fun v => Uᴴ.mulVec v) az

theorem relative_rotate {U A B : Mat I} (un : U*Uᴴ=1) (nu : Uᴴ*U=1)
    (ha : IsDensityMatrix A) (hb : IsDensityMatrix B) :
    relativeBits (rotate U A) (rotate U B)=relativeBits A B := by
  have guard : LinearMap.ker (rotate U B).mulVecLin ≤ LinearMap.ker (rotate U A).mulVecLin ↔
      LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    refine ⟨support_back nu,fun s => ?_⟩
    apply support_back (U:=Uᴴ) (by simpa using un)
    simpa only [unrotate nu] using s
  have cf (M : Mat I) (hm : IsDensityMatrix M) (f : ℝ → ℝ) :
      cfc f (rotate U M)=rotate U (cfc f M) := by
    let V := hm.1.1.eigenvectorUnitary.val
    let p := hm.1.1.eigenvalues
    have vnu : Vᴴ*V=1 := Unitary.coe_star_mul_self _
    have vun : V*Vᴴ=1 := Unitary.coe_mul_star_self _
    have spec : M=V*diagR p*Vᴴ := hm.1.1.spectral_theorem
    have ev : M*V=V*diagR p := by rw [spec,mul_assoc,vnu,mul_one]
    have uv : (U*V)*(U*V)ᴴ=1 := by rw [conjTranspose_mul,mul_assoc,← mul_assoc V,vun,one_mul,un]
    have eig : rotate U M*(U*V)=(U*V)*diagR p := by simp only [rotate,mul_assoc,← mul_assoc Uᴴ U,nu,one_mul,ev]
    rw [spectral_calc (rotate_density nu hm).1.1 p uv eig,spectral_calc hm.1.1 p vun ev]
    simp only [rotate,conjTranspose_mul,mul_assoc]
  have prod (X Y : Mat I) : rotate U X * rotate U Y = rotate U (X*Y) := by
    simp only [rotate,mul_assoc]; rw [← mul_assoc Uᴴ U,nu,one_mul]
  have tr (X : Mat I) : (rotate U X).trace=X.trace := by rw [rotate,trace_mul_cycle,nu,one_mul]
  simp only [relativeBits,rotate_density nu ha,rotate_density nu hb,ha,hb,and_self,dif_pos,
    QuantumLoss.umegakiEntropy,guard,cf A ha,cf B hb,prod,trace_sub,tr]
  by_cases s : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin
  · rw [if_pos s,if_pos (guard.mpr s)]
  · rw [if_neg s,if_neg (fun t => s (guard.mp t))]
end EntropyPinch
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
namespace EntropyPinch
open TensorTypes ProductEntropy BinaryConverse CompositeDirect QuantumUnion
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]

private def assemble (c : I → J) (M : ∀ j, Mat {i // c i=j}) : Mat I :=
  pull (Equiv.sigmaFiberEquiv c).symm (blockDiagonal' M)
private theorem amul (c : I → J) (M N : ∀ j, Mat {i // c i=j}) :
    assemble c M * assemble c N=assemble c (fun j => M j*N j) := by
  unfold assemble pull; rw [submatrix_mul_equiv,blockDiagonal'_mul]
private theorem astar (c : I → J) (M : ∀ j, Mat {i // c i=j}) :
    (assemble c M)ᴴ=assemble c (fun j => (M j)ᴴ) := by
  unfold assemble pull; rw [conjTranspose_submatrix,blockDiagonal'_conjTranspose]
private theorem aone (c : I → J) : assemble c (fun _ => 1)=1 := by
  unfold assemble pull; rw [show blockDiagonal' (fun j : J => (1 : Mat {i // c i=j}))=1 from blockDiagonal'_one,submatrix_one_equiv]
private theorem adiag (c : I → J) (d : ∀ j, {i // c i=j} → ℝ) :
    assemble c (fun j => dmat (d j))=dmat (fun i => d (c i) ⟨i,rfl⟩) := by
  unfold assemble pull dmat diagR; rw [blockDiagonal'_diagonal,submatrix_diagonal_equiv]; rfl

theorem fiber_basis (c : I → J) {A : Mat I} (ha : IsDensityMatrix A) :
    ∃ W : Mat I, W*Wᴴ=1 ∧ Wᴴ*W=1 ∧ (∀ i j, c i≠c j → W i j=0) ∧
      ∃ p : I → ℝ, pinch c A=rotate W (dmat p) := by
  let M (j : J) := A.submatrix (fun x : {i // c i=j} => x.val) (fun x : {i // c i=j} => x.val)
  have herm j : (M j).IsHermitian := ha.1.1.submatrix _
  let V j := (herm j).eigenvectorUnitary.val
  let d j := (herm j).eigenvalues
  have uv j : V j*(V j)ᴴ=1 := Unitary.coe_mul_star_self _
  have vu j : (V j)ᴴ*V j=1 := Unitary.coe_star_mul_self _
  have castVal {a b : J} (e : b=a) (x : {i // c i=b}) : (cast (congrArg (fun s => {i // c i=s}) e) x).val=x.val := by cases e; rfl
  have eq : pinch c A=assemble c M := by
    ext i j
    change (if c i=c j then _ else _) = blockDiagonal' M ⟨c i,⟨i,rfl⟩⟩ ⟨c j,⟨j,rfl⟩⟩
    rw [blockDiagonal'_apply']; split <;> simp_all [M,Matrix.submatrix_apply,castVal]
  refine ⟨assemble c V,by rw [astar,amul]; simpa only [uv] using aone c,
    by rw [astar,amul]; simpa only [vu] using aone c,fun i j h => blockDiagonal'_apply_ne V _ _ h,
    fun i => d (c i) ⟨i,rfl⟩,?_⟩
  rw [eq,rotate,← adiag c d,astar,amul,amul]
  apply congrArg (assemble c); funext j; exact (herm j).spectral_theorem

theorem measured_after_pinch (c : I → J) {A : Mat I} (ha : IsDensityMatrix A) (v : J → ℝ)
    (hs : IsDensityMatrix (dmat (v ∘ c))) :
    ∃ W : BasisMatrix I, relativeBits (pinch c A) (dmat (v ∘ c)) =
      measured W.val A (dmat (v ∘ c)) := by
  obtain ⟨W,un,nu,off,p,hp⟩ := fiber_basis c ha
  let S := dmat (v ∘ c)
  have com : S*W=W*S := by
    ext i j; simp only [S,dmat,diagR,diagonal_mul,mul_diagonal,Function.comp_apply]
    by_cases h : c i=c j
    · simp [h,mul_comm]
    · simp [off i j h]
  have alt : Wᴴ*S*W=S := by rw [mul_assoc,com,← mul_assoc,nu,one_mul]
  have eqdiag i : (Wᴴ*A*W) i i=(Wᴴ*(pinch c A)*W) i i := by
    simp only [Matrix.mul_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    by_cases h : c k=c j
    · simp [pinch,h]
    · by_cases g : c j=c i
      · have z := off k i (fun e => h (e.trans g.symm))
        simp [conjTranspose_apply,z]
      · simp [off j i g]
  have rot : rotate Wᴴ (pinch c A)=dmat p := by rw [hp,unrotate nu]
  have lawp : law W A=p := by
    funext i; unfold law; rw [eqdiag]
    have a := congrArg (fun T : Mat I => (T i i).re) rot
    simp only [rotate,conjTranspose_conjTranspose] at a
    rw [a]; simp [dmat,diagR]

  have lawq : law W S=v ∘ c := by funext i; unfold law; rw [alt]; simp [S,dmat,diagR]
  have pr := pinch_properties c ha.1
  have hb : IsDensityMatrix (pinch c A) := ⟨pr.1,pr.2.1.trans ha.2⟩
  have eq := relative_rotate (U:=Wᴴ) (by simpa using nu) (by simpa using un) hb (show IsDensityMatrix S from hs)
  have as' : rotate Wᴴ S=S := by simpa [rotate] using alt
  refine ⟨⟨W,un,nu⟩,?_⟩
  change relativeBits (pinch c A) S = relativeBits (dmat (law W A)) (dmat (law W S))
  rw [lawp,lawq]; change relativeBits (pinch c A) S = relativeBits (dmat p) S
  simpa only [rot,as'] using eq.symm
end EntropyPinch
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60 Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
namespace EntropyPinch
open TensorTypes ProductEntropy BinaryConverse CompositeDirect QuantumUnion CollectiveStein SteinGeometry
variable {I : Type*} [Fintype I] [DecidableEq I]
theorem finite_copy_bound (l : ℕ) {A σ : Mat I} (ha : IsDensityMatrix A) (hs : IsDensityMatrix σ) :
    (l:ℝ≥0∞)*relativeBits A σ ≤ bestMeasured (copies l A) (copies l σ) +
      ENNReal.ofReal (Fintype.card I * Real.log (l+1))/ENNReal.ofReal (Real.log 2) := by
  obtain ⟨U,un,nu,v,hdiag⟩ := copies_by_type l σ hs
  let c := histogram (I:=I) (l:=l)
  let D := dmat (v ∘ c)
  let T := rotate Uᴴ (copies l A)
  have unit : (Uᴴ)ᴴ*Uᴴ=1 := by simpa using un
  have d : rotate Uᴴ (copies l σ)=D := by rw [hdiag,unrotate nu]; rfl
  have ht : IsDensityMatrix T := rotate_density unit (copies_density l ha)
  have hd : IsDensityMatrix D := d ▸ rotate_density unit (copies_density l hs)
  obtain ⟨W,eq⟩ := measured_after_pinch c ht v hd
  have bound := relative_pinch_diagonal c (v ∘ c) ht hd
  have eqD : relativeBits (copies l A) (copies l σ)=relativeBits T D := by
    rw [← d]; exact (relative_rotate (U:=Uᴴ) (by simpa using nu) unit (copies_density l ha) (copies_density l hs)).symm
  let V := U*W.val
  have vun : V*Vᴴ=1 := by simp only [V,conjTranspose_mul,mul_assoc]; rw [← mul_assoc W.val W.valᴴ,W.property.1,one_mul,un]
  have vnu : Vᴴ*V=1 := by simp only [V,conjTranspose_mul,mul_assoc]; rw [← mul_assoc Uᴴ U,nu,one_mul,W.property.2]
  have transLaw (M : Mat (Fin l → I)) : law W.val (rotate Uᴴ M)=law V M := by
    funext i; simp only [V,law,rotate,conjTranspose_conjTranspose,conjTranspose_mul,mul_assoc]
  have transM : measured W.val T D=measured V (copies l A) (copies l σ) := by
    rw [← d]; simp only [T,measured,transLaw]
  rw [← copies_relative l ha hs,eqD]
  have m := le_iSup (fun L : BasisMatrix (Fin l → I) => measured L.val (copies l A) (copies l σ)) ⟨V,vun,vnu⟩
  have cmp : relativeBits (pinch c T) D ≤ bestMeasured (copies l A) (copies l σ) := eq.trans_le (transM.le.trans m)
  exact bound.trans (add_le_add cmp (by simp [type_count,Real.log_pow]))

private def loss (d : ℕ) (l : ℕ+) := ENNReal.ofReal ((d:ℝ)*Real.log ((l:ℕ)+1)/Real.log 2/(l:ℕ))

theorem measurement_loss {J : Type*} (ρ : J → Mat I) (σ : Mat I)
    (hr : ∀ j, IsDensityMatrix (ρ j)) (hs : IsDensityMatrix σ) : MeasurementLoss ρ σ := by
  refine ⟨loss (Fintype.card I),?_,?_⟩
  · apply le_antisymm _ bot_le
    have tend : Tendsto (fun n : ℕ => Real.log (((n:ℝ)+1)+1)/((n:ℝ)+1)) atTop (𝓝 0) := by
      have t : Tendsto (fun n : ℕ => (n:ℝ)+1+1) atTop atTop := by
        apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R:=ℝ)); intro n; change (n:ℝ) ≤ n+1+1; linarith
      simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp t
    have tend' := ((tendsto_const_nhds (x:=(Fintype.card I:ℝ)/Real.log 2)).mul tend)
    have t : Tendsto (fun n : ℕ => loss (Fintype.card I) ⟨n+1,Nat.succ_pos n⟩) atTop (𝓝 0) := by
      simpa [loss,Function.comp_def,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp tend'
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds t (fun n => iInf_le _ _)
  · intro l j
    have h := ENNReal.div_le_div_right (finite_copy_bound l.val (hr j) hs) (l.val:ℝ≥0∞)
    have nz : (l.val:ℝ≥0∞) ≠ 0 := by exact_mod_cast l.property.ne'
    rw [mul_comm (l.val:ℝ≥0∞),ENNReal.mul_div_cancel_right nz (ENNReal.natCast_ne_top _),ENNReal.add_div] at h
    have hz : 0 < (l.val:ℝ) := by exact_mod_cast l.property
    simpa only [loss,ENNReal.ofReal_div_of_pos hz,ENNReal.ofReal_div_of_pos (Real.log_pos (by norm_num : (1:ℝ)<2)),ENNReal.ofReal_natCast] using h

theorem quantum_direct {a b r k : ℕ} {R : Set (Maps a b)} {N : Maps a b} {c : Correlation}
    (h : Setting R N) (hk : 0<k) : FixedProbeDirect r R N k c := by
  apply direct_of_measurement_loss h hk
  intro X; apply measurement_loss
  · intro F; exact ChannelOutputs.output_density r k F.val (h.2.2.2.2.2.1 _ F.property) X.val X.property.1
  · exact ChannelOutputs.output_density r k N h.2.2.2.2.2.2.1 X.val X.property.1

theorem letter_of_converse {a b r k : ℕ} {R : Set (Maps a b)} {N : Maps a b} {c : Correlation}
    (h : Setting R N) (hk : 0<k) (hc : MinimizerTesting r R N k c) : FiniteLetter r R N k c :=
  finiteLetter_of_minimizer h hk (quantum_direct h hk) hc
theorem product_stein_of_minimizer_testing {a b : ℕ} (R : Set (Maps a b)) (N : Maps a b)
    (h : Setting R N) (k : ℕ) (hk : 0 < k)
    (basis : ∀ r ∈ ({1,a} : Set ℕ), MinimizerTesting r R N k .product) :
    ∀ r ∈ ({1, a} : Set ℕ),
      FiniteLetter r R N k .product ∧ blockExponent r R N k .product = productValue r R N k := by
  intro r hr
  have letter := letter_of_converse h hk (basis r hr)
  exact ⟨letter,letter.2.1.trans (ProductStein.product_value h (ProductEntropy.tensor_additivity r b k))⟩

theorem biid_stein_of_minimizer_testing {a b : ℕ} (R : Set (Maps a b)) (N : Maps a b)
    (h : Setting R N) (k : ℕ) (hk : 0 < k)
    (ref : MinimizerTesting a R N k .unrestricted)
    (plain : MinimizerTesting 1 R N k .unrestricted) :
    FiniteLetter a R N k .unrestricted ∧ FiniteLetter 1 R N k .unrestricted := 
  ⟨letter_of_converse h hk ref,letter_of_converse h hk plain⟩

theorem iid_stein_of_minimizer_testing {a b : ℕ} (R : Set (Maps a b)) (N : Maps a b) (h : Setting R N)
    (ref : MinimizerTesting a R N 1 .unrestricted)
    (plain : MinimizerTesting 1 R N 1 .unrestricted) :
    FiniteLetter a R N 1 .unrestricted ∧ FiniteLetter 1 R N 1 .unrestricted := 
  ⟨letter_of_converse h Nat.zero_lt_one ref,letter_of_converse h Nat.zero_lt_one plain⟩
end EntropyPinch
end


noncomputable section
open Filter Topology
namespace ResolventDPI
def mix (p q u : ℝ) := (1-u)*p+u*q
def kerTerm (p q u : ℝ) := p^2/mix p q u
def skew (p q u : ℝ) := p*(Real.log p-Real.log (mix p q u))
private theorem mix_pos {p q u : ℝ} (hp : 0<p) (hq : 0 ≤ q) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    0 < mix p q u := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hu.2) hp) (mul_nonneg hu.1.le hq)

private theorem skew_cont {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (guard : q=0 → p=0) :
    ContinuousOn (skew p q) (Set.Icc 0 1) := by
  by_cases z : p=0
  · subst p; unfold skew; simpa only [zero_mul] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Set.Icc 0 1))
  have pq := hp.lt_of_ne' z
  have qq := hq.lt_of_ne' (fun h => z (guard h))
  apply continuousOn_const.mul; apply continuousOn_const.sub
  apply ContinuousOn.log (f:=mix p q) (by unfold mix; fun_prop)
  intro u hu; apply ne_of_gt
  by_cases e : u=1
  · simp [mix,e,qq]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (hu.2.lt_of_ne e)) pq) (mul_nonneg hu.1 hq)

private theorem skew_deriv {p q u : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (skew p q) ((kerTerm p q u-p)/u) u := by
  by_cases z : p=0
  · subst p; unfold skew kerTerm; simpa using (hasDerivAt_const u (0:ℝ))
  have pos := mix_pos (hp.lt_of_ne' z) hq hu
  have hm : HasDerivAt (mix p q) (q-p) u := by
    apply ((((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).mul_const p).add ((hasDerivAt_id u).mul_const q)).congr_deriv; ring
  have h := ((hasDerivAt_const u (Real.log p)).sub (hm.log pos.ne')).const_mul p
  apply h.congr_deriv
  unfold kerTerm; field_simp [pos.ne',hu.1.ne']; unfold mix; ring

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Comparison of quadratic resolvents implies relative entropy comparison at the endpoint. -/
theorem scalar_comparison (p q : I → ℝ) (r s : J → ℝ)
    (hp : ∀ i,0 ≤ p i) (hq : ∀ i,0 ≤ q i) (hr : ∀ j,0 ≤ r j) (hs : ∀ j,0 ≤ s j)
    (gp : ∀ i,q i=0 → p i=0) (gr : ∀ j,s j=0 → r j=0) (mass : ∑ i,p i=∑ j,r j)
    (comp : ∀ u ∈ Set.Ioo (0:ℝ) 1, ∑ i,kerTerm (p i) (q i) u ≤ ∑ j,kerTerm (r j) (s j) u) :
    ∑ i,p i*(Real.log (p i)-Real.log (q i)) ≤ ∑ j,r j*(Real.log (r j)-Real.log (s j)) := by
  let F (u : ℝ) := (∑ j,skew (r j) (s j) u) - ∑ i,skew (p i) (q i) u
  have cont : ContinuousOn F (Set.Icc 0 1) := (continuousOn_finsetSum _ fun j _ => skew_cont (hr j) (hs j) (gr j)).sub
    (continuousOn_finsetSum _ fun i _ => skew_cont (hp i) (hq i) (gp i))
  let D (u : ℝ) := (∑ j,(kerTerm (r j) (s j) u-r j)/u) - ∑ i,(kerTerm (p i) (q i) u-p i)/u
  have der u (hu : u ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt F (D u) u :=
    (HasDerivAt.fun_sum fun j _ => skew_deriv (hr j) (hs j) hu).sub
      (HasDerivAt.fun_sum fun i _ => skew_deriv (hp i) (hq i) hu)
  have mon : MonotoneOn F (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=D) (convex_Icc _ _) cont
    · intro u hu; rw [interior_Icc] at hu; exact (der u hu).hasDerivWithinAt
    · intro u hu; rw [interior_Icc] at hu
      unfold D; rw [← Finset.sum_div,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_sub_distrib,mass,sub_nonneg]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (comp u hu) _) hu.1.le
  have z := mon (show (0:ℝ)∈Set.Icc 0 1 by constructor <;> norm_num) (show (1:ℝ)∈Set.Icc 0 1 by constructor <;> norm_num) zero_le_one
  simpa [F,skew,mix] using z
end ResolventDPI
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
namespace ResolventDPI
open ProductEntropy BinaryConverse
variable {I : Type*} [Fintype I] [DecidableEq I]
def diagLaw (A : Mat I) (i : I) := (A i i).re
def weight (U V : Mat I) (i j : I) := Complex.normSq ((Uᴴ*V) i j)
private theorem spectral_sum (U : Mat I) (p : I → ℝ) (D : Mat I) :
    (∑ i,p i*((Uᴴ*D*U) i i).re)=((rotate U (dmat p))*D).trace.re := by
  unfold rotate; rw [trace_mul_comm _ D,← mul_assoc,trace_mul_cycle]
  simp only [← mul_assoc]
  simp [trace,Matrix.diag,dmat,diagR,mul_diagonal,Complex.re_sum,Complex.mul_re,mul_comm]

private theorem diag_stat (U : Mat I) (p x : I → ℝ) :
    (∑ i,p i*((Uᴴ*dmat x*U) i i).re)=∑ k,diagLaw (rotate U (dmat p)) k*x k := by
  rw [spectral_sum]
  simp [trace,Matrix.diag,dmat,diagR,mul_diagonal,Complex.re_sum,Complex.mul_re,diagLaw]

private theorem sqR (p q u : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : u ∈ Set.Ioo (0:ℝ) 1) (H Z : ℂ) :
    2*p*(Z*star H).re - mix p q u * Complex.normSq Z ≤ Complex.normSq H * kerTerm p q u := by
  have nn : 0 ≤ mix p q u := add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2.le) hp) (mul_nonneg hu.1.le hq)
  by_cases z : mix p q u=0
  · have h0 : p=0 := by
      by_contra ne
      exact (show 0 < mix p q u from add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hu.2) (hp.lt_of_ne' ne)) (mul_nonneg hu.1.le hq)).ne' z
    subst p; simp [z,kerTerm]
  have pos := nn.lt_of_ne' z
  unfold kerTerm
  rw [← mul_div_assoc,le_div_iff₀ pos]
  simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  nlinarith only [sq_nonneg (mix p q u*Z.re-p*H.re),sq_nonneg (mix p q u*Z.im-p*H.im)]

theorem measured_resolvent (U V : Mat I) (un : U*Uᴴ=1) (vn : V*Vᴴ=1) (p q : I → ℝ)
    (hp : ∀ i,0 ≤ p i) (hq : ∀ i,0 ≤ q i) (u : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (a b : I → ℝ) (ea : a=diagLaw (rotate U (dmat p))) (eb : b=diagLaw (rotate V (dmat q)))
    (ha : ∀ i,0 ≤ a i) (hb : ∀ i,0 ≤ b i) :
    ∑ k,kerTerm (a k) (b k) u ≤ ∑ i,∑ j,weight U V i j*kerTerm (p i) (q j) u := by
  let x k := a k/mix (a k) (b k) u
  let D := dmat x
  let H := Uᴴ*V
  let Z := Uᴴ*D*V
  have dstar : Dᴴ=D := by ext i j; by_cases h : i=j <;> simp [D,dmat,diagR,conjTranspose_apply,diagonal_apply,h,eq_comm]
  have d2 : D*D=dmat (fun k => x k^2) := by simp [D,dmat,diagR,diagonal_mul_diagonal,pow_two]
  have lin : Z*Hᴴ=Uᴴ*D*U := by simp only [Z,H,conjTranspose_mul,conjTranspose_conjTranspose,mul_assoc]; rw [← mul_assoc V Vᴴ,vn,one_mul]
  have row : Z*Zᴴ=Uᴴ*dmat (fun k => x k^2)*U := by
    simp only [Z,conjTranspose_mul,conjTranspose_conjTranspose,dstar,mul_assoc]; rw [← mul_assoc V Vᴴ,vn,one_mul,← mul_assoc D D,d2]
  have col : Zᴴ*Z=Vᴴ*dmat (fun k => x k^2)*V := by
    simp only [Z,conjTranspose_mul,conjTranspose_conjTranspose,dstar,mul_assoc]; rw [← mul_assoc U Uᴴ,un,one_mul,← mul_assoc D D,d2]
  have f1 i : (∑ j,(Z i j*star (H i j)).re)=((Uᴴ*D*U) i i).re := by rw [← lin]; simp [Matrix.mul_apply,conjTranspose_apply,Complex.re_sum]
  have f2 i : (∑ j,Complex.normSq (Z i j))=((Uᴴ*dmat (fun k => x k^2)*U) i i).re := by
    rw [← row]; simp [Matrix.mul_apply,conjTranspose_apply,Complex.mul_conj,Complex.re_sum]
  have f3 j : (∑ i,Complex.normSq (Z i j))=((Vᴴ*dmat (fun k => x k^2)*V) j j).re := by
    rw [← col]; simp [Matrix.mul_apply,conjTranspose_apply,← Complex.normSq_eq_conj_mul_self,Complex.re_sum]
  have L : (∑ i,∑ j,2*p i*(Z i j*star (H i j)).re)=2*∑ k,a k*x k := by
    simp_rw [← Finset.mul_sum,f1,mul_assoc (2:ℝ)]; rw [← Finset.mul_sum,ea,← diag_stat]
  have R : (∑ i,∑ j,(1-u)*p i*Complex.normSq (Z i j))=(1-u)*∑ k,a k*x k^2 := by
    simp_rw [← Finset.mul_sum,f2,mul_assoc (1-u)]; rw [← Finset.mul_sum,ea,← diag_stat]
  have S : (∑ i,∑ j,u*q j*Complex.normSq (Z i j))=u*∑ k,b k*x k^2 := by
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum,f3,mul_assoc u]; rw [← Finset.mul_sum,eb,← diag_stat]
  have cmp := Finset.sum_le_sum (s:=Finset.univ) fun i _ => Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
    sqR (p i) (q j) u (hp i) (hq j) hu (H i j) (Z i j)
  simp only [mix,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib] at cmp
  rw [L,R,S] at cmp
  apply le_trans _ cmp
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro k _
  have alg : 2*(a k*x k)-((1-u)*(a k*x k^2)+u*(b k*x k^2))=2*a k*x k-mix (a k) (b k) u*x k^2 := by unfold mix; ring
  rw [alg]; by_cases h : mix (a k) (b k) u=0
  · simp [kerTerm,x,h]
  · unfold kerTerm x; field_simp; norm_num
end ResolventDPI
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
namespace ResolventDPI
open BinaryConverse ProductEntropy
variable {I : Type*} [Fintype I] [DecidableEq I]
theorem diag_support {A B : Mat I} (hb : B.PosSemidef)
    (hs : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) (i : I) (z : diagLaw B i=0) : diagLaw A i=0 := by
  let x : I → ℂ := Pi.single i (1:ℂ)
  have b0 : B i i=0 := Complex.ext z (Complex.nonneg_iff.mp (hb.diag_nonneg (i:=i))).2.symm
  have xs : star x=x := by ext j; by_cases h : j=i <;> simp [x,Pi.single_apply,h,eq_comm]
  have bz : B *ᵥ x=0 := (hb.dotProduct_mulVec_zero_iff x).mp (by rw [xs]; simpa [x,mulVec_single_one,single_dotProduct] using b0)
  have az : A *ᵥ x=0 := hs (show x ∈ LinearMap.ker B.mulVecLin from bz)
  exact congrArg Complex.re (show A i i=0 by simpa [x,mulVec_single_one] using congrFun az i)

theorem spectral_raw_dpi {A B : Mat I} (ha : IsDensityMatrix A) (hb : IsDensityMatrix B)
    (hs : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) :
    ∑ k,diagLaw A k*(Real.log (diagLaw A k)-Real.log (diagLaw B k)) ≤
      (cfc (fun x : ℝ => x*Real.log x) A-A*cfc Real.log B).trace.re := by
  let U := ha.1.1.eigenvectorUnitary.val
  let V := hb.1.1.eigenvectorUnitary.val
  let p := ha.1.1.eigenvalues
  let q := hb.1.1.eigenvalues
  have su : A=U*diagR p*Uᴴ := ha.1.1.spectral_theorem
  have sv : B=V*diagR q*Vᴴ := hb.1.1.spectral_theorem
  have uu : U*Uᴴ=1 := Unitary.coe_mul_star_self _
  have vv : V*Vᴴ=1 := Unitary.coe_mul_star_self _
  have un : Uᴴ*U=1 := Unitary.coe_star_mul_self _
  have vn : Vᴴ*V=1 := Unitary.coe_star_mul_self _
  have ev : B*V=V*diagR q := by rw [sv,mul_assoc,vn,mul_one]
  have eu : A*U=U*diagR p := by rw [su,mul_assoc,un,mul_one]
  let H := Uᴴ*V
  let w i j := Complex.normSq (H i j)
  have row i : ∑ j,w i j=1 := by
    have id : H*Hᴴ=1 := by simp only [H,conjTranspose_mul,conjTranspose_conjTranspose,mul_assoc]; rw [← mul_assoc V,vv,one_mul,un]
    have eq := congrArg (fun M : Mat I => (M i i).re) id
    simpa [w,Matrix.mul_apply,Complex.re_sum,conjTranspose_apply,Complex.mul_conj] using eq
  have wp j : ((Vᴴ*A*V) j j).re=∑ i,w i j*p i := by
    have id : Vᴴ*A*V=Hᴴ*diagR p*H := by simp only [su,H,conjTranspose_mul,conjTranspose_conjTranspose,mul_assoc]
    rw [id,Matrix.mul_apply,Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [diagR,Matrix.mul_diagonal,conjTranspose_apply]
    change ((star (H i j) * (p i : ℂ)) * H i j).re=_
    rw [mul_right_comm]
    simp [w,← Complex.normSq_eq_conj_mul_self,Complex.mul_re]
  have pos i j : 0 ≤ w i j*p i := mul_nonneg (Complex.normSq_nonneg _) (ha.1.eigenvalues_nonneg _)
  have g i j (z : q j=0) : w i j*p i=0 := by
    have eq := wp j
    rw [weight_vanish q ev hs z,Complex.zero_re] at eq
    exact le_antisymm ((Finset.single_le_sum (fun t _ => pos t j) (Finset.mem_univ i)).trans_eq eq.symm) (pos i j)
  have massA : ∑ i,p i=1 := by simpa [p,Complex.re_sum] using congrArg Complex.re (ha.1.1.trace_eq_sum_eigenvalues.symm.trans ha.2)

  have nn (M : Mat I) (hm : IsDensityMatrix M) k : 0≤diagLaw M k := (Complex.nonneg_iff.mp (hm.1.diag_nonneg (i:=k))).1
  have marg (f : I → ℝ) (i : I) : (∑ j,w i j*f i)=f i := by rw [← Finset.sum_mul,row,one_mul]
  let r (z : I×I) := w z.1 z.2*p z.1
  let s (z : I×I) := w z.1 z.2*q z.2
  have gp (z : I×I) (h : s z=0) : r z=0 := by
    rcases mul_eq_zero.mp h with e|e
    · exact mul_eq_zero_of_left e _
    · exact g _ _ e
  have mass : ∑ k,diagLaw A k=∑ z,r z := by
    simp only [r,Fintype.sum_prod_type,marg,massA]
    change (∑ k,(A k k).re)=1; rw [← Complex.re_sum]; exact congrArg Complex.re ha.2
  have homogeneous (w p q u : ℝ) : kerTerm (w*p) (w*q) u = w*kerTerm p q u := by
    by_cases h : w=0
    · simp [h,kerTerm]
    unfold kerTerm; rw [show mix (w*p) (w*q) u=w*mix p q u by unfold mix; ring]
    by_cases z : mix p q u=0
    · simp [z]
    · field_simp <;> ring
  have comp (u : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
      ∑ k,kerTerm (diagLaw A k) (diagLaw B k) u ≤ ∑ z,kerTerm (r z) (s z) u := by
    simp only [r,s,Fintype.sum_prod_type,homogeneous]
    exact measured_resolvent U V uu vv p q ha.1.eigenvalues_nonneg hb.1.eigenvalues_nonneg u hu _ _
      (congrArg diagLaw su) (congrArg diagLaw sv) (nn _ ha) (nn _ hb)
  have cmp := scalar_comparison _ _ r s (nn _ ha) (nn _ hb) (fun z => pos _ _)
    (fun z => mul_nonneg (Complex.normSq_nonneg _) (hb.1.eigenvalues_nonneg _)) (diag_support hb.1 hs) gp mass comp
  have term i j : r (i,j)*(Real.log (r (i,j))-Real.log (s (i,j)))=w i j*p i*(Real.log (p i)-Real.log (q j)) := by
    by_cases wz : w i j=0
    · simp [r,s,wz]
    by_cases pz : p i=0
    · simp [r,pz]
    have qz : q j≠0 := fun z => (mul_ne_zero wz pz) (g i j z)
    simp [r,s,Real.log_mul wz pz,Real.log_mul wz qz]
  rw [Fintype.sum_prod_type] at cmp
  simp_rw [term] at cmp
  apply cmp.trans_eq
  rw [trace_sub,Complex.sub_re,xlog_moment ha.1.1,log_moment ha.1.1 p uu eu,log_moment hb.1.1 q vv ev]
  have id : Uᴴ*A*U=diagR p := by rw [su,← mul_assoc,← mul_assoc,un,one_mul,mul_assoc,un,mul_one]
  simp only [id,diagR,Matrix.diagonal_apply_eq,Complex.ofReal_re,wp,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib]
  have e i : (∑ j,w i j*p i*Real.log (p i))=p i*Real.log (p i) := by simp_rw [mul_assoc]; exact marg (fun i => p i*Real.log (p i)) i
  simp_rw [e]
  rw [Finset.sum_comm (f:=fun i j => w i j*p i*Real.log (q j))]
end ResolventDPI
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
namespace ResolventDPI
open ProductEntropy BinaryConverse EntropyPinch
variable {I : Type*} [Fintype I] [DecidableEq I]
private theorem diag_nn {A : Mat I} (ha : IsDensityMatrix A) i : 0≤diagLaw A i :=
  (Complex.nonneg_iff.mp (ha.1.diag_nonneg (i:=i))).1
private theorem diag_mass {A : Mat I} (ha : IsDensityMatrix A) : ∑ i,diagLaw A i=1 := by
  unfold diagLaw; rw [← Complex.re_sum]; exact congrArg Complex.re ha.2
private theorem diag_calc (p : I → ℝ) (h : (dmat p).IsHermitian) (f : ℝ → ℝ) :
    cfc f (dmat p)=dmat (f ∘ p) := by
  simpa [dmat] using ProductEntropy.spectral_calc (U:=1) h p (by simp) (by simp [dmat]) f


theorem dephasing_dpi {A B : Mat I} (hA : IsDensityMatrix A) (hB : IsDensityMatrix B) :
    relativeBits (dmat (diagLaw A)) (dmat (diagLaw B)) ≤ relativeBits A B := by
  by_cases supp : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin
  swap
  · simp [relativeBits,hA,hB,QuantumLoss.umegakiEntropy,if_neg supp,ENNReal.top_div_of_ne_top]
  let p := diagLaw A
  let q := diagLaw B
  have guard i : q i=0 → p i=0 := diag_support hB.1 supp i
  have ha := dmat_density p (diag_nn hA) (diag_mass hA)
  have hb := dmat_density q (diag_nn hB) (diag_mass hB)
  have ker : LinearMap.ker (dmat q).mulVecLin ≤ LinearMap.ker (dmat p).mulVecLin := by
    intro x hx
    change (diagonal (fun i => (p i : ℂ))).mulVec x=0
    change (diagonal (fun i => (q i : ℂ))).mulVec x=0 at hx
    funext i
    have eq := congrFun hx i
    simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply,ite_mul] at eq ⊢
    exact eq.imp (guard i) id
  let D := ∑ i,p i*(Real.log (p i)-Real.log (q i))
  have bits : relativeBits (dmat p) (dmat q)=ENNReal.ofReal (D/Real.log 2) := by
    simp only [relativeBits,ha,hb,and_self,dif_pos,QuantumLoss.umegakiEntropy,if_pos ker,
      diag_calc p ha.1.1,diag_calc q hb.1.1,ENNReal.ofReal_div_of_pos (Real.log_pos (by norm_num : (1:ℝ)<2))]
    congr 2
    simp only [D,dmat,ProductEntropy.diagR,Matrix.trace_sub,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,
      Function.comp_apply,Complex.sub_re,Complex.re_sum,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,← Finset.sum_sub_distrib,mul_sub]

  change relativeBits (dmat p) (dmat q) ≤ _
  rw [bits,ENNReal.ofReal_div_of_pos (Real.log_pos (by norm_num : (1:ℝ)<2))]
  simp only [relativeBits,hA,hB,and_self,dif_pos,QuantumLoss.umegakiEntropy,if_pos supp]
  exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (spectral_raw_dpi hA hB supp)) _

/-- Every binary quantum effect contracts relative entropy, including singular states. -/
theorem binary_dpi {A B : Mat I} (ha : IsDensityMatrix A) (hb : IsDensityMatrix B) : BinaryDPI A B := by
  intro T hT
  let h := hT.1.1
  let U := h.eigenvectorUnitary.val
  let t := h.eigenvalues
  have un : U*Uᴴ=1 := Unitary.coe_mul_star_self _
  have nu : Uᴴ*U=1 := Unitary.coe_star_mul_self _
  have spec : T=rotate U (dmat t) := h.spectral_theorem
  let rot (M : Mat I) := rotate Uᴴ M
  have hr (M : Mat I) (hm : IsDensityMatrix M) : IsDensityMatrix (rot M) :=
    rotate_density (by simpa using un) hm
  have eff : IsEffect (dmat t) := by
    have a := hT.1.conjTranspose_mul_mul_same U
    have b := hT.2.conjTranspose_mul_mul_same U
    have eq : Uᴴ*T*U=dmat t := by simpa only [spec,rotate,conjTranspose_conjTranspose] using unrotate nu (dmat t)
    exact ⟨eq ▸ a,by simpa only [Matrix.mul_sub,Matrix.sub_mul,mul_one,nu,eq] using b⟩
  have same (M : Mat I) :
      effectProb T M=effectProb (dmat t) (dmat (diagLaw (rot M))) := by
    unfold effectProb
    rw [spec,rotate,mul_assoc,trace_mul_cycle]
    simp only [rot,rotate,conjTranspose_conjTranspose,trace,Matrix.diag,dmat,diagR,mul_diagonal,diagonal_mul,diagonal_apply_eq,Complex.re_sum,diagLaw,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,mul_zero,sub_zero,mul_comm]
  rw [same A,same B]
  have d := classical_dpi _ _ (diag_nn (hr A ha)) (diag_nn (hr B hb)) (diag_mass (hr A ha)) (diag_mass (hr B hb)) (dmat t) eff
  exact (d.trans (dephasing_dpi (hr A ha) (hr B hb))).trans_eq
    (relative_rotate (U:=Uᴴ) (by simpa using nu) (by simpa using un) ha hb)

theorem minimizer_testing {a b r k : ℕ} {R : Set (Maps a b)} {N : Maps a b} {c : Correlation}
    (h : Setting R N) : MinimizerTesting r R N k c := by
  intro X
  obtain ⟨F,hF,least⟩ := SteinGeometry.minimum_attained h r k c X.val X.property
  refine ⟨F,hF,least,Or.inr (fun n _ => binary_dpi (copies_density n ?_) (copies_density n ?_))⟩
  · exact ChannelOutputs.output_density r k F (h.2.2.2.2.2.1 _ hF) X.val X.property.1
  · exact ChannelOutputs.output_density r k N h.2.2.2.2.2.2.1 X.val X.property.1

theorem finite_letter {a b r k : ℕ} {R : Set (Maps a b)} {N : Maps a b} {c : Correlation}
    (h : Setting R N) (hk : 0<k) : FiniteLetter r R N k c :=
  letter_of_converse h hk (minimizer_testing h)
end ResolventDPI
end



noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped MatrixOrder ComplexOrder ENNReal Matrix.Norms.L2Operator
namespace RegularStein
variable {J : Type*} [Fintype J] [DecidableEq J] {s : J → ℕ} {n r a b : ℕ}
def splitSites (e : Fin n ≃ Σ j, Fin (s j)) (I : Type*) :
    (Fin n → I) ≃ ((j : J) → Fin (s j) → I) :=
  (Equiv.arrowCongr e (Equiv.refl I)).trans (Equiv.piCurry (fun _ _ => I))
def splitReg (e : Fin n ≃ Σ j, Fin (s j)) (r a : ℕ) :
    Reg r a n ≃ ((j : J) → Reg r a (s j)) :=
  ((splitSites e (Fin r)).prodCongr (splitSites e (Fin a))).trans
    (Equiv.arrowProdEquivProdArrow J _ _).symm
def join (e : Fin n ≃ Σ j, Fin (s j)) (X : (j : J) → Mat (Reg r a (s j))) : Mat (Reg r a n) :=
  fun x y => ∏ j,X j (splitReg e r a x j) (splitReg e r a y j)

theorem join_density (e : Fin n ≃ Σ j, Fin (s j)) (X : (j : J) → Mat (Reg r a (s j)))
    (hx : ∀ j,IsDensityMatrix (X j)) : IsDensityMatrix (join e X) := by
  let C j := CFC.sqrt (X j)
  have ch j : (C j)ᴴ=C j := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1.eq
  have cc j : C j*(C j)ᴴ=X j := by rw [ch]; exact CFC.sqrt_mul_sqrt_self _ (hx j).1.nonneg
  let g := splitReg e r a
  have eq : join e C*(join e C)ᴴ=join e X := by
    ext x y
    change (∑ z, (∏ j,C j (g x j) (g z j))*star (∏ j,C j (g y j) (g z j)))=∏ j,X j (g x j) (g y j)
    rw [g.sum_comp (fun z => (∏ j,C j (g x j) (z j))*star (∏ j,C j (g y j) (z j)))]
    simp only [← cc,star_prod,← Finset.prod_mul_distrib,Matrix.mul_apply,conjTranspose_apply,Fintype.prod_sum]
  refine ⟨eq ▸ posSemidef_self_mul_conjTranspose _,?_⟩
  change (∑ x,∏ j,X j (g x j) (g x j))=1
  rw [g.sum_comp (fun z => ∏ j,X j (z j) (z j)),← Fintype.prod_sum (fun j i => X j i i)]
  simp only [show ∀ j,∑ i,X j i i=1 from fun j => (hx j).2,Finset.prod_const_one]

theorem join_output (e : Fin n ≃ Σ j, Fin (s j)) (F : Maps a b) (X : (j : J) → Mat (Reg r a (s j))) :
    output r n F (join e X)=join e (fun j => output r (s j) F (X j)) := by
  ext y z
  let g := splitSites e (Fin a)
  let f (j : J) (u v : Fin (s j) → Fin a) := X j ((splitReg e r b y j).1,u) ((splitReg e r b z j).1,v) *
    ∏ t,F (Matrix.single (u t) (v t) 1) ((splitReg e r b y j).2 t) ((splitReg e r b z j).2 t)
  have site (u v : Fin n → Fin a) :
      (∏ i,F (Matrix.single (u i) (v i) 1) (y.2 i) (z.2 i)) =
        ∏ j,∏ t,F (Matrix.single (g u j t) (g v j t) 1) ((splitReg e r b y j).2 t) ((splitReg e r b z j).2 t) := by
    rw [← Fintype.prod_sigma']; exact (e.symm.prod_comp _).symm
  unfold output idTensorSuperop piSuperop join; simp only [Matrix.of_apply]
  change (∑ u,∑ v,(∏ j,X j ((splitReg e r b y j).1,g u j) ((splitReg e r b z j).1,g v j)) *
    (∏ i,F (Matrix.single (u i) (v i) 1) (y.2 i) (z.2 i)))=∏ j,∑ u,∑ v,f j u v
  simp_rw [site,← Finset.prod_mul_distrib]
  change (∑ u,∑ v,∏ j,f j (g u j) (g v j))=_
  simp_rw [fun u => g.sum_comp (fun v => ∏ j,f j (g u j) (v j))]
  have inner (u : Fin n → Fin a) := (Fintype.prod_sum (fun j v => f j (g u j) v)).symm
  simp_rw [inner]
  rw [g.sum_comp (fun u => ∏ j,∑ v,f j (u j) v),← Fintype.prod_sum (fun j u => ∑ v,f j u v)]

private theorem join_prod (e : Fin n ≃ Σ j, Fin (s j)) (τ : (j : J) → Fin (s j) → Mat (Fin r × Fin a)) :
    join e (fun j => productProbe (τ j))=productProbe ((splitSites e _).symm τ) := by
  ext x y
  let f (i : Fin n) := (splitSites e _).symm τ i (x.1 i,x.2 i) (y.1 i,y.2 i)
  change (∏ j : J,∏ t : Fin (s j),τ j t ((splitReg e r a x j).1 t,(splitReg e r a x j).2 t) ((splitReg e r a y j).1 t,(splitReg e r a y j).2 t)) = ∏ i,f i
  rw [← Fintype.prod_sigma']
  apply Eq.trans _ (e.symm.prod_comp f)
  apply Finset.prod_congr rfl; rintro ⟨j,t⟩ _
  simp [f,splitSites,splitReg,Equiv.piCurry,Equiv.arrowCongr,Equiv.prodCongr,Equiv.arrowProdEquivProdArrow]
  rfl

theorem join_admissible (e : Fin n ≃ Σ j, Fin (s j)) {c : Correlation} (X : (j : J) → Mat (Reg r a (s j)))
    (hx : ∀ j,X j ∈ admissible r a (s j) c) : join e X ∈ admissible r a n c := by
  refine ⟨join_density e X (fun j => (hx j).1),?_⟩
  cases c with
  | unrestricted => trivial
  | product =>
    choose τ hτ eq using fun j => (hx j).2
    refine ⟨(splitSites e _).symm τ,fun i => hτ (e i).1 (e i).2,?_⟩
    exact (congrArg (join e) (funext eq)).trans (join_prod e τ)
  | separable =>
    choose q w τ hw mass hτ eq using fun j => (hx j).2
    let K := (j : J) → Fin (q j)
    let d := (Fintype.equivFin K).symm
    let W (v : K) := ∏ j,w j (v j)
    let site (v : K) := (splitSites e _).symm (fun j => τ j (v j))
    refine ⟨Fintype.card K,W ∘ d,site ∘ d,fun i => Finset.prod_nonneg (fun j _ => hw j _),?_,
      fun i t => hτ (e t).1 _ (e t).2,?_⟩
    · change (∑ j,W (d j))=1; rw [d.sum_comp W]; exact (Fintype.prod_sum w).symm.trans (by simp only [mass,Finset.prod_const_one])
    · ext x y
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Function.comp_apply]
      rw [d.sum_comp (fun v => (W v : ℂ)*productProbe (site v) x y)]
      unfold join; simp_rw [eq,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      rw [Fintype.prod_sum]; apply Finset.sum_congr rfl; intro v _
      simp only [W,Complex.ofReal_prod,Finset.prod_mul_distrib]
      rw [show productProbe (site v)=join e (fun j => productProbe (τ j (v j))) from (join_prod e _).symm]; rfl
end RegularStein
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60 Filter Topology
open scoped ENNReal MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace RegularStein
open BinaryConverse ResolventDPI
variable {a b r : ℕ} {R : Set (Maps a b)} {N : Maps a b} {c : Correlation}
theorem arbitrary_upper (h : Setting R N) (n : ℕ) {ε : ℝ} (he : ε<1) :
    arbitraryRate r R N c n ε ≤ (finiteValue r R N (n+1) c + (((n+1:ℕ):ℝ≥0∞))⁻¹) / ENNReal.ofReal (1-ε) := by
  let k := n+1
  unfold arbitraryRate; rw [ENNReal.iSup_div]; apply iSup_le; intro X
  obtain ⟨F,hF,least⟩ := SteinGeometry.minimum_attained h r k c X.val X.property
  let ρ := output r k F X.val
  let σ := output r k N X.val
  have hr := ChannelOutputs.output_density r k F (h.2.2.2.2.2.1 F hF) X.val X.property.1
  have hs := ChannelOutputs.output_density r k N h.2.2.2.2.2.2.1 X.val X.property.1
  have single : testingBits {Y | ∃ G∈R,Y=output r k G X.val} σ ε ≤ testingBits {ρ} σ ε := by
    unfold testingBits; apply iSup_le; intro T
    exact le_iSup_of_le ⟨T.val,T.property.1,fun Y hY => T.property.2 Y ⟨F,hF,Set.mem_singleton_iff.mp hY⟩⟩ le_rfl
  have cmp := ENNReal.div_le_div_right (single.trans (single_weak hr hs (binary_dpi hr hs) he)) (k:ℝ≥0∞)
  apply cmp.trans
  rw [show ∀ x y z : ℝ≥0∞, x/y/z=x/z/y from fun x y z => by simp only [div_eq_mul_inv]; ac_rfl,ENNReal.add_div,one_div]
  apply ENNReal.div_le_div_right; apply add_le_add _ (le_refl _)
  let D (Z : admissible r a k c) (G : R) := relativeBits (output r k G.val Z.val) (output r k N Z.val)
  have lb : relativeBits ρ σ ≤ ⨅ G : R,D X G := le_iInf (fun G => least _ G.property)
  exact (ENNReal.div_le_div_right lb _).trans (le_iSup (fun Z => (⨅ G,D Z G)/(k:ℝ≥0∞)) X)

private theorem denominator : Tendsto (fun ε : ℝ => ENNReal.ofReal (1-ε)) (𝓝[Set.Ioo 0 1] 0) (𝓝 1) := by
  have ht : Continuous (fun ε : ℝ => ENNReal.ofReal (1-ε)) := ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)
  simpa [ContinuousWithinAt] using ht.continuousWithinAt (s:=Set.Ioo (0:ℝ) 1) (x:=0)

theorem regularize_of_lower (h : Setting R N)
    (lower : ∀ k : ℕ,finiteValue r R N (k+1) c ≤ arbitraryExponent r R N c) :
    HasSteinValue (arbitraryRate r R N c) (arbitraryExponent r R N c) ∧
    Tendsto (fun k => finiteValue r R N (k+1) c) atTop (𝓝 (arbitraryExponent r R N c)) ∧
    arbitraryExponent r R N c=⨆ k : ℕ,finiteValue r R N (k+1) c := by
  let v (k : ℕ) := finiteValue r R N (k+1) c
  let g := arbitraryRate r R N c
  let f := 𝓝[Set.Ioo (0:ℝ) 1] 0
  letI : f.NeBot := by dsimp [f]; rw [nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0:ℝ)<1)]; infer_instance
  let E := arbitraryExponent r R N c
  have inv0 := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  obtain ⟨s,vs,ts⟩ : ∃ s : ℕ → ℕ, Tendsto (fun i => v (s i)) atTop (𝓝 (liminf v atTop)) ∧ Tendsto s atTop atTop :=
    exists_seq_tendsto_liminf
  have along {ε : ℝ} (he : ε<1) : liminf (fun n => g n ε) atTop ≤ liminf v atTop / ENNReal.ofReal (1-ε) := by
    apply ts.liminf_le_liminf_comp.trans
    apply (liminf_le_liminf (Eventually.of_forall (fun i => arbitrary_upper (r:=r) (c:=c) h (s i) he))).trans_eq
    apply Tendsto.liminf_eq
    have z := (ENNReal.continuous_div_const _ (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr he))).continuousAt.tendsto.comp (vs.add (inv0.comp ts))
    simpa [Function.comp_def,v] using z
  have below : E ≤ liminf v atTop := by
    apply (liminf_le_liminf (f:=f) (eventually_nhdsWithin_of_forall (fun ε (hε : ε ∈ Set.Ioo (0:ℝ) 1) => along hε.2))).trans_eq
    apply Tendsto.liminf_eq
    simpa [f] using ENNReal.Tendsto.div (tendsto_const_nhds (x:=liminf v atTop)) (Or.inr one_ne_zero) denominator (Or.inl ENNReal.one_ne_top)
  have hv : Tendsto v atTop (𝓝 E) := tendsto_of_le_liminf_of_limsup_le below (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall lower))
  have top (ε : ℝ) (hε : ε ∈ Set.Ioo (0:ℝ) 1) : limsup (fun n => g n ε) atTop ≤ E / ENNReal.ofReal (1-ε) := by
    apply (limsup_le_limsup (Eventually.of_forall (fun n => arbitrary_upper (r:=r) (c:=c) h n hε.2))).trans_eq
    apply Tendsto.limsup_eq
    simpa [Function.comp_def,v] using (ENNReal.continuous_div_const _ (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hε.2))).continuousAt.tendsto.comp (hv.add inv0)
  have up : limsup (fun ε => limsup (fun n => g n ε) atTop) f ≤ E := by
    apply (limsup_le_limsup (eventually_nhdsWithin_of_forall top)).trans_eq
    apply Tendsto.limsup_eq
    simpa [f] using ENNReal.Tendsto.div (tendsto_const_nhds (x:=E)) (Or.inr one_ne_zero) denominator (Or.inl ENNReal.one_ne_top)
  have sand : ∀ᶠ ε in f, liminf (fun n => g n ε) atTop ≤ limsup (fun n => g n ε) atTop := Eventually.of_forall fun _ => liminf_le_limsup
  refine ⟨⟨tendsto_of_le_liminf_of_limsup_le le_rfl ((limsup_le_limsup sand).trans up),
    tendsto_of_le_liminf_of_limsup_le (liminf_le_liminf sand) up⟩,hv,le_antisymm ?_ (iSup_le lower)⟩
  exact le_of_tendsto_of_tendsto' hv tendsto_const_nhds (fun i => le_iSup v i)
end RegularStein
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60
open scoped Kronecker MatrixOrder ComplexOrder ENNReal Matrix.Norms.L2Operator
namespace RegularStein
open BinaryConverse
variable {a b r k n m t : ℕ}
private def lengths (k t : ℕ) {m : ℕ} : Option (Fin (m+1)) → ℕ
  | none => t
  | some _ => k
private def perm (count : n+1=t+(m+1)*k) : Fin (n+1) ≃ Σ j, Fin (lengths k t (m:=m) j) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_sigma,Fintype.sum_option]; change Fintype.card (Fin (n+1)) = Fintype.card (Fin t) + ∑ _ : Fin (m+1), Fintype.card (Fin k); simpa using count)
private def group (count : n+1=t+(m+1)*k) (r a : ℕ) :
    Reg r a (n+1) ≃ Reg r a t × (Fin (m+1) → Reg r a k) :=
  (splitReg (perm count) r a).trans Equiv.piOptionEquivProd
private def family (Y : Mat (Reg r a t)) (X : Mat (Reg r a k)) :
    (j : Option (Fin (m+1))) → Mat (Reg r a (lengths k t j))
  | none => Y
  | some _ => X
private theorem grouped (count : n+1=t+(m+1)*k) (Y : Mat (Reg r a t)) (X : Mat (Reg r a k)) :
    join (perm count) (family Y X)=pull (group count r a) (Y ⊗ₖ copies (m+1) X) := by
  ext i j; unfold join; rw [Fintype.prod_option]; rfl

private theorem filler (hr : 0<r) (ha : 0<a) (t : ℕ) (c : Correlation) :
    ∃ Y,Y ∈ admissible r a t c := by
  let j : Fin r × Fin a := (⟨0,hr⟩,⟨0,ha⟩)
  let D := diagonal (Pi.single j (1:ℂ))
  have hd : IsDensityMatrix D := by
    refine ⟨posSemidef_diagonal_iff.mpr (fun i => ?_),?_⟩
    · by_cases h : i=j <;> simp [Pi.single_apply,h]
    · simp [D,trace_diagonal,Pi.single_apply]
  let τ (_ : Fin t) := D
  refine ⟨productProbe τ,ProductStein.product_density τ (fun _ => hd),?_⟩
  cases c with
  | unrestricted => trivial
  | product => exact ⟨τ,fun _ => hd,rfl⟩
  | separable =>
    refine ⟨1,fun _ => 1,fun _ => τ,fun _ => zero_le_one,by simp,fun _ _ => hd,?_⟩
    simp

private theorem pad_effect {K L H : Type*} [Fintype K] [Fintype L] [Fintype H]
    [DecidableEq K] [DecidableEq L] [DecidableEq H] (e : H ≃ L × K) (T : Mat K) (ht : IsEffect T) :
    ∃ G : Mat H, IsEffect G ∧ ∀ D : Mat L, IsDensityMatrix D → ∀ A : Mat K,
      effectProb G (pull e (D ⊗ₖ A))=effectProb T A ∧ effectProb (1-G) (pull e (D ⊗ₖ A))=effectProb (1-T) A := by
  let Lf (M : Mat K) := pull e ((1 : Mat L) ⊗ₖ M)
  have diff : 1-Lf T=Lf (1-T) := by
    have eq : (1 : Mat L) ⊗ₖ (1-T)=1-(1 : Mat L) ⊗ₖ T := by
      have h : (1 : Mat L) ⊗ₖ (1-T)=(1 : Mat L) ⊗ₖ (1 : Mat K)-(1 : Mat L) ⊗ₖ T := by ext i j; exact mul_sub _ _ _
      rw [h,one_kronecker_one]
    unfold Lf pull; simp only [eq,submatrix_sub,Pi.sub_apply,submatrix_one_equiv]
  have pos : (1 : Mat L).PosSemidef := Matrix.PosSemidef.one
  refine ⟨Lf T,⟨(pos.kronecker ht.1).submatrix _,diff ▸ (pos.kronecker ht.2).submatrix _⟩,?_⟩
  intro D hd A
  have prob (M : Mat K) : effectProb (Lf M) (pull e (D ⊗ₖ A))=effectProb M A := by
    unfold Lf pull effectProb
    rw [submatrix_mul_equiv,show ∀ B : Mat _, (B.submatrix e e).trace=B.trace from fun B => e.sum_comp (fun i => B i i)]
    rw [← mul_kronecker_mul,one_mul,trace_kronecker,hd.2,one_mul]
  exact ⟨prob T,diff ▸ prob (1-T)⟩

private theorem test_map {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    {J : Type*} (A : J → Mat I) (B : J → Mat K) (σ : Mat I) (τ : Mat K) (ε : ℝ)
    (move : ∀ T : Mat I, IsEffect T → ∃ G : Mat K, IsEffect G ∧ effectProb G τ=effectProb T σ ∧
      ∀ j,effectProb (1-G) (B j)=effectProb (1-T) (A j)) :
    testingBits (Set.range A) σ ε ≤ testingBits (Set.range B) τ ε := by
  unfold testingBits; apply iSup_le; intro T
  obtain ⟨G,hG,alt,null⟩ := move T.val T.property.1
  refine le_iSup_of_le ⟨G,hG,?_⟩ ?_
  · rintro _ ⟨j,rfl⟩; rw [null]; exact T.property.2 _ ⟨j,rfl⟩
  · simp only [alt,le_refl]
private theorem set_range {J K : Type*} (S : Set J) (f : J → K) :
    {x | ∃ j∈S,x=f j}=Set.range (fun j : S => f j.val) := by
  ext y; constructor
  · rintro ⟨j,hj,rfl⟩; exact ⟨⟨j,hj⟩,rfl⟩
  · rintro ⟨j,rfl⟩; exact ⟨j.val,j.property,rfl⟩

private theorem grouped_output (count : n+1=t+(m+1)*k) (Y : Mat (Reg r a t)) (X : Mat (Reg r a k)) (F : Maps a b) :
    output r (n+1) F (join (perm count) (family Y X))=pull (group count r b)
      (output r t F Y ⊗ₖ copies (m+1) (output r k F X)) := by
    calc
      _ = join (perm count) (fun j => output r (lengths k t j) F (family Y X j)) := join_output _ _ _
      _ = join (perm count) (family (output r t F Y) (output r k F X)) := by
        apply congrArg (join (perm count)); funext j; cases j <;> rfl
      _ = _ := grouped count _ _

private theorem pad_bits {R : Set (Maps a b)} {N : Maps a b} (h : Setting R N) (ε : ℝ)
    (count : n+1=t+(m+1)*k) (Y : Mat (Reg r a t)) (hY : IsDensityMatrix Y) (X : Mat (Reg r a k)) :
    testingBits {A | ∃ F ∈ R,A=copies (m+1) (output r k F X)} (copies (m+1) (output r k N X)) ε ≤
      testingBits {A | ∃ F ∈ R,A=output r (n+1) F (join (perm count) (family Y X))}
        (output r (n+1) N (join (perm count) (family Y X))) ε := by
  classical
  let Z := join (perm count) (family Y X)
  rw [set_range R (fun F => copies (m+1) (output r k F X)),set_range R (fun F => output r (n+1) F Z)]
  apply test_map; intro T ht
  obtain ⟨G,hG,prob⟩ := pad_effect (group count r b) T ht
  have out := grouped_output (b:=b) count Y X
  have probF (F : Maps a b) (ch : IsChannel F) := prob (output r t F Y) (ChannelOutputs.output_density r t F ch _ hY)
    (copies (m+1) (output r k F X))
  refine ⟨G,hG,?_,?_⟩
  · exact (congrArg (effectProb G) (out N)).trans (probF N h.2.2.2.2.2.2.1).1
  · intro F; exact (congrArg (effectProb (1-G)) (out F.val)).trans (probF F.val (h.2.2.2.2.2.1 _ F.property)).2


theorem pad_rate {R : Set (Maps a b)} {N : Maps a b} (h : Setting R N) (hr : 0<r) (hk : 0<k)
    (c : Correlation) (ε : ℝ) (count : n+1=t+(m+1)*k) :
    blockRate r R N k (admissible r a k c) m ε * ((k*(m+1):ℕ):ℝ≥0∞) / ((n+1:ℕ):ℝ≥0∞) ≤ arbitraryRate r R N c n ε := by
  classical
  obtain ⟨Y,hY⟩ := filler hr h.1 t c
  unfold blockRate arbitraryRate
  rw [ENNReal.div_mul_cancel (by exact_mod_cast (Nat.mul_pos hk (Nat.succ_pos m)).ne') (ENNReal.natCast_ne_top _)]
  apply ENNReal.div_le_div_right; apply iSup_le; intro X
  have fam (j : Option (Fin (m+1))) : family Y X.val j ∈ admissible r a (lengths k t j) c := by
    cases j with | none => exact hY | some i => exact X.property
  have hz := join_admissible (perm count) (family Y X.val) fam
  exact le_iSup_of_le ⟨_,hz⟩ (pad_bits h ε count Y hY.1 X.val)
end RegularStein
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Information100.P60 Filter Topology
open scoped ENNReal
namespace RegularStein
open ResolventDPI
variable {a b r : ℕ} {R : Set (Maps a b)} {N : Maps a b} {c : Correlation}
theorem block_lower (h : Setting R N) (hr : 0<r) {k : ℕ} (hk : 0<k) :
    finiteValue r R N k c ≤ arbitraryExponent r R N c := by
  let m (n : ℕ) := (n+1)/k-1
  let w (n : ℕ) := ((k*((n+1)/k):ℕ):ℝ≥0∞)/((n+1:ℕ):ℝ≥0∞)
  have tm : Tendsto m atTop atTop := (tendsto_sub_atTop_nat 1).comp ((Nat.tendsto_div_const_atTop hk.ne').comp (tendsto_add_atTop_nat 1))
  have tw : Tendsto w atTop (𝓝 1) := by
    have t := (tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_mod_div_atTop_nhds_zero_nat hk).comp (tendsto_add_atTop_nat 1))
    have t' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp t
    apply Tendsto.congr' (f₁:=fun n : ℕ => ENNReal.ofReal (1-(((n+1)%k:ℕ):ℝ)/((n+1:ℕ):ℝ)))
    · apply Eventually.of_forall; intro n
      have hn : 0 < ((n+1:ℕ):ℝ) := by positivity
      have rel : ((k*((n+1)/k):ℕ):ℝ)+(((n+1)%k:ℕ):ℝ)=((n+1:ℕ):ℝ) := by exact_mod_cast Nat.div_add_mod (n+1) k
      have eq : 1-(((n+1)%k:ℕ):ℝ)/((n+1:ℕ):ℝ)=((k*((n+1)/k):ℕ):ℝ)/((n+1:ℕ):ℝ) := by field_simp; linarith
      simp only [eq,ENNReal.ofReal_div_of_pos hn,ENNReal.ofReal_natCast,w]
    · simpa [Function.comp_def] using t'
  let bRate := blockRate r R N k (admissible r a k c)
  have each ε : liminf (fun i => bRate i ε) atTop ≤ liminf (fun n => arbitraryRate r R N c n ε) atTop := by
    have bound : (fun n => bRate (m n) ε*w n) ≤ᶠ[atTop] (fun n => arbitraryRate r R N c n ε) := by
      filter_upwards [eventually_ge_atTop k] with n hn
      have pos : 0<(n+1)/k := Nat.div_pos (by omega) hk
      have eq : m n+1=(n+1)/k := by dsimp [m]; omega
      have count : n+1=(n+1)%k+(m n+1)*k := by rw [eq,Nat.mul_comm,Nat.mod_add_div]
      simpa only [w,← eq,mul_div_assoc,bRate] using pad_rate h hr hk c ε count
    have z := ENNReal.le_liminf_mul (u:=fun n => bRate (m n) ε) (v:=w) (f:=atTop)
    rw [tw.liminf_eq,mul_one] at z
    exact (tm.liminf_le_liminf_comp (u:=fun i => bRate i ε)).trans (z.trans (liminf_le_liminf bound))
  have val := (finite_letter (r:=r) (c:=c) h hk).2.1
  rw [← val]; exact liminf_le_liminf (Eventually.of_forall each)

theorem regularized (h : Setting R N) (hr : 0<r) :
    HasSteinValue (arbitraryRate r R N c) (arbitraryExponent r R N c) ∧
    Tendsto (fun k => finiteValue r R N (k+1) c) atTop (𝓝 (arbitraryExponent r R N c)) ∧
    arbitraryExponent r R N c=⨆ k : ℕ,finiteValue r R N (k+1) c :=
  regularize_of_lower h (fun k => block_lower h hr (Nat.succ_pos k))
end RegularStein
end


noncomputable section

open scoped Matrix ComplexConjugate ENNReal

open Filter Topology

namespace QAlgorithms.Papers.Independent.Information100.P60

attribute [local instance] Classical.propDecidable Classical.decEq

/-- arxiv-2609.40355v1, PDF p.14, Sec.IV B: Eq.(37) restrictions and constrained regularization. -/
theorem _root_.solution {a b : ℕ} (R : Set (Maps a b)) (N : Maps a b)
    (h : Setting R N) :
    (∀ k, 0 < k → FiniteLetter a R N k .separable ∧ FiniteLetter 1 R N k .separable) ∧
    (∀ r ∈ ({1, a} : Set ℕ), ∀ c ∈ ({Correlation.separable, Correlation.product} : Set Correlation),
      HasSteinValue (arbitraryRate r R N c) (arbitraryExponent r R N c) ∧
      Tendsto (fun k => finiteValue r R N (k + 1) c) atTop (𝓝 (arbitraryExponent r R N c))) := by
  refine ⟨fun k hk => ⟨ResolventDPI.finite_letter h hk,ResolventDPI.finite_letter h hk⟩,?_⟩
  intro r hr c hc
  have pos : 0<r := by rcases hr with h1|ha <;> simp_all [Set.mem_singleton_iff,h.1]
  have reg := RegularStein.regularized (c:=c) h pos
  exact ⟨reg.1,reg.2.1⟩

end QAlgorithms.Papers.Independent.Information100.P60

end
