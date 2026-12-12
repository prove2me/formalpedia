-- Prove2me | solution 1 for HKOT23.FiniteSampler.rational_step_moment_gap
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-12T17:44:50.459517+00:00
-- url     : https://prove2.me/submissions/befd415c-2668-4c92-b339-7fcaf66da972

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
import Definitions.hex_68.hex_d1.Def_SKAlgorithm_Qudit_Model
import Theorems.hex_b0.hex_f5.Thm_HKOT23_FiniteSampler_balanced_moment_representation
import Theorems.hex_26.hex_4e.Thm_ConstGapCircuits_CG_invariantProjector_spec
import Theorems.hex_a8.hex_ba.Thm_ConstGapCircuits_CG_subgroupProjector_spec
import Theorems.hex_fd.hex_b3.Thm_ConstGapCircuits_unitary_chain_gap
import Theorems.hex_9a.hex_c5.Thm_HKOT23_FiniteSampler_rational_dense_special_unitary_gate_set
import Theorems.hex_53.hex_4f.Thm_HKOT23_FiniteSampler_rational_solovay_kitaev_words
import Theorems.hex_15.hex_7e.Thm_HKOT23_FiniteSampler_local_support_tensor
import Theorems.hex_01.hex_53.Thm_HKOT23_FiniteSampler_normalized_haar_reference
import Theorems.hex_a7.hex_84.Thm_HKOT23_FiniteSampler_balanced_moment_operator_norm_lipschitz
import Theorems.hex_ac.hex_bf.Thm_HKOT23_FiniteSampler_unitary_global_phase_balanced_moments
import Theorems.hex_fa.hex_a0.Thm_HKOT23_FiniteSampler_haar_average_equal_representation_images
import Theorems.hex_5b.hex_c5.Thm_HKOT23_FiniteSampler_matrix_projector_operator
import Theorems.hex_0f.hex_34.Thm_HKOT23_FiniteSampler_embed_rational_local_gate
import Theorems.hex_1e.hex_db.Thm_HKOT23_FiniteSampler_embedded_tensor_op_norm
import Theorems.hex_7d.hex_b8.Thm_HKOT23_FiniteSampler_special_unitary_phase_lift
import Theorems.hex_2b.hex_ad.Thm_HKOT23_FiniteSampler_unitary_representation_operators
import Theorems.hex_e8.hex_9e.Thm_HKOT23_FiniteSampler_padded_energy_gap
import Theorems.hex_bd.hex_18.Thm_HKOT23_FiniteSampler_labelled_local_energy
import Theorems.hex_94.hex_32.Thm_HKOT23_FiniteSampler_padded_gate_alphabet
import Theorems.hex_5f.hex_fa.Thm_HKOT23_FiniteSampler_special_unitary_tensor_embedding
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Mathlib
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 80000
open QAlgorithms QuantumLTF.Membership Matrix ContinuousLinearMap InnerProductSpace MeasureTheory HKOT23 HKOT23.FiniteSampler
open scoped Matrix.Norms.L2Operator ENNReal Kronecker
open ConstGapCircuits (SU localUnitary edgeSupport UnitaryRep invariantProjector subgroupProjector haarProbability haarOn)
noncomputable section
private def reindexUnitary {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) : Matrix.unitaryGroup I ℂ →* Matrix.unitaryGroup J ℂ where
  toFun := fun U => ⟨Matrix.reindex e e U.val, by
    rw [Matrix.mem_unitaryGroup_iff]
    have h : U.val*U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
    have Hstar : (Matrix.reindex e e U.val)ᴴ = Matrix.reindex e e U.valᴴ := by ext i j; rfl
    change (Matrix.reindex e e U.val)*(Matrix.reindex e e U.val)ᴴ = _
    rw [Hstar]
    change (Matrix.reindexRingEquiv ℂ e U.val)*(Matrix.reindexRingEquiv ℂ e U.valᴴ) = _
    rw [← map_mul,h,map_one]⟩
  map_one' := Subtype.ext ((Matrix.reindexRingEquiv ℂ e).map_one)
  map_mul' U V := Subtype.ext ((Matrix.reindexRingEquiv ℂ e).map_mul U.val V.val)

private theorem unitary_reindex_continuous {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) : Continuous (reindexUnitary e) := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  change Continuous (fun U : Matrix.unitaryGroup I ℂ => U.val (e.symm i) (e.symm j))
  exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)

private def suUnitary (b : ℕ) : SU b →* Matrix.unitaryGroup (ConstGapCircuits.Qubits b) ℂ where
  toFun := fun U => ⟨U.val,(Matrix.mem_specialUnitaryGroup_iff.mp U.property).1⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

private theorem reindex_le {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
    (e : I ≃ X) (A : Matrix I I ℂ) : ‖Matrix.reindex e e A‖ ≤ ‖A‖ := by
  let F := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) A
  let S := Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.reindex e e A)
  change ‖S‖ ≤ ‖T‖
  apply opNorm_le_bound _ (norm_nonneg _)
  intro x
  have H : S x = F (T (F.symm x)) := by
    apply WithLp.ofLp_injective 2
    funext j
    rw [Matrix.ofLp_toEuclideanCLM]
    change ((Matrix.reindex e e A) *ᵥ x.ofLp) j =
      (A *ᵥ (F.symm x).ofLp) (e.symm j)
    simp only [Matrix.mulVec, dotProduct,Matrix.reindex_apply,Matrix.submatrix_apply]
    apply Fintype.sum_equiv e.symm
    intro i
    congr 1
    simp only [F,LinearIsometryEquiv.piLpCongrLeft_symm,
      LinearIsometryEquiv.piLpCongrLeft_apply,Equiv.piCongrLeft',Equiv.symm_symm,
      Equiv.apply_symm_apply]
    change x i = x (e (e.symm i))
    rw [Equiv.apply_symm_apply]
  rw [H,LinearIsometryEquiv.norm_map]
  simpa only [LinearIsometryEquiv.norm_map] using T.le_opNorm (F.symm x)

private def bitCG (b : ℕ) : ConstGapCircuits.Qubits b ≃ Qubits b :=
  Equiv.arrowCongr (Equiv.refl _) finTwoEquiv
private def globalIdx (b : ℕ) := (bitCG b).trans (bitsEquivFin b)
private abbrev DS (q : ℕ) := Matrix.specialUnitaryGroup (Fin (2^q)) ℂ
private abbrev CX (b : ℕ) (S : Finset (Fin b)) := (↑(Sᶜ : Finset (Fin b)) : Set (Fin b)) → Fin 2

private theorem su_back {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (V : Matrix.specialUnitaryGroup J ℂ) :
    ∃ U : Matrix.specialUnitaryGroup I ℂ, Matrix.reindex e e U.val = V.val := by
  let W := reindexUnitary e.symm ⟨V.val,(Matrix.mem_specialUnitaryGroup_iff.mp V.property).1⟩
  have H : W.val.det = 1 := by
    change (Matrix.reindex e.symm e.symm V.val).det = 1
    rw [Matrix.det_reindex_self]
    exact (Matrix.mem_specialUnitaryGroup_iff.mp V.property).2
  refine ⟨⟨W.val,Matrix.mem_specialUnitaryGroup_iff.mpr ⟨W.property,H⟩⟩,?_⟩
  change Matrix.reindex e e (Matrix.reindex e.symm e.symm V.val) = _
  ext i j
  simp

private theorem phase_moment {d k : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (z : ℂ) (hz : z*star z=1) :
    tpeMomentMatrix (k:=k) (z • U) = tpeMomentMatrix (k:=k) U := by
  have h (x y : ℂ) : z*x*star (z*y) = x*star y := by
    rw [star_mul]
    calc
      _ = z*star z*(x*star y) := by ring
      _ = _ := by rw [hz,one_mul]
  ext i j
  simp only [tpeMomentMatrix,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,h]

private theorem edge_model {b q : ℕ} (S : Finset (Fin b)) (hS : S.card=q) :
    ∃ (e : Fin q ↪ Fin b) (F : DS q →* SU b),
      (∀ U, F U ∈ localUnitary S) ∧
      (∀ U, Matrix.reindex (bitCG b) (bitCG b) (F U).val =
        embedOp (Matrix.reindex (bitsEquivFin q).symm (bitsEquivFin q).symm U.val) e) ∧
      (∀ U : SU b, U ∈ localUnitary S → ∃ (V : DS q) (z : ℂ), z*star z=1 ∧
        ∀ W : DS q, ‖z • U.val - (F W).val‖ ≤ ‖V.val-W.val‖) := by
  classical
  obtain ⟨E,hE,hLoc⟩ := local_support_tensor b S
  let i : Fin q ≃ S := (Fintype.equivFinOfCardEq (by simpa using hS : Fintype.card S = q)).symm
  let e : Fin q ↪ Fin b := i.toEmbedding.trans (Function.Embedding.subtype _)
  let a : (S → Fin 2) ≃ Fin (2^q) :=
    (Equiv.arrowCongr i.symm finTwoEquiv).trans (bitsEquivFin q)
  let D : ConstGapCircuits.Qubits b ≃ Fin (2^q) × CX b S :=
    E.trans (a.prodCongr (Equiv.refl _))
  obtain ⟨F,_,hF⟩ := special_unitary_tensor_embedding D.symm
  have d1 (x) : (D x).1 = a (fun j => x j.1) := congrArg a (hE x).1
  have d2 (x) : (D x).2 = (fun j => x j.1) := (hE x).2
  refine ⟨e,F,?_,?_,?_⟩
  · intro U A hA
    obtain ⟨B,hB⟩ := hA
    have Bform : A = Matrix.reindex D.symm D.symm ((1 : Matrix (Fin (2^q)) (Fin (2^q)) ℂ) ⊗ₖ B) := by
      ext x y
      have eq : (D x).1 = (D y).1 ↔ ∀ j, j ∉ Sᶜ → x j = y j := by
        rw [d1,d1,a.injective.eq_iff]
        constructor
        · intro H j hj
          exact congrFun H ⟨j,by simpa using hj⟩
        · intro H
          funext j
          exact H _ (by simpa using j.property)
      rw [hB]
      change _ = (1 : Matrix (Fin (2^q)) (Fin (2^q)) ℂ) (D x).1 (D y).1 * B (D x).2 (D y).2
      rw [Matrix.one_apply,d2,d2]
      simp only [eq,ite_mul,one_mul,zero_mul]
      by_cases hp : ∀ j, j ∉ Sᶜ → x j = y j
      · rw [if_pos hp,if_pos hp]; rfl
      · rw [if_neg hp,if_neg hp]
    rw [hF,Bform]
    let r := Matrix.reindexRingEquiv ℂ D.symm
    change r (U.val ⊗ₖ 1) * r (1 ⊗ₖ B) = r (1 ⊗ₖ B) * r (U.val ⊗ₖ 1)
    rw [← map_mul,← map_mul,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
    simp
  · intro U
    ext x y
    let X := (bitCG b).symm x
    let Y := (bitCG b).symm y
    have he (j : Fin b) : j ∈ Set.range e ↔ j ∈ S := by
      constructor
      · rintro ⟨k,rfl⟩; exact (i k).property
      · intro hj; exact ⟨i.symm ⟨j,hj⟩,congrArg Subtype.val (i.apply_symm_apply ⟨j,hj⟩)⟩
    have eq : (D X).2 = (D Y).2 ↔ ∀ j, j ∉ Set.range e → x j=y j := by
      rw [d2,d2]
      constructor
      · intro H j hj
        have hh := congrFun H ⟨j,Finset.mem_compl.mpr (mt (he j).mpr hj)⟩
        exact finTwoEquiv.symm.injective hh
      · intro H
        funext j
        exact congrArg finTwoEquiv.symm (H _ (mt (he _).mp (Finset.mem_compl.mp j.property)))
    have idx (w : Qubits b) : (D ((bitCG b).symm w)).1 = bitsEquivFin q (w ∘ e) := by
      rw [d1]
      apply (bitsEquivFin q).injective.eq_iff.mpr
      funext j
      exact finTwoEquiv.apply_symm_apply _
    rw [hF]
    change U.val (D X).1 (D Y).1 * (1 : Matrix (CX b S) (CX b S) ℂ) (D X).2 (D Y).2 = _
    rw [Matrix.one_apply,idx,idx]
    simp only [eq,mul_ite,mul_one,mul_zero,embedOp,Matrix.of_apply]
    rfl
  · intro U hU
    obtain ⟨A,hA⟩ := hLoc U hU
    let B := reindexUnitary a A
    obtain ⟨z,V,hz,hV⟩ := special_unitary_phase_lift B
    refine ⟨V,z,hz,?_⟩
    intro W
    have eq : z • U.val - (F W).val =
        Matrix.reindex D.symm D.symm ((V.val-W.val) ⊗ₖ (1 : Matrix (CX b S) (CX b S) ℂ)) := by
      ext x y
      have H := congrArg (fun M => M (E x) (E y)) hA
      simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply] at H
      rw [hF,hV]
      change z * U.val x y - W.val (D x).1 (D y).1 * (1 : Matrix (CX b S) (CX b S) ℂ) (D x).2 (D y).2 =
        (z * A.val (a.symm (a (E x).1)) (a.symm (a (E y).1)) - W.val (D x).1 (D y).1) *
          (1 : Matrix (CX b S) (CX b S) ℂ) (D x).2 (D y).2
      rw [H,Equiv.symm_apply_apply,Equiv.symm_apply_apply,sub_mul,mul_assoc]
      rfl
    rw [eq]
    exact embedded_tensor_op_norm _ _

private abbrev Op (I : Type) [Fintype I] := EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I
private theorem integC {G E : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [NormedAddCommGroup E] {μ : Measure G} [IsFiniteMeasure μ]
    {f : G → E} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem full_local {b : ℕ} (g : SU b) : g ∈ localUnitary Finset.univ := by
  intro A h
  obtain ⟨B,hB⟩ := h
  let c := B (fun _ => 0) (fun _ => 0)
  have he (x : ConstGapCircuits.Qubits b) :
      (fun i : (↑((Finset.univ : Finset (Fin b))ᶜ) : Set (Fin b)) => x i.1) = fun _ => 0 := by
    funext i
    exact False.elim (Finset.mem_compl.mp i.property (Finset.mem_univ _))
  have hA : A = c • (1 : ConstGapCircuits.Mat b) := by
    ext x y
    rw [hB,Matrix.smul_apply,Matrix.one_apply]
    have HH : (∀ i, i ∉ (Finset.univ : Finset (Fin b))ᶜ → x i = y i) ↔ x=y := by
      simp [funext_iff]
    by_cases hxy : x=y
    · rw [if_pos (HH.mpr hxy),if_pos hxy,smul_eq_mul,mul_one]
      exact congrArg₂ B (he x) (he y)
    · rw [if_neg (mt HH.mp hxy),if_neg hxy,smul_zero]
  rw [hA,smul_mul_assoc,mul_smul_comm,mul_one,one_mul]

private theorem raw_chain {b n : ℕ} (S : Fin n → Finset (Fin b))
    (shape : (n=1 ∧ ∀ j, S j = Finset.univ) ∨
      (2 ≤ b ∧ ∃ h : n=b-1, ∀ j, S j = edgeSupport b (Fin.cast h j)))
    (ρ : UnitaryRep (SU b)) :
    ConstGapCircuits.opNorm (((n:ℂ)⁻¹ • ∑ j, subgroupProjector (localUnitary (S j)) ρ) -
      invariantProjector ρ) ≤ 1-1/((n:ℝ)*(9*2^45)) := by
  rcases shape with ⟨rfl,h⟩|⟨hb,rfl,h⟩
  · let Q := subgroupProjector (localUnitary (Finset.univ : Finset (Fin b))) ρ
    let P := invariantProjector ρ
    obtain ⟨_,hP,_,hInv⟩ := ConstGapCircuits.CG.invariantProjector_spec ρ
    obtain ⟨_,hQ,_,hSub⟩ := ConstGapCircuits.CG.subgroupProjector_spec
      (localUnitary (Finset.univ : Finset (Fin b))) ρ
    have pq : P*Q=Q := by
      apply Matrix.ext
      intro i j
      exact congrFun ((hInv (fun k => Q k j)).mpr (fun g =>
        funext fun k => congrArg (fun M => M k j)
          ((ConstGapCircuits.CG.subgroupProjector_spec (localUnitary Finset.univ) ρ).2.2.1 g (full_local g)))) i
    have qp : Q*P=P := by
      ext i j
      exact congrFun ((hSub (fun k => P k j)).mpr (fun g _ =>
        funext fun k => congrArg (fun M => M k j)
          ((ConstGapCircuits.CG.invariantProjector_spec ρ).2.2.1 g))) i
    have E : Q=P := by
      have H := congrArg Matrix.conjTranspose pq
      rw [Matrix.conjTranspose_mul,show Qᴴ=Q from hQ,show Pᴴ=P from hP,qp] at H
      exact H.symm
    simp only [h,Fin.sum_univ_one,Nat.cast_one,inv_one,one_smul]
    change ConstGapCircuits.opNorm (Q-P) ≤ _
    rw [E,sub_self]
    norm_num [ConstGapCircuits.opNorm]
  · simp only [h,Fin.cast_refl]
    rw [mul_comm ((b-1:ℕ):ℝ)]
    exact (ConstGapCircuits.unitary_chain_gap b hb ρ).1

private theorem chain_transfer {b n : ℕ} (S : Fin n → Finset (Fin b))
    (shape : (n=1 ∧ ∀ j, S j = Finset.univ) ∨
      (2 ≤ b ∧ ∃ h : n=b-1, ∀ j, S j = edgeSupport b (Fin.cast h j)))
    {I : Type} [Fintype I] [DecidableEq I]
    (R : SU b →* Matrix.unitaryGroup I ℂ) (hR : Continuous R)
    (T : SU b →* Op I) (hT : ∀ g, T g = Matrix.toEuclideanCLM (𝕜 := ℂ) (R g).val) :
    let P := ∫ g, T g ∂haarProbability
    let Q := fun j => ∫ g, T g ∂haarOn (localUnitary (S j))
    P.IsSymmetric ∧ P*P=P ∧ ‖1-P‖ ≤ 1 ∧ (∀ g, T g*P=P) ∧
    (∀ i, (Q i).IsSymmetric) ∧ (∀ i, Q i*Q i=Q i) ∧
    (∀ i, ∀ g ∈ localUnitary (S i), T g*Q i=Q i) ∧
    ‖((n:ℂ)⁻¹ • ∑ i, Q i)-P‖ ≤ 1-1/((n:ℝ)*(9*2^45)) := by
  let e := Fintype.equivFin I
  let ρ : UnitaryRep (SU b) :=
    ⟨Fintype.card I,(reindexUnitary e).comp R,(unitary_reindex_continuous e).comp hR⟩
  let r : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ ≃ₐ[ℂ] Matrix I I ℂ :=
    Matrix.reindexAlgEquiv ℂ ℂ e.symm
  let F := r.trans (Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ)).toAlgEquiv
  have act (g : SU b) : T g = F (ρ.hom g).val := by
    rw [hT]
    change _ = Matrix.toEuclideanCLM (𝕜:=ℂ) (Matrix.reindex e.symm e.symm (Matrix.reindex e e (R g).val))
    simp
  have mean (μ : Measure (SU b)) [IsFiniteMeasure μ] :
      (∫ g, T g ∂μ) = F (ConstGapCircuits.moment μ ρ) := by
    simp_rw [act]
    exact F.toLinearMap.toContinuousLinearMap.integral_comp_comm
      (integC (continuous_subtype_val.comp ρ.continuous_hom))
  have spec (M : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) (hM : M*M=M) (hh : M.IsHermitian) :
      (F M).IsSymmetric ∧ F M*F M=F M ∧ ‖1-F M‖ ≤ 1 := by
    have hs : (r M).IsHermitian := by
      change r Mᴴ = r M
      rw [show Mᴴ=M from hh]
    have hh2 : r M * r M = r M := by rw [← map_mul,hM]
    have ht := matrix_projector_operator (r M) hs hh2
    let B := Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ) (r M)
    have hFM : F M = B := rfl
    rw [hFM]
    exact ht
  intro P Q
  have ep : P = F (invariantProjector ρ) := mean _
  have eq (i) : Q i = F (subgroupProjector (localUnitary (S i)) ρ) := mean _
  obtain ⟨hp,hh,hfix,_⟩ := ConstGapCircuits.CG.invariantProjector_spec ρ
  have hp' := spec _ hp hh
  have hq (i) := ConstGapCircuits.CG.subgroupProjector_spec (localUnitary (S i)) ρ
  simp only [ep,eq]
  refine ⟨hp'.1,hp'.2.1,hp'.2.2,?_,fun i => (spec _ (hq i).1 (hq i).2.1).1,
    fun i => (spec _ (hq i).1 (hq i).2.1).2.1,?_,?_⟩
  · intro g
    rw [act,← map_mul,hfix]
  · intro i g hg
    rw [act,← map_mul,(hq i).2.2.1 g hg]
  · have H := raw_chain S shape ρ
    let M := (n:ℂ)⁻¹ • ∑ i, subgroupProjector (localUnitary (S i)) ρ
    rw [← map_sum,← map_smul,← map_sub]
    change ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (r (M-invariantProjector ρ))‖ ≤ _
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    unfold ConstGapCircuits.opNorm at H
    rw [Matrix.l2_opNorm_toEuclideanCLM] at H
    exact (reindex_le e.symm _).trans H

private def vGlob (b : ℕ) := (reindexUnitary (globalIdx b)).comp (suUnitary b)

private theorem haar_model (b s : ℕ) (H : IncoherentPurity.Adaptive.HaarBasis (2^b))
    [IsProbabilityMeasure (haarReferenceLaw H)] [Measure.IsMulLeftInvariant (haarReferenceLaw H)] :
    let I := MomentIndex (2^b) s
    ∃ (R : SU b →* Matrix.unitaryGroup I ℂ) (T : SU b →* Op I)
      (u : SU b → EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ I),
      Continuous R ∧ Continuous T ∧
      (∀ g, T g = Matrix.toEuclideanCLM (𝕜:=ℂ) (R g).val) ∧
      (∀ g, (u g).toContinuousLinearMap = T g) ∧
      (∀ g x y, inner ℂ (T g x) y = inner ℂ x (T g⁻¹ y)) ∧
      (∀ g, T g = unitaryMomentMap (2^b) s (vGlob b g)) ∧
      (∫ g, T g ∂haarProbability) = averagedMoment (2^b) s (haarReferenceLaw H) := by
  intro I
  obtain ⟨A,hA,hval⟩ := balanced_moment_representation (2^b) s
  obtain ⟨B,U,hB,hu,hadj⟩ := unitary_representation_operators A hA
  have hc : Continuous (suUnitary b) := continuous_induced_rng.mpr continuous_subtype_val
  have hv : Continuous (vGlob b) := (unitary_reindex_continuous _).comp hc
  let T := B.comp (vGlob b)
  have ht : Continuous T := hB.comp hv
  have hb (g) : B g = unitaryMomentMap (2^b) s g := by
    rw [(hu g).1,hval]; rfl
  refine ⟨A.comp (vGlob b),T,U ∘ vGlob b,hA.comp hv,ht,fun g => (hu _).1,
    fun g => (hu _).2,?_,fun g => hb _,?_⟩
  · intro g x y
    simp only [T,MonoidHom.comp_apply,map_inv]
    exact hadj _ _ _
  · have image : Set.range T = Set.range B := by
      ext t
      constructor
      · rintro ⟨g,rfl⟩
        exact ⟨vGlob b g,rfl⟩
      · rintro ⟨g,rfl⟩
        obtain ⟨V,hV⟩ := unitary_global_phase_balanced_moments (2^b) (by positivity) g
        obtain ⟨W,hW⟩ := su_back (globalIdx b) V
        refine ⟨W,?_⟩
        change B (vGlob b W) = B g
        rw [hb,hb]
        unfold unitaryMomentMap
        change Matrix.toEuclideanCLM (𝕜:=ℂ) (tpeMomentMatrix (k:=s) (Matrix.reindex (globalIdx b) (globalIdx b) W.val)) = _
        rw [hW,hV]
    letI : Measure.IsHaarMeasure (haarProbability (G:=SU b)) := by
      unfold haarProbability
      infer_instance
    letI : Measure.IsMulRightInvariant (haarProbability (G:=SU b)) := by
      constructor
      intro g
      symm
      apply (Measure.haarMeasure_eq_iff _ _).mpr
      change Measure.map (fun x => x*g) (haarProbability (G:=SU b)) Set.univ = 1
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]
    rw [haar_average_equal_representation_images haarProbability (haarReferenceLaw H) T B
      (integC ht) (integC hB) image]
    simp_rw [hb]
    rfl

private theorem closeMoment {b s p : ℕ} (hs : s ≤ p) (U V : SU b) (z : ℂ)
    (hz : z*star z=1) (h : ‖z • U.val-V.val‖ ≤ 1/(4*((p:ℝ)+1))) :
    ‖unitaryMomentMap (2^b) s (vGlob b U) - unitaryMomentMap (2^b) s (vGlob b V)‖ ≤ 1/2 := by
  let A := (vGlob b U).val
  let B := (vGlob b V).val
  have ha : ‖A‖ = 1 := CStarRing.norm_of_mem_unitary (vGlob b U).property
  have hb : ‖B‖ = 1 := CStarRing.norm_of_mem_unitary (vGlob b V).property
  have hzn : ‖z‖=1 := by
    have H := congrArg norm hz
    rw [norm_mul,norm_star,norm_one] at H
    nlinarith [norm_nonneg z]
  have hDiff : ‖z • A-B‖ ≤ 1/(4*((p:ℝ)+1)) :=
    (reindex_le (globalIdx b) (z • U.val-V.val)).trans h
  unfold unitaryMomentMap
  rw [← map_sub,Matrix.l2_opNorm_toEuclideanCLM]
  change ‖tpeMomentMatrix (k:=s) A - tpeMomentMatrix (k:=s) B‖ ≤ _
  rw [← phase_moment A z hz]
  refine (balanced_moment_operator_norm_lipschitz _ s _ _ (by rw [norm_smul,hzn,ha,one_mul]) hb.le).trans ?_
  refine (mul_le_mul_of_nonneg_left hDiff (by positivity : 0 ≤ (2:ℝ)*↑(s+1:ℕ))).trans ?_
  have hsp : (s:ℝ) ≤ p := by exact_mod_cast hs
  push_cast
  field_simp
  <;> linarith

private theorem edge_energy {b L : ℕ} {I J : Type} [Fintype I] [Fintype J]
    (K : ClosedSubgroup (SU b)) (v : J → SU b) (hv : ∀ j, v j ∈ K)
    (T : SU b →* Op I) (ht : Continuous T)
    (u : SU b → EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ I)
    (hu : ∀ g, (u g).toContinuousLinearMap = T g)
    (approx : ∀ g ∈ K, ∃ l : List J, l.length ≤ L ∧ ‖T g-T (l.map v).prod‖ ≤ 1/2) :
    let Q := ∫ g, T g ∂haarOn K
    Q*Q=Q → (∀ g ∈ K, T g*Q=Q) →
    ∀ x, ‖x-Q x‖^2 ≤ 4*(L:ℝ)^2*∑ j, ‖u (v j) x-x‖^2 := by
  intro Q hQ hfix
  let f : K →* SU b := K.toSubgroup.subtype
  let w : J → K := fun j => ⟨v j,hv j⟩
  have hc : Continuous f := continuous_subtype_val
  have h (g : SU b) (x : EuclideanSpace ℂ I) : u g x = T g x := DFunLike.congr_fun (hu g) x
  have hm : Q = ∫ g : K, T (f g) ∂haarProbability := by
    exact integral_map hc.measurable.aemeasurable ht.aestronglyMeasurable
  apply labelled_local_energy (haarProbability (G:=K)) Q hQ (T.comp f) (u ∘ f)
    (fun g => hu _) w L
  · intro x
    simp only [Function.comp_apply,h]
    exact integC ((ht.comp hc).clm_apply continuous_const)
  · intro x
    rw [hm]
    simp only [Function.comp_apply,h]
    exact (ContinuousLinearMap.integral_apply (integC (ht.comp hc)) x).symm
  · intro j x
    change u (v j) (Q x) = _
    rw [h]
    exact DFunLike.congr_fun (hfix _ (hv j)) x
  · intro g
    obtain ⟨l,hl,e⟩ := approx g.val g.property
    refine ⟨l,hl,?_⟩
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,map_list_prod,List.map_map]
    exact e

private theorem fixed_right {G I : Type} [Group G] [Fintype I]
    (T : G →* Op I) (P : Op I) (hs : P.IsSymmetric)
    (hadj : ∀ g x y, inner ℂ (T g x) y = inner ℂ x (T g⁻¹ y))
    (hf : ∀ g, T g*P=P) (g : G) : P*T g=P := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  change inner ℂ (P (T g x)) y = inner ℂ (P x) y
  have h : T g⁻¹ (P y) = P y := DFunLike.congr_fun (hf g⁻¹) y
  refine (hs (T g x) y).trans ?_
  change inner ℂ (T g x) (P y) = _
  rw [hadj,h]
  exact (hs x y).symm

private def RatGate {q : ℕ} (U : DS q) : Prop :=
  ∃ A : Section5IntegerMatrix (2^q), A.Bounded 5 ∧ U.val = (5:ℂ)⁻¹ • A.toRational.toComplex

private theorem ratOne (q : ℕ) : RatGate (1 : DS q) := by
  let A : Section5IntegerMatrix (2^q) := ⟨Matrix.of fun i j => if i=j then 5 else 0,0⟩
  refine ⟨A,⟨?_,?_⟩,?_⟩
  · intro i j
    by_cases h : i=j <;> simp [A,h]
  · simp [A]
  · change (1 : Matrix (Fin (2^q)) (Fin (2^q)) ℂ) = _
    ext i j
    by_cases h : i=j <;> norm_num [A,h,Matrix.one_apply,Section5IntegerMatrix.toRational,
      Section5RationalMatrix.toComplex]

private structure Alphabet (q : ℕ) where
  J : Type
  ft : Fintype J
  ne : Nonempty J
  v : J → DS q
  inv : Equiv.Perm J
  inverse : ∀ j, v (inv j) = (v j)⁻¹
  rat : ∀ j, RatGate (v j)
  C : ℝ
  pos : 0 < C
  approx : ∀ p : ℕ, ∃ L : ℕ, 0 < L ∧ (L:ℝ) ≤ C*((p:ℝ)+1)^4 ∧
    ∀ U : DS q, ∃ l : List J, l.length ≤ L ∧ ‖U.val-((l.map v).prod).val‖ ≤ 1/(4*((p:ℝ)+1))

private theorem alph (q : ℕ) (hq : 1 ≤ q) : Nonempty (Alphabet q) := by
  classical
  have dense (d : ℕ) (hd : 2 ≤ d) :
      ∃ S : Finset (Matrix.specialUnitaryGroup (Fin d) ℂ),
        (∀ U ∈ S, U⁻¹ ∈ S) ∧ Dense ((Subgroup.closure (S:Set (Matrix.specialUnitaryGroup (Fin d) ℂ))) :
          Set (Matrix.specialUnitaryGroup (Fin d) ℂ)) ∧ ∀ U ∈ S, ∃ A : Section5IntegerMatrix d,
            A.Bounded 5 ∧ U.val = (5:ℂ)⁻¹ • A.toRational.toComplex := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
    exact rational_dense_special_unitary_gate_set k
  obtain ⟨S,hi,hd,hr⟩ := dense (2^q) (by exact Nat.le_self_pow (by omega) _)
  obtain ⟨C,hC,h⟩ := rational_solovay_kitaev_words S hi hd
  let f : S → S := fun u => ⟨u.val⁻¹,hi _ u.property⟩
  let inv : Equiv.Perm S := ⟨f,f,fun _ => Subtype.ext (inv_inv _),fun _ => Subtype.ext (inv_inv _)⟩
  let v : Option S → DS q := fun j => j.elim 1 Subtype.val
  refine ⟨⟨Option S,inferInstance,inferInstance,v,Equiv.optionCongr inv,?_,?_,C+1,by positivity,?_⟩⟩
  · intro j
    cases j with
    | none => exact (inv_one).symm
    | some j => rfl
  · intro j
    cases j with
    | none => exact ratOne q
    | some j => exact hr _ j.property
  · intro p
    obtain ⟨L,hL,hU⟩ := h p
    refine ⟨L+1,by omega,?_,?_⟩
    · have h1 : 1 ≤ ((p:ℝ)+1)^4 := one_le_pow₀ (by simp)
      push_cast
      linarith
    · intro U
      obtain ⟨l,hl,hm,he⟩ := hU U
      let g : {u // u ∈ l} → Option S := fun u => some ⟨u.val,hm _ u.property⟩
      have hh : (l.attach.map g).map v = l := by
        rw [List.map_map]
        exact List.attach_map_subtype_val l
      refine ⟨l.attach.map g,by simp; omega,?_⟩
      rw [hh]
      exact he.le

private def GoodGate {b : ℕ} (U : SU b) : Prop :=
    ∃ (q : ℕ) (e : Fin q ↪ Fin b) (A : Matrix.unitaryGroup (Qubits q) ℂ),
      q ≤ 2 ∧ Matrix.reindex (bitCG b) (bitCG b) U.val = embedOp A.val e ∧
      (∀ i j, ∃ re im : Fin 11, A.val i j = ((re.val:ℂ)-5+((im.val:ℂ)-5)*Complex.I)/5) ∧
      ∃ B : Section5IntegerMatrix (2^b), B.Bounded 5 ∧
        (vGlob b U).val = (5:ℂ)⁻¹ • B.toRational.toComplex

private theorem good {q b : ℕ} (hq : q ≤ 2) (e : Fin q ↪ Fin b) (V : DS q) (hV : RatGate V)
    (U : SU b) (hU : Matrix.reindex (bitCG b) (bitCG b) U.val =
      embedOp (Matrix.reindex (bitsEquivFin q).symm (bitsEquivFin q).symm V.val) e) : GoodGate U := by
  obtain ⟨A,hA,hv⟩ := hV
  let M := reindexUnitary (bitsEquivFin q).symm ⟨V.val,(Matrix.mem_specialUnitaryGroup_iff.mp V.property).1⟩
  have hM : Matrix.reindex (bitsEquivFin q) (bitsEquivFin q) M.val = (5:ℂ)⁻¹ • A.toRational.toComplex := by
    rw [← hv]
    change Matrix.reindex _ _ (Matrix.reindex (bitsEquivFin q).symm (bitsEquivFin q).symm V.val) = _
    simp
  refine ⟨q,e,M,hq,hU,?_,?_⟩
  · intro i j
    let x := bitsEquivFin q i
    let y := bitsEquivFin q j
    have hc (z : ℤ) (hz : |z| ≤ 5) : ∃ t : Fin 11, (t.val:ℂ)-5 = z := by
      obtain ⟨h1,h2⟩ := abs_le.mp hz
      refine ⟨⟨(z+5).toNat,by omega⟩,?_⟩
      have H : ((z+5).toNat:ℤ)-5=z := by omega
      exact_mod_cast H
    obtain ⟨r,hr⟩ := hc _ (hA.1 x y)
    obtain ⟨t,ht⟩ := hc _ (hA.2 x y)
    refine ⟨r,t,?_⟩
    rw [hr,ht]
    change V.val x y = _
    rw [hv]
    simp only [Matrix.smul_apply,smul_eq_mul,Section5IntegerMatrix.toRational,
      Section5RationalMatrix.toComplex,Rat.cast_intCast,div_eq_mul_inv,mul_comm]
  · obtain ⟨B,hB,he⟩ := embed_rational_local_gate e M.val A hA hM
    refine ⟨B,hB,?_⟩
    change Matrix.reindex (bitsEquivFin b) (bitsEquivFin b)
      (Matrix.reindex (bitCG b) (bitCG b) U.val) = _
    rw [hU]
    exact he

private theorem step_bound {b n N L s : ℕ} (hn : 0<n) (hN : 0<N) (hL : 0<L)
    (S : Fin n → Finset (Fin b))
    (shape : (n=1 ∧ ∀ j, S j = Finset.univ) ∨
      (2 ≤ b ∧ ∃ h : n=b-1, ∀ j, S j = edgeSupport b (Fin.cast h j)))
    {J : Type} [Fintype J] (emb : Fin n × J ↪ Fin N) (τ : Equiv.Perm (Fin N))
    (w : Fin N → SU b) (inv : ∀ j, w (τ j) = (w j)⁻¹)
    (idle : ∀ j, j ∉ Set.range emb → w j=1)
    (half : 2*Fintype.card (Fin n × J) ≤ N)
    (hv : ∀ i j, w (emb (i,j)) ∈ localUnitary (S i))
    (H : IncoherentPurity.Adaptive.HaarBasis (2^b))
    [IsProbabilityMeasure (haarReferenceLaw H)] [Measure.IsMulLeftInvariant (haarReferenceLaw H)]
    (approx : ∀ i, ∀ g ∈ localUnitary (S i), ∃ l : List J, l.length ≤ L ∧
      ‖unitaryMomentMap (2^b) s (vGlob b g) -
        unitaryMomentMap (2^b) s (vGlob b (l.map (fun j => w (emb (i,j)))).prod)‖ ≤ 1/2) :
    let A := (N:ℝ)⁻¹ • ∑ j, unitaryMomentMap (2^b) s (vGlob b (w j))
    let P := averagedMoment (2^b) s (haarReferenceLaw H)
    A*P=P ∧ P*A=P ∧ P*P=P ∧ ‖1-P‖ ≤ 1 ∧ ‖A-P‖ ≤ 1-(8*(N:ℝ)*L^2*(9*2^45))⁻¹ := by
  obtain ⟨R,T,u,hR,ht,hr,hu,hadj,he,hmean⟩ := haar_model b s H
  obtain ⟨hs,hpp,hc,hfix,hqs,hqq,hqfix,hgap⟩ := chain_transfer S shape R hR T hr
  let Q := fun i => ∫ g, T g ∂haarOn (localUnitary (S i))
  let P := ∫ g, T g ∂haarProbability
  let V := fun j => u (w j)
  let A := (N:ℂ)⁻¹ • ∑ j, (V j).toContinuousLinearMap
  have ha : (N:ℝ)⁻¹ • ∑ j, unitaryMomentMap (2^b) s (vGlob b (w j)) = A := by
    simp only [A,V,hu,he]
    rw [← IsScalarTower.algebraMap_smul ℂ ((N:ℝ)⁻¹),map_inv₀,map_natCast]
  have hN0 : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have ap : A*P=P := by
    simp only [A,V,hu,smul_mul_assoc,Finset.sum_mul]
    have h (j) : T (w j)*P=P := hfix _
    simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ hN0]
  have pa : P*A=P := by
    simp only [A,V,hu,mul_smul_comm,Finset.mul_sum]
    have h (j) : P*T (w j)=P := fixed_right T P hs hadj hfix _
    simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ hN0]
  dsimp only
  rw [ha,← hmean]
  refine ⟨ap,pa,hpp,hc,?_⟩
  have hV (j x) : V j x = T (w j) x := DFunLike.congr_fun (hu _) x
  refine padded_energy_gap hn hN hL emb V τ ?_ ?_ half Q P hs hpp hc hqs hqq hgap ?_ ap pa
  · intro j x y
    rw [hV,hV,inv,hadj]
  · intro j hj x
    rw [hV,idle _ hj,map_one]; rfl
  · intro i
    refine edge_energy (localUnitary (S i)) (fun j => w (emb (i,j))) (hv i) T ht u hu ?_ (hqq i) (hqfix i)
    intro g hg
    obtain ⟨l,hl,e⟩ := approx i g hg
    refine ⟨l,hl,?_⟩
    rw [he,he]
    exact e

private theorem build_walk {q b n : ℕ} (a : Alphabet q) (hq : q ≤ 2) (hn : 0<n)
    (S : Fin n → Finset (Fin b)) (hS : ∀ i, (S i).card=q)
    (shape : (n=1 ∧ ∀ j, S j = Finset.univ) ∨
      (2 ≤ b ∧ ∃ h : n=b-1, ∀ j, S j = edgeSupport b (Fin.cast h j)))
    (p : ℕ) (H : IncoherentPurity.Adaptive.HaarBasis (2^b))
    [IsProbabilityMeasure (haarReferenceLaw H)] [Measure.IsMulLeftInvariant (haarReferenceLaw H)] :
    ∃ (h L : ℕ) (w : Fin (2^h) → SU b),
      2^h ≤ 4*(n*@Fintype.card a.J a.ft) ∧ 0 < L ∧ (L:ℝ) ≤ a.C*((p:ℝ)+1)^4 ∧
      (∀ j, GoodGate (w j)) ∧ ∀ s : ℕ, s ≤ p →
        let A := ((2^h:ℕ):ℝ)⁻¹ • ∑ j, unitaryMomentMap (2^b) s (vGlob b (w j))
        let P := averagedMoment (2^b) s (haarReferenceLaw H)
        A*P=P ∧ P*A=P ∧ P*P=P ∧ ‖1-P‖ ≤ 1 ∧
          ‖A-P‖ ≤ 1-(8*((2^h:ℕ):ℝ)*L^2*(9*2^45))⁻¹ := by
  classical
  letI : Fintype a.J := a.ft
  letI : Nonempty a.J := a.ne
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  choose e F mem eq near using fun i => edge_model (S i) (hS i)
  let inv := (Equiv.refl (Fin n)).prodCongr a.inv
  obtain ⟨h,E,σ,half,upper,hinv,hidle⟩ := padded_gate_alphabet (Fin n × a.J) inv
  let idx := bitsEquivFin h
  let emb := E.trans idx.toEmbedding
  let τ := idx.symm.trans (σ.trans idx)
  let v : Fin n × a.J → SU b := fun t => F t.1 (a.v t.2)
  let w : Fin (2^h) → SU b := Function.extend emb v (fun _ => 1)
  have act (t) : w (emb t) = v t := emb.injective.extend_apply _ _ _
  have idle (j) (hj : j ∉ Set.range emb) : w j=1 := Function.extend_apply' _ _ _ hj
  have invW (j) : w (τ j) = (w j)⁻¹ := by
    by_cases hj : j ∈ Set.range emb
    · obtain ⟨t,rfl⟩ := hj
      have et : τ (emb t) = emb (inv t) := by
        change idx (σ (idx.symm (idx (E t)))) = idx (E (inv t))
        rw [Equiv.symm_apply_apply,hinv]
      rw [et,act,act]
      change F t.1 (a.v (a.inv t.2)) = (F t.1 (a.v t.2))⁻¹
      rw [a.inverse,map_inv]
    · have hnot : idx.symm j ∉ Set.range E := by
        rintro ⟨t,ht⟩
        exact hj ⟨t,(congrArg idx ht).trans (idx.apply_symm_apply j)⟩
      change w (idx (σ (idx.symm j))) = _
      rw [hidle _ hnot,Equiv.apply_symm_apply,idle _ hj,inv_one]
  obtain ⟨L,hL,hup,hword⟩ := a.approx p
  refine ⟨h,L,w,by simpa only [Fintype.card_prod,Fintype.card_fin] using upper,hL,hup,?_,?_⟩
  · intro j
    by_cases hj : j ∈ Set.range emb
    · obtain ⟨⟨i,k⟩,rfl⟩ := hj
      rw [act]
      exact good hq (e i) (a.v k) (a.rat k) _ (eq i _)
    · let i : Fin n := ⟨0,hn⟩
      rw [idle _ hj,← (F i).map_one]
      exact good hq (e i) 1 (ratOne q) _ (eq i _)
  · intro s hs
    refine step_bound hn (Nat.two_pow_pos h) hL S shape emb τ w invW idle half ?_ H ?_
    · intro i j
      rw [act]
      exact mem i _
    · intro i g hg
      obtain ⟨U,z,hz,hclose⟩ := near i g hg
      obtain ⟨l,hl,hw⟩ := hword U
      refine ⟨l,hl,closeMoment hs _ _ z hz ?_⟩
      have hprod : (l.map (fun j => w (emb (i,j)))).prod = F i (l.map a.v).prod := by
        rw [map_list_prod,List.map_map]
        simp only [Function.comp_def,act,v]
      rw [hprod]
      exact (hclose _).trans hw

private def price {q : ℕ} (a : Alphabet q) : ℝ :=
  4*(@Fintype.card a.J a.ft:ℝ) + 8*(4*(@Fintype.card a.J a.ft:ℝ))*a.C^2*(9*2^45)

private theorem choose_edges (a₁ : Alphabet 1) (a₂ : Alphabet 2) (b : ℕ) (hb : 1 ≤ b) :
    ∃ (q n : ℕ) (a : Alphabet q) (S : Fin n → Finset (Fin b)),
      q ≤ 2 ∧ 0 < n ∧ n ≤ b ∧ (∀ i, (S i).card=q) ∧
      price a ≤ max (price a₁) (price a₂) ∧
      ((n=1 ∧ ∀ j, S j = Finset.univ) ∨
      (2 ≤ b ∧ ∃ h : n=b-1, ∀ j, S j = edgeSupport b (Fin.cast h j))) := by
  by_cases h : b=1
  · subst b
    exact ⟨1,1,a₁,fun _ => Finset.univ,by decide,by decide,le_rfl,by simp,
      le_max_left _ _,Or.inl ⟨rfl,fun _ => rfl⟩⟩
  · refine ⟨2,b-1,a₂,edgeSupport b,le_rfl,by omega,by omega,?_,le_max_right _ _,
      Or.inr ⟨by omega,rfl,fun _ => rfl⟩⟩
    intro i
    unfold edgeSupport
    apply Finset.card_pair
    intro he
    have := congrArg Fin.val he
    simp at this

private theorem prices {q n b h L p : ℕ} (a : Alphabet q) (C : ℝ)
    (hc : price a ≤ C) (hn : n ≤ b) (hu : 2^h ≤ 4*(n*@Fintype.card a.J a.ft))
    (hl : (L:ℝ) ≤ a.C*((p:ℝ)+1)^4) :
    (2:ℝ)^h ≤ C*((b:ℝ)+1)^8 ∧
    8*((2^h:ℕ):ℝ)*L^2*(9*2^45) ≤ C*((b:ℝ)+1)^8*((p:ℝ)+1)^8 := by
  let r := (@Fintype.card a.J a.ft:ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have h1 : 4*r ≤ C := le_trans (le_add_of_nonneg_right (by unfold price at hc; positivity)) hc
  have h2 : 8*(4*r)*a.C^2*(9*2^45) ≤ C :=
    le_trans (le_add_of_nonneg_left (by positivity)) hc
  have hb : (n:ℝ) ≤ ((b:ℝ)+1)^8 := by
    have h' : (n:ℝ) ≤ b := by exact_mod_cast hn
    exact (h'.trans (by linarith : (b:ℝ) ≤ b+1)).trans
      (le_self_pow₀ (by simp) (by decide : (8:ℕ) ≠ 0))
  have hN : ((2^h:ℕ):ℝ) ≤ 4*r*((b:ℝ)+1)^8 := by
    have hh : ((2^h:ℕ):ℝ) ≤ 4*((n:ℝ)*r) := by dsimp [r]; exact_mod_cast hu
    exact hh.trans (by rw [mul_comm (n:ℝ),← mul_assoc]; gcongr)
  constructor
  · have hh := hN.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
    simpa using hh
  · calc
      _ ≤ 8*(4*r*((b:ℝ)+1)^8)*(a.C*((p:ℝ)+1)^4)^2*(9*2^45) := by gcongr
      _ = 8*(4*r)*a.C^2*(9*2^45)*((b:ℝ)+1)^8*((p:ℝ)+1)^8 := by ring
      _ ≤ _ := by gcongr
open Classical in
theorem solution :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ k : ℕ, ∀ b : ℕ, 1 ≤ b → ∀ p : ℕ,
      let d : ℕ := 2^b
      ∃ (h₀ : ℕ) (g : Qubits h₀ → Matrix.unitaryGroup (Qubits b) ℂ)
        (num : Qubits h₀ → Section5IntegerMatrix d)
        (v : Qubits h₀ → Matrix.unitaryGroup (Fin d) ℂ)
        (H : IncoherentPurity.Adaptive.HaarBasis d) (δ : ℝ),
        (2:ℝ)^h₀ ≤ C*(b+1)^k ∧
        0 < δ ∧ δ ≤ 1 ∧ δ⁻¹ ≤ C*(b+1)^k*(p+1)^k ∧
        (∀ w, (num w).Bounded 5) ∧
        (∀ w, ∃ (q : ℕ) (e : Fin q ↪ Fin b) (A : Matrix.unitaryGroup (Qubits q) ℂ),
          q ≤ 2 ∧ (g w).val = embedOp A.val e ∧
          ∀ i j, ∃ re im : Fin 11, A.val i j = ((re.val:ℂ)-5+((im.val:ℂ)-5)*Complex.I)/5) ∧
        (∀ w, (v w).val = Matrix.reindex (bitsEquivFin b) (bitsEquivFin b) (g w).val ∧
          (v w).val = (5:ℂ)⁻¹ • (num w).toRational.toComplex) ∧
        ∀ s : ℕ, s ≤ p →
          let A := (Fintype.card (Qubits h₀):ℝ)⁻¹ • ∑ w, unitaryMomentMap d s (v w)
          let P := averagedMoment d s (haarReferenceLaw H)
          A*P=P ∧ P*A=P ∧ P*P=P ∧ ‖1-P‖ ≤ 1 ∧ ‖A-P‖ ≤ 1-δ := by

  classical
  obtain ⟨a₁⟩ := alph 1 le_rfl
  obtain ⟨a₂⟩ := alph 2 (by decide)
  let C := max 1 (max (price a₁) (price a₂))
  refine ⟨C,le_max_left _ _,8,?_⟩
  intro b hb p d
  obtain ⟨q,n,a,S,hq,hn,hnb,hS,hprice,hshape⟩ := choose_edges a₁ a₂ b hb
  obtain ⟨H,_,hprob,hleft⟩ := normalized_haar_reference (2^b)
  letI : IsProbabilityMeasure (haarReferenceLaw H) := hprob
  letI : Measure.IsMulLeftInvariant (haarReferenceLaw H) := hleft
  obtain ⟨h,L,w,hN,hL,hup,hGood,hGap⟩ := build_walk a hq hn S hS hshape p H
  obtain ⟨hc,hd⟩ := prices a C (hprice.trans (le_max_right _ _)) hnb hN hup
  let idx := bitsEquivFin h
  let g (j : Qubits h) := reindexUnitary (bitCG b) (suUnitary b (w (idx j)))
  let v (j : Qubits h) := vGlob b (w (idx j))
  have valid (j : Qubits h) :
      ∃ B : Section5IntegerMatrix d, B.Bounded 5 ∧ (v j).val = (5:ℂ)⁻¹ • B.toRational.toComplex := by
    obtain ⟨_,_,_,_,_,_,h⟩ := hGood (idx j)
    exact h
  choose num hnum hval using valid
  let D := 8*((2^h:ℕ):ℝ)*L^2*(9*2^45)
  have hD : 1 ≤ D := by
    have hn' : 1 ≤ ((2^h:ℕ):ℝ) := by exact_mod_cast Nat.two_pow_pos h
    have hl' : 1 ≤ (L:ℝ) := by exact_mod_cast hL
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hn') (one_le_pow₀ hl')) (by norm_num)
  refine ⟨h,g,num,v,H,D⁻¹,hc,inv_pos.mpr (zero_lt_one.trans_le hD),inv_le_one_of_one_le₀ hD,
    by rw [inv_inv]; exact hd,hnum,?_,fun j => ⟨rfl,hval j⟩,?_⟩
  · intro j
    obtain ⟨q',e,A,hq',he,hr,_⟩ := hGood (idx j)
    exact ⟨q',e,A,hq',he,hr⟩
  · intro s hs
    have E : (Fintype.card (Qubits h):ℝ)⁻¹ • ∑ j, unitaryMomentMap d s (v j) =
        ((2^h:ℕ):ℝ)⁻¹ • ∑ j, unitaryMomentMap (2^b) s (vGlob b (w j)) := by
      rw [Fintype.card_congr idx,Fintype.card_fin]
      exact congrArg (fun M => ((2^h:ℕ):ℝ)⁻¹ • M)
        (Fintype.sum_equiv idx (fun j => unitaryMomentMap d s (v j))
          (fun j => unitaryMomentMap (2^b) s (vGlob b (w j))) (fun _ => rfl))
    dsimp only
    rw [E]
    exact hGap s hs

