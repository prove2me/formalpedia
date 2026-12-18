-- Prove2me | solution 1 for ExactEmbezzlement.corollary_4_17
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:44:37.740219+00:00
-- url     : https://prove2.me/submissions/1fc34120-2598-40ee-8482-ccdb96a5e858

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support
import Definitions.hex_7a.hex_10.Def_ExactEmbezzlement_Classification
import Theorems.hex_7f.hex_50.Thm_ExactEmbezzlement_proposition_2_4
import Theorems.hex_84.hex_32.Thm_ExactEmbezzlement_proposition_2_5
import Theorems.hex_b2.hex_d5.Thm_ExactEmbezzlement_theorem_2_12

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open scoped InnerProductSpace

namespace ExactEmbezzlement
namespace W54

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma blockOp_apply {d : ℕ} (R : BlockMat d H) (x : PiLp 2 (fun _ : Fin d => H)) (i : Fin d) :
    blockOp R x i = ∑ j, R i j (x j) := by
  simp [blockOp]

/-- a block column of a contraction -/
lemma col_sum_le {d : ℕ} (R : BlockMat d H) (hR : IsContraction R) (j : Fin d) (y : H) :
    ∑ i, ‖R i j y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  classical
  set x : PiLp 2 (fun _ : Fin d => H) := WithLp.toLp 2 (Pi.single j y) with hxdef
  have hx : ‖x‖ = ‖y‖ := PiLp.norm_single 2 (fun _ : Fin d => H) j y
  have hbx : ∀ i, blockOp R x i = R i j y := by
    intro i
    rw [blockOp_apply, Finset.sum_eq_single j]
    · simp [x]
    · intro b _ hb; simp [x, hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  have h1 : ‖blockOp R x‖ ≤ ‖x‖ := by
    calc ‖blockOp R x‖ ≤ ‖blockOp R‖ * ‖x‖ := (blockOp R).le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hR (norm_nonneg _)
      _ = ‖x‖ := one_mul _
  have h2 : ‖blockOp R x‖ ^ 2 = ∑ i, ‖R i j y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [hbx]
  rw [← h2, ← hx]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

lemma block_norm_le {d : ℕ} (R : BlockMat d H) (hR : IsContraction R) (i j : Fin d) (y : H) :
    ‖R i j y‖ ≤ ‖y‖ := by
  have h := col_sum_le R hR j y
  have h2 : ‖R i j y‖ ^ 2 ≤ ∑ i, ‖R i j y‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ‖R i j y‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  have := h2.trans h
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.mp this

/-- `1 - Σ_i A_i^* A_i` is positive for a block column of a contraction -/
lemma col_pos {d : ℕ} (R : BlockMat d H) (hR : IsContraction R) (j : Fin d) :
    (1 - ∑ i, star (R i j) * R i j).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  constructor
  · rw [IsSelfAdjoint, star_sub, star_one, star_sum]
    simp only [star_mul, star_star]
  · intro x
    rw [ContinuousLinearMap.reApplyInnerSelf]
    have e : RCLike.re ⟪(1 - ∑ i, star (R i j) * R i j) x, x⟫_ℂ = ‖x‖ ^ 2 - ∑ i, ‖R i j x‖ ^ 2 := by
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
        ContinuousLinearMap.sum_apply, ContinuousLinearMap.mul_apply, inner_sub_left, sum_inner,
        map_sub, map_sum, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
    rw [e]
    linarith [col_sum_le R hR j x]

lemma marginal_star_mul (A : H →L[ℂ] H) (ψ : H) :
    marginal ψ (star A * A) = ((‖A ψ‖ ^ 2 : ℝ) : ℂ) := by
  unfold marginal
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

/-- **(2) ⇒ (1)** -/
lemma bip_to_mono {d : ℕ} (φ : SchmidtState d) (M : VonNeumannAlgebra H) (R T : BlockMat d H)
    (ψ : H) (hbip : IsBipartite M φ R T ψ) : IsMonopartite M φ R ψ := by
  obtain ⟨hR, hT, hRc, hTc, hψ, heq⟩ := hbip
  have h25 := proposition_2_5 φ M R T ψ hR hT hRc hTc hψ
  have hRT := h25.2.mp (h25.1.mp ⟨hR, hT, hRc, hTc, hψ, heq⟩)
  set z := φ.zero
  -- the norms of `T_{k0} ψ`
  have hle : ∀ k, φ.α k ^ 2 ≤ ‖T k z ψ‖ ^ 2 := by
    intro k
    have h1 : ‖R k z (T k z ψ)‖ ≤ ‖T k z ψ‖ := block_norm_le R hRc k z _
    rw [hRT k k, if_pos rfl, norm_smul, Complex.norm_real, Real.norm_eq_abs, hψ, mul_one,
      abs_of_pos (φ.pos k)] at h1
    exact pow_le_pow_left₀ (φ.pos k).le h1 2
  have hsum : ∑ k, ‖T k z ψ‖ ^ 2 ≤ ∑ k, φ.α k ^ 2 := by
    rw [φ.sum_sq]
    have := col_sum_le T hTc z ψ
    rwa [hψ, one_pow] at this
  have heqs : ∀ k, φ.α k ^ 2 = ‖T k z ψ‖ ^ 2 :=
    (Finset.sum_eq_sum_iff_of_le (fun k _ => hle k)).mp
      (le_antisymm (Finset.sum_le_sum (fun k _ => hle k)) hsum) |> fun h k => h k (Finset.mem_univ k)
  have hval : ∀ k, marginal ψ (star (T k z) * T k z) = ((φ.α k ^ 2 : ℝ) : ℂ) := by
    intro k; rw [marginal_star_mul, heqs k]
  have h24 := proposition_2_4 φ ψ hψ (fun k => T k z) (col_pos T hTc z) hval
  refine ⟨hR, hRc, hψ, fun X hX i j => ?_⟩
  set Y := star (R i z) * X * R j z with hY
  have hYM : Y ∈ M := mul_mem (mul_mem (star_mem (hR i z)) hX) (hR j z)
  have hcomm : ∀ k, T k z (Y ψ) = Y (T k z ψ) := by
    intro k
    have := (VonNeumannAlgebra.mem_commutant_iff.mp (hT k z)) Y hYM
    exact (congrArg (fun F : H →L[ℂ] H => F ψ) this).symm
  unfold marginal
  calc ⟪ψ, Y ψ⟫_ℂ = ⟪(∑ k, star (T k z) * T k z) ψ, Y ψ⟫_ℂ := by rw [h24]
    _ = ∑ k, ⟪T k z ψ, T k z (Y ψ)⟫_ℂ := by
        rw [ContinuousLinearMap.sum_apply, sum_inner]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
    _ = ∑ k, ⟪R i z (T k z ψ), X (R j z (T k z ψ))⟫_ℂ := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [hcomm k, hY, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    _ = _ := by
        simp_rw [hRT]
        rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst hij
            rw [if_pos rfl, if_pos rfl, ContinuousLinearMap.map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
            push_cast; ring
          · rw [if_pos rfl, if_neg (Ne.symm hij), if_neg hij, map_zero, inner_zero_right]
        · intro k _ hk
          rw [if_neg (Ne.symm hk), inner_zero_left]
        · intro h; exact absurd (Finset.mem_univ i) h

section Construct

variable {d : ℕ} (φ : SchmidtState d) (M : VonNeumannAlgebra H) (R : BlockMat d H) (ψ : H)

/-- `M` as a vector subspace of `B(H)` -/
noncomputable def Msub : Submodule ℂ (H →L[ℂ] H) := M.toStarSubalgebra.toSubalgebra.toSubmodule

lemma mem_Msub {X : H →L[ℂ] H} : X ∈ Msub M ↔ X ∈ M := Iff.rfl

/-- `M ψ` -/
noncomputable def Dsub : Submodule ℂ H := (Msub M).map (ContinuousLinearMap.apply ℂ H ψ).toLinearMap

/-- `K = closure (M ψ)` -/
noncomputable def Ksub : Submodule ℂ H := (Dsub M ψ).topologicalClosure

instance Ksub_complete : CompleteSpace (Ksub M ψ) := by
  unfold Ksub; infer_instance

lemma mem_Dsub {X : H →L[ℂ] H} (hX : X ∈ M) : X ψ ∈ Dsub M ψ := ⟨X, hX, rfl⟩

lemma mem_Ksub {X : H →L[ℂ] H} (hX : X ∈ M) : X ψ ∈ Ksub M ψ :=
  (Dsub M ψ).le_topologicalClosure (mem_Dsub M ψ hX)

/-- the dense map `X ↦ Xψ` into `K` -/
noncomputable def eK : Msub M →ₗ[ℂ] Ksub M ψ :=
  LinearMap.codRestrict (Ksub M ψ)
    ((ContinuousLinearMap.apply ℂ H ψ).toLinearMap.comp (Msub M).subtype)
    (fun X => mem_Ksub M ψ X.2)

lemma eK_apply (X : Msub M) : (eK M ψ X : H) = (X : H →L[ℂ] H) ψ := rfl

lemma eK_dense : DenseRange (eK M ψ) := by
  rw [DenseRange, Subtype.dense_iff]
  intro k hk
  have hk' : k ∈ closure (Dsub M ψ : Set H) := by
    rw [← Submodule.topologicalClosure_coe]; exact hk
  refine closure_mono ?_ hk'
  rintro _ ⟨X, hX, rfl⟩
  exact ⟨eK M ψ ⟨X, hX⟩, ⟨⟨X, hX⟩, rfl⟩, rfl⟩

/-- the map `X ↦ α_i⁻¹ X R_{i0} ψ` -/
noncomputable def fK (i : Fin d) : Msub M →ₗ[ℂ] H :=
  ((φ.α i : ℂ)⁻¹) • ((ContinuousLinearMap.apply ℂ H (R i φ.zero ψ)).toLinearMap.comp
    (Msub M).subtype)

lemma fK_apply (i : Fin d) (X : Msub M) :
    fK φ M R ψ i X = ((φ.α i : ℂ)⁻¹) • (X : H →L[ℂ] H) (R i φ.zero ψ) := rfl

lemma mono_inner (hmono : IsMonopartite M φ R ψ) {X Y : H →L[ℂ] H} (hX : X ∈ M) (hY : Y ∈ M)
    (i j : Fin d) :
    ⟪X (R i φ.zero ψ), Y (R j φ.zero ψ)⟫_ℂ =
      if i = j then ((φ.α i ^ 2 : ℝ) : ℂ) * ⟪X ψ, Y ψ⟫_ℂ else 0 := by
  have h := hmono.2.2.2 (star X * Y) (mul_mem (star_mem hX) hY) i j
  unfold marginal at h
  have e1 : ⟪ψ, (star (R i φ.zero) * (star X * Y) * R j φ.zero) ψ⟫_ℂ =
      ⟪X (R i φ.zero ψ), Y (R j φ.zero ψ)⟫_ℂ := by
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have e2 : ⟪ψ, (star X * Y) ψ⟫_ℂ = ⟪X ψ, Y ψ⟫_ℂ := by
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  rw [e1, e2] at h
  exact h

lemma fK_inner (hmono : IsMonopartite M φ R ψ) (i j : Fin d) (X Y : Msub M) :
    ⟪fK φ M R ψ i X, fK φ M R ψ j Y⟫_ℂ = if i = j then ⟪eK M ψ X, eK M ψ Y⟫_ℂ else 0 := by
  rw [fK_apply, fK_apply, inner_smul_left, inner_smul_right, mono_inner φ M R ψ hmono X.2 Y.2,
    Submodule.coe_inner, eK_apply, eK_apply]
  split_ifs with hij
  · subst hij
    have hα : (φ.α i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (φ.pos i).ne'
    rw [map_inv₀, Complex.conj_ofReal]
    push_cast
    field_simp
  · simp

lemma fK_norm (hmono : IsMonopartite M φ R ψ) (i : Fin d) (X : Msub M) :
    ‖fK φ M R ψ i X‖ = ‖eK M ψ X‖ := by
  have h := fK_inner φ M R ψ hmono i i X X
  rw [if_pos rfl, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖fK φ M R ψ i X‖ ^ 2 = ‖eK M ψ X‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

/-- the continuous extension of `fK` to `K` -/
noncomputable def FK (i : Fin d) : Ksub M ψ →L[ℂ] H := (fK φ M R ψ i).extendOfNorm (eK M ψ)

lemma FK_eK (hmono : IsMonopartite M φ R ψ) (i : Fin d) (X : Msub M) :
    FK φ M R ψ i (eK M ψ X) = fK φ M R ψ i X :=
  LinearMap.extendOfNorm_eq (eK_dense M ψ)
    ⟨1, fun X => by rw [one_mul]; exact (fK_norm φ M R ψ hmono i X).le⟩ X

lemma FK_inner (hmono : IsMonopartite M φ R ψ) (i j : Fin d) (k k' : Ksub M ψ) :
    ⟪FK φ M R ψ i k, FK φ M R ψ j k'⟫_ℂ = if i = j then ⟪k, k'⟫_ℂ else 0 := by
  have hcl : IsClosed {q : Ksub M ψ × Ksub M ψ |
      ⟪FK φ M R ψ i q.1, FK φ M R ψ j q.2⟫_ℂ = if i = j then ⟪q.1, q.2⟫_ℂ else 0} := by
    apply isClosed_eq
    · exact continuous_inner.comp (((FK φ M R ψ i).continuous.comp continuous_fst).prodMk
        ((FK φ M R ψ j).continuous.comp continuous_snd))
    · split_ifs
      · exact continuous_inner
      · exact continuous_const
  exact DenseRange.induction_on₂ (eK_dense M ψ)
    (p := fun k k' => ⟪FK φ M R ψ i k, FK φ M R ψ j k'⟫_ℂ = if i = j then ⟪k, k'⟫_ℂ else 0)
    hcl (fun (X Y : Msub M) => by
      show ⟪FK φ M R ψ i (eK M ψ X), FK φ M R ψ j (eK M ψ Y)⟫_ℂ =
        if i = j then ⟪eK M ψ X, eK M ψ Y⟫_ℂ else 0
      rw [FK_eK φ M R ψ hmono, FK_eK φ M R ψ hmono, fK_inner φ M R ψ hmono]) k k'

/-- the isometries `W_i` -/
noncomputable def WK (i : Fin d) : H →L[ℂ] H :=
  (FK φ M R ψ i).comp (Ksub M ψ).orthogonalProjectionOnto

lemma proj_mem_eq {k : H} (hk : k ∈ Ksub M ψ) :
    (Ksub M ψ).orthogonalProjectionOnto k = ⟨k, hk⟩ :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := Ksub M ψ) ⟨k, hk⟩

lemma WK_eval (hmono : IsMonopartite M φ R ψ) (i : Fin d) {X : H →L[ℂ] H} (hX : X ∈ M) :
    WK φ M R ψ i (X ψ) = ((φ.α i : ℂ)⁻¹) • X (R i φ.zero ψ) := by
  unfold WK
  rw [ContinuousLinearMap.comp_apply, proj_mem_eq M ψ (mem_Ksub M ψ hX)]
  have : (⟨X ψ, mem_Ksub M ψ hX⟩ : Ksub M ψ) = eK M ψ ⟨X, hX⟩ := rfl
  rw [this, FK_eK φ M R ψ hmono, fK_apply]

lemma WK_inner (hmono : IsMonopartite M φ R ψ) (i j : Fin d) (u v : H) :
    ⟪WK φ M R ψ i u, WK φ M R ψ j v⟫_ℂ = if i = j then
      ⟪(Ksub M ψ).orthogonalProjectionOnto u, (Ksub M ψ).orthogonalProjectionOnto v⟫_ℂ else 0 := by
  unfold WK
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, FK_inner φ M R ψ hmono]

/-- `K` is invariant under `M` -/
lemma Ksub_inv {Z : H →L[ℂ] H} (hZ : Z ∈ M) {k : H} (hk : k ∈ Ksub M ψ) : Z k ∈ Ksub M ψ := by
  have hk' : k ∈ closure (Dsub M ψ : Set H) := by
    rw [← Submodule.topologicalClosure_coe]; exact hk
  have := map_mem_closure Z.continuous hk' (t := (Dsub M ψ : Set H)) (by
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨Z * X, (mem_Msub M).mpr (mul_mem hZ ((mem_Msub M).mp hX)), rfl⟩)
  rw [← Submodule.topologicalClosure_coe] at this
  exact this

lemma proj_comm {Z : H →L[ℂ] H} (hZ : Z ∈ M) (u : H) :
    (Ksub M ψ).starProjection (Z u) = Z ((Ksub M ψ).starProjection u) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Ksub_inv M ψ hZ (Submodule.starProjection_apply_mem _ u)
  · intro w hw
    rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right]
    have hw' : (ContinuousLinearMap.adjoint Z) w ∈ Ksub M ψ := by
      have : star Z ∈ M := star_mem hZ
      exact Ksub_inv M ψ this hw
    exact Submodule.starProjection_inner_eq_zero u _ hw'

lemma FK_comm (hmono : IsMonopartite M φ R ψ) (i : Fin d) {Z : H →L[ℂ] H} (hZ : Z ∈ M)
    (k : Ksub M ψ) :
    FK φ M R ψ i ⟨Z k, Ksub_inv M ψ hZ k.2⟩ = Z (FK φ M R ψ i k) := by
  have hcont : Continuous (fun k : Ksub M ψ => (⟨Z k, Ksub_inv M ψ hZ k.2⟩ : Ksub M ψ)) :=
    (Z.continuous.comp continuous_subtype_val).subtype_mk _
  refine DenseRange.induction_on (eK_dense M ψ) k
    (p := fun k => FK φ M R ψ i ⟨Z k, Ksub_inv M ψ hZ k.2⟩ = Z (FK φ M R ψ i k))
    (isClosed_eq ((FK φ M R ψ i).continuous.comp hcont)
      (Z.continuous.comp (FK φ M R ψ i).continuous)) (fun X => ?_)
  show FK φ M R ψ i ⟨Z (eK M ψ X), _⟩ = Z (FK φ M R ψ i (eK M ψ X))
  have : (⟨Z (eK M ψ X), Ksub_inv M ψ hZ (eK M ψ X).2⟩ : Ksub M ψ) =
      eK M ψ ⟨Z * X, (mem_Msub M).mpr (mul_mem hZ ((mem_Msub M).mp X.2))⟩ := rfl
  rw [this, FK_eK φ M R ψ hmono, FK_eK φ M R ψ hmono, fK_apply, fK_apply, map_smul]
  rfl

/-- `W_i ∈ M'` -/
lemma WK_mem (hmono : IsMonopartite M φ R ψ) (i : Fin d) : WK φ M R ψ i ∈ M.commutant := by
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro Z hZ
  ext u
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
  unfold WK
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have e : (Ksub M ψ).orthogonalProjectionOnto (Z u) =
      ⟨Z ((Ksub M ψ).orthogonalProjectionOnto u), Ksub_inv M ψ hZ
        ((Ksub M ψ).orthogonalProjectionOnto u).2⟩ := by
    ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply, proj_comm M ψ hZ]
    rfl
  rw [e, FK_comm φ M R ψ hmono i hZ]

/-- the column `(W_i^*)_i` is a contraction -/
lemma col_bound (hmono : IsMonopartite M φ R ψ) (y : H) :
    ∑ i, ‖(star (WK φ M R ψ i)) y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  set v : Fin d → H := fun i => (star (WK φ M R ψ i)) y with hv
  set S : H := ∑ i, WK φ M R ψ i (v i) with hSdef
  set P := (Ksub M ψ).orthogonalProjectionOnto
  have eSS : ⟪S, S⟫_ℂ = ∑ i, ⟪P (v i), P (v i)⟫_ℂ := by
    rw [hSdef, sum_inner]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [inner_sum]
    simp_rw [WK_inner φ M R ψ hmono]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have hS : ‖S‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 := by
    have h1 : ‖S‖ ^ 2 = ∑ i, ‖P (v i)‖ ^ 2 := by
      rw [@norm_sq_eq_re_inner ℂ, eSS, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← @norm_sq_eq_re_inner ℂ]
    rw [h1]
    exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (Submodule.norm_orthogonalProjectionOnto_apply_le _ _) 2)
  have hs : ∑ i, ‖v i‖ ^ 2 = RCLike.re ⟪S, y⟫_ℂ := by
    rw [hSdef, sum_inner, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [@norm_sq_eq_re_inner ℂ]
    congr 1
    rw [hv]
    simp only [ContinuousLinearMap.star_eq_adjoint]
    rw [ContinuousLinearMap.adjoint_inner_right]
  have h3 : RCLike.re ⟪S, y⟫_ℂ ≤ ‖S‖ * ‖y‖ := re_inner_le_norm S y
  have hn : 0 ≤ ‖S‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖S‖ - ‖y‖), norm_nonneg y]

/-- Bob's protocol -/
noncomputable def Tmat : BlockMat d H := fun i j => if j = φ.zero then star (WK φ M R ψ i) else 0

lemma Tmat_mem (hmono : IsMonopartite M φ R ψ) (i j : Fin d) :
    Tmat φ M R ψ i j ∈ M.commutant := by
  unfold Tmat
  split_ifs
  · exact star_mem (WK_mem φ M R ψ hmono i)
  · exact zero_mem _

lemma Tmat_contr (hmono : IsMonopartite M φ R ψ) : IsContraction (Tmat φ M R ψ) := by
  unfold IsContraction
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  have happ : ∀ i, blockOp (Tmat φ M R ψ) x i = (star (WK φ M R ψ i)) (x φ.zero) := by
    intro i
    rw [blockOp_apply, Finset.sum_eq_single φ.zero]
    · simp [Tmat]
    · intro b _ hb; simp [Tmat, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 : ‖blockOp (Tmat φ M R ψ) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp_rw [happ]
    refine (col_bound φ M R ψ hmono (x φ.zero)).trans ?_
    exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ _)
  rw [one_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

lemma Tmat_marg (hmono : IsMonopartite M φ R ψ) (hψ : ‖ψ‖ = 1) (i j : Fin d) :
    marginal ψ (R i φ.zero * Tmat φ M R ψ j φ.zero) = if i = j then ((φ.α i : ℝ) : ℂ) else 0 := by
  have hRi : star (R i φ.zero) ∈ M := star_mem (hmono.1 i φ.zero)
  have hev := WK_eval φ M R ψ hmono j hRi
  have hm := hmono.2.2.2 1 (one_mem _) i j
  unfold marginal at hm ⊢
  rw [mul_one] at hm
  have hT : Tmat φ M R ψ j φ.zero = star (WK φ M R ψ j) := if_pos rfl
  rw [hT, ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, hev, inner_smul_left, map_inv₀, Complex.conj_ofReal,
    ← inner_conj_symm]
  have e1 : ⟪ψ, (star (R i φ.zero)) (R j φ.zero ψ)⟫_ℂ = ⟪ψ, (star (R i φ.zero) * R j φ.zero) ψ⟫_ℂ := rfl
  rw [e1, hm, ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K, hψ]
  split_ifs with hij
  · subst hij
    have hα : (φ.α i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (φ.pos i).ne'
    simp only [map_mul, Complex.conj_ofReal, map_one, one_pow, mul_one]
    push_cast
    field_simp
  · simp

end Construct

end W54
end ExactEmbezzlement

namespace ExactEmbezzlement
namespace W54

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- a block row of a contraction -/
lemma row_sum_le {d : ℕ} (A : BlockMat d H) (hA : IsContraction A) (i : Fin d) (y : H) :
    ∑ j, ‖(star (A i j)) y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  set x : PiLp 2 (fun _ : Fin d => H) := WithLp.toLp 2 (fun j => (star (A i j)) y) with hx
  have hxj : ∀ j, x j = (star (A i j)) y := fun j => rfl
  set s := ∑ j, ‖(star (A i j)) y‖ ^ 2 with hs
  have hxn : ‖x‖ ^ 2 = s := by
    rw [PiLp.norm_sq_eq_of_L2]
  have e : ⟪y, blockOp A x i⟫_ℂ = (s : ℂ) := by
    rw [blockOp_apply, inner_sum, hs]
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hxj, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  have h1 : s ≤ ‖y‖ * ‖x‖ := by
    have hre : s = RCLike.re ⟪y, blockOp A x i⟫_ℂ := by rw [e]; simp
    rw [hre]
    calc RCLike.re ⟪y, blockOp A x i⟫_ℂ ≤ ‖y‖ * ‖blockOp A x i‖ := re_inner_le_norm _ _
      _ ≤ ‖y‖ * ‖blockOp A x‖ :=
          mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ i) (norm_nonneg _)
      _ ≤ ‖y‖ * ‖x‖ := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          calc ‖blockOp A x‖ ≤ ‖blockOp A‖ * ‖x‖ := (blockOp A).le_opNorm x
            _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg _)
            _ = ‖x‖ := one_mul _
  have hx0 := norm_nonneg x
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg y]

section OneSided

variable {d : ℕ} (φ : SchmidtState d) (N : VonNeumannAlgebra H) (A B : BlockMat d H) (ψ : H)

lemma bip_AB (hb : IsBipartite N φ A B ψ) (i j : Fin d) :
    A i φ.zero (B j φ.zero ψ) = if i = j then ((φ.α i : ℝ) : ℂ) • ψ else 0 := by
  obtain ⟨hA, hB, hAc, hBc, hψ, heq⟩ := hb
  have h25 := proposition_2_5 φ N A B ψ hA hB hAc hBc hψ
  exact h25.2.mp (h25.1.mp ⟨hA, hB, hAc, hBc, hψ, heq⟩) i j

lemma bip_normB (hb : IsBipartite N φ A B ψ) (k : Fin d) : ‖B k φ.zero ψ‖ = φ.α k := by
  have hAB := bip_AB φ N A B ψ hb
  obtain ⟨hA, hB, hAc, hBc, hψ, heq⟩ := hb
  set z := φ.zero
  have hle : ∀ k, φ.α k ^ 2 ≤ ‖B k z ψ‖ ^ 2 := by
    intro k
    have h1 : ‖A k z (B k z ψ)‖ ≤ ‖B k z ψ‖ := block_norm_le A hAc k z _
    rw [hAB k k, if_pos rfl, norm_smul, Complex.norm_real, Real.norm_eq_abs, hψ, mul_one,
      abs_of_pos (φ.pos k)] at h1
    exact pow_le_pow_left₀ (φ.pos k).le h1 2
  have hsum : ∑ k, ‖B k z ψ‖ ^ 2 ≤ ∑ k, φ.α k ^ 2 := by
    rw [φ.sum_sq]
    have := col_sum_le B hBc z ψ
    rwa [hψ, one_pow] at this
  have heqs : ∀ k, φ.α k ^ 2 = ‖B k z ψ‖ ^ 2 :=
    (Finset.sum_eq_sum_iff_of_le (fun k _ => hle k)).mp
      (le_antisymm (Finset.sum_le_sum (fun k _ => hle k)) hsum) |> fun h k => h k (Finset.mem_univ k)
  exact ((pow_left_inj₀ (norm_nonneg _) (φ.pos k).le two_ne_zero).mp (heqs k).symm)

lemma bip_sumB (hb : IsBipartite N φ A B ψ) :
    (∑ k, star (B k φ.zero) * B k φ.zero) ψ = ψ := by
  have hn := bip_normB φ N A B ψ hb
  obtain ⟨hA, hB, hAc, hBc, hψ, heq⟩ := hb
  refine proposition_2_4 φ ψ hψ (fun k => B k φ.zero) (col_pos B hBc φ.zero) (fun k => ?_)
  rw [marginal_star_mul, hn k]

lemma marginal_one (ψ : H) (hψ : ‖ψ‖ = 1) : marginal ψ 1 = 1 := by
  unfold marginal
  rw [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K, hψ]; simp

lemma bip_valA (hb : IsBipartite N φ A B ψ) (k : Fin d) :
    marginal ψ (star (A k φ.zero) * A k φ.zero) = ((φ.α k ^ 2 : ℝ) : ℂ) := by
  have hm := bip_to_mono φ N A B ψ hb
  have h := hm.2.2.2 1 (one_mem _) k k
  rw [if_pos rfl, mul_one, marginal_one ψ hb.2.2.2.2.1, mul_one] at h
  exact h

lemma bip_normA (hb : IsBipartite N φ A B ψ) (k : Fin d) : ‖A k φ.zero ψ‖ = φ.α k := by
  have h := bip_valA φ N A B ψ hb k
  rw [marginal_star_mul] at h
  have h2 : ‖A k φ.zero ψ‖ ^ 2 = φ.α k ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (φ.pos k).le two_ne_zero).mp h2

lemma bip_sumA (hb : IsBipartite N φ A B ψ) :
    (∑ k, star (A k φ.zero) * A k φ.zero) ψ = ψ :=
  proposition_2_4 φ ψ hb.2.2.2.2.1 (fun k => A k φ.zero) (col_pos A hb.2.2.1 φ.zero)
    (bip_valA φ N A B ψ hb)

lemma comm_of (hb : IsBipartite N φ A B ψ) {g z : H →L[ℂ] H} (hg : g ∈ N) (hz : z ∈ N.commutant)
    (v : H) : g (z v) = z (g v) := by
  have := VonNeumannAlgebra.mem_commutant_iff.mp hz g hg
  exact congrArg (fun F : H →L[ℂ] H => F v) this

lemma bip_Aψ (hb : IsBipartite N φ A B ψ) (i : Fin d) :
    A i φ.zero ψ = ((φ.α i : ℝ) : ℂ) • (star (B i φ.zero)) ψ := by
  have hAB := bip_AB φ N A B ψ hb
  have hsB := bip_sumB φ N A B ψ hb
  have hAN : A i φ.zero ∈ N := hb.1 i φ.zero
  calc A i φ.zero ψ = A i φ.zero ((∑ k, star (B k φ.zero) * B k φ.zero) ψ) := by rw [hsB]
    _ = ∑ k, (star (B k φ.zero)) (A i φ.zero (B k φ.zero ψ)) := by
        rw [ContinuousLinearMap.sum_apply, map_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [ContinuousLinearMap.mul_apply]
        exact comm_of φ N A B ψ hb hAN (star_mem (hb.2.1 k φ.zero)) _
    _ = _ := by
        simp_rw [hAB]
        rw [Finset.sum_eq_single i]
        · rw [if_pos rfl, map_smul]
        · intro k _ hk; rw [if_neg (Ne.symm hk), map_zero]
        · intro h; exact absurd (Finset.mem_univ i) h

lemma bip_Bψ (hb : IsBipartite N φ A B ψ) (j : Fin d) :
    B j φ.zero ψ = ((φ.α j : ℝ) : ℂ) • (star (A j φ.zero)) ψ := by
  have hAB := bip_AB φ N A B ψ hb
  have hsA := bip_sumA φ N A B ψ hb
  have hBN : B j φ.zero ∈ N.commutant := hb.2.1 j φ.zero
  calc B j φ.zero ψ = B j φ.zero ((∑ k, star (A k φ.zero) * A k φ.zero) ψ) := by rw [hsA]
    _ = ∑ k, (star (A k φ.zero)) (A k φ.zero (B j φ.zero ψ)) := by
        rw [ContinuousLinearMap.sum_apply, map_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [ContinuousLinearMap.mul_apply,
          ← comm_of φ N A B ψ hb (star_mem (hb.1 k φ.zero)) hBN,
          comm_of φ N A B ψ hb (hb.1 k φ.zero) hBN]
    _ = _ := by
        simp_rw [hAB]
        rw [Finset.sum_eq_single j]
        · rw [if_pos rfl, map_smul]
        · intro k _ hk; rw [if_neg hk, map_zero]
        · intro h; exact absurd (Finset.mem_univ j) h

lemma bip_Astarψ (hb : IsBipartite N φ A B ψ) (i j : Fin d) :
    (star (A i j)) ψ = if j = φ.zero then ((φ.α i : ℝ) : ℂ)⁻¹ • B i φ.zero ψ else 0 := by
  have hα : ((φ.α i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (φ.pos i).ne'
  have h0 : (star (A i φ.zero)) ψ = ((φ.α i : ℝ) : ℂ)⁻¹ • B i φ.zero ψ := by
    rw [bip_Bψ φ N A B ψ hb i, smul_smul, inv_mul_cancel₀ hα, one_smul]
  split_ifs with hj
  · subst hj; exact h0
  · have hrow := row_sum_le A hb.2.2.1 i ψ
    rw [hb.2.2.2.2.1, one_pow, ← Finset.add_sum_erase _ _ (Finset.mem_univ φ.zero), h0,
      norm_smul, bip_normB φ N A B ψ hb i, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (φ.pos i), inv_mul_cancel₀ (φ.pos i).ne', one_pow] at hrow
    have hrest : ∑ k ∈ Finset.univ.erase φ.zero, ‖(star (A i k)) ψ‖ ^ 2 ≤ 0 := by linarith
    have hk : ‖(star (A i j)) ψ‖ ^ 2 ≤ ∑ k ∈ Finset.univ.erase φ.zero, ‖(star (A i k)) ψ‖ ^ 2 :=
      Finset.single_le_sum (f := fun k => ‖(star (A i k)) ψ‖ ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    have : ‖(star (A i j)) ψ‖ ^ 2 = 0 := le_antisymm (hk.trans hrest) (sq_nonneg _)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)

/-- equation (2.2), Alice's half -/
lemma bip_22 (hb : IsBipartite N φ A B ψ) {Y : H →L[ℂ] H} (hY : Y ∈ N.commutant) (i j : Fin d) :
    (star (A i j)) (Y ψ) =
      if j = φ.zero then ((φ.α i : ℝ) : ℂ)⁻¹ • Y (B i φ.zero ψ) else 0 := by
  rw [comm_of φ N A B ψ hb (star_mem (hb.1 i j)) hY, bip_Astarψ φ N A B ψ hb]
  split_ifs
  · rw [map_smul]
  · rw [map_zero]

end OneSided

section Support

variable {d : ℕ} (N : VonNeumannAlgebra H) (ψ : H)

lemma starProj_congr {K₁ K₂ : Submodule ℂ H} (h : K₁ = K₂) [K₁.HasOrthogonalProjection]
    [K₂.HasOrthogonalProjection] : K₁.starProjection = K₂.starProjection := by
  subst h; rfl

lemma proj_zero_of_marg {X : H →L[ℂ] H} (hX : IsStarProjection X) (h0 : marginal ψ X = 0) :
    X ψ = 0 := by
  have e : marginal ψ X = ((‖X ψ‖ ^ 2 : ℝ) : ℂ) := by
    have : X = star X * X := by rw [hX.isSelfAdjoint.star_eq, hX.isIdempotentElem.eq]
    rw [this, marginal_star_mul, ← this]
  rw [e] at h0
  have : ‖X ψ‖ ^ 2 = 0 := by exact_mod_cast h0
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)

/-- the support of the vector state on `N` is `[N' ψ]` -/
lemma support_eq : supportSubspace (N : Set (H →L[ℂ] H)) ψ = Ksub N.commutant ψ := by
  set L := Ksub N.commutant ψ with hL
  have hnull : nullSubspace (N : Set (H →L[ℂ] H)) ψ ≤ (Dsub N.commutant ψ)ᗮ := by
    unfold nullSubspace
    refine iSup₂_le (fun X hX => ?_)
    rintro u ⟨w, rfl⟩
    rw [Submodule.mem_orthogonal]
    rintro v ⟨Y, hY, rfl⟩
    have hY' : Y ∈ N.commutant := (mem_Msub N.commutant).mp hY
    have hXψ := proj_zero_of_marg ψ hX.2.1 hX.2.2
    show ⟪Y ψ, X w⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hX.2.1.isSelfAdjoint.star_eq]
    have hc := VonNeumannAlgebra.mem_commutant_iff.mp hY' X hX.1
    have : X (Y ψ) = Y (X ψ) := congrArg (fun F : H →L[ℂ] H => F ψ) hc
    rw [this, hXψ, map_zero, inner_zero_left]
  apply le_antisymm
  · -- `null⊥ ≤ L`
    have hLperp : Lᗮ ≤ nullSubspace (N : Set (H →L[ℂ] H)) ψ := by
      intro u hu
      set Q : H →L[ℂ] H := 1 - L.starProjection with hQ
      have hQu : Q u = u := by
        rw [hQ, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
          (Submodule.starProjection_apply_eq_zero_iff L).mpr hu, sub_zero]
      have hQN : Q ∈ N := by
        rw [← VonNeumannAlgebra.commutant_commutant N, VonNeumannAlgebra.mem_commutant_iff]
        intro g hg
        ext v
        rw [hQ, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
          ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply, map_sub,
          proj_comm N.commutant ψ hg v]
      have hψL : ψ ∈ L := by
        have := mem_Ksub N.commutant ψ (one_mem N.commutant)
        rwa [ContinuousLinearMap.one_apply] at this
      have hQm : marginal ψ Q = 0 := by
        unfold marginal
        rw [hQ, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
          (Submodule.starProjection_eq_self_iff (K := L)).mpr hψL, sub_self, inner_zero_right]
      have hQp : IsStarProjection Q := isStarProjection_one_sub_iff.mpr isStarProjection_starProjection
      unfold nullSubspace
      exact (le_iSup₂ (f := fun (X : H →L[ℂ] H)
        (_ : X ∈ (N : Set (H →L[ℂ] H)) ∧ IsStarProjection X ∧ marginal ψ X = 0) =>
          LinearMap.range (X : H →ₗ[ℂ] H)) Q ⟨hQN, hQp, hQm⟩) ⟨u, hQu⟩
    unfold supportSubspace
    calc (nullSubspace (N : Set (H →L[ℂ] H)) ψ)ᗮ ≤ Lᗮᗮ := Submodule.orthogonal_le hLperp
      _ = L := Submodule.orthogonal_orthogonal L
  · -- `L ≤ null⊥`
    unfold supportSubspace
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
    exact (Submodule.le_orthogonal_orthogonal _).trans (Submodule.orthogonal_le hnull)

lemma supportProj_eq : supportProj (N : Set (H →L[ℂ] H)) ψ = (Ksub N.commutant ψ).starProjection := by
  unfold supportProj
  exact starProj_congr (support_eq N ψ)

end Support

section OneSided2

variable {d : ℕ} (φ : SchmidtState d) (N : VonNeumannAlgebra H) (A B : BlockMat d H) (ψ : H)

lemma closure_ind {L : Submodule ℂ H} (hL : IsClosed (L : Set H))
    (h : ∀ Y ∈ N.commutant, Y ψ ∈ L) : Ksub N.commutant ψ ≤ L := by
  refine Submodule.topologicalClosure_minimal _ ?_ hL
  rintro _ ⟨Y, hY, rfl⟩
  exact h Y ((mem_Msub N.commutant).mp hY)

/-- uniqueness of Alice's first column on `[N'ψ]` -/
lemma bip_unique (hb : IsBipartite N φ A B ψ) (A' : BlockMat d H) (hb' : IsBipartite N φ A' B ψ)
    (i : Fin d) (x : H) (hx : x ∈ Ksub N.commutant ψ) : A' i φ.zero x = A i φ.zero x := by
  have h := closure_ind N ψ (L := LinearMap.ker ((A' i φ.zero - A i φ.zero : H →L[ℂ] H) : H →ₗ[ℂ] H))
    (ContinuousLinearMap.isClosed_ker _) (fun Y hY => by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply, sub_eq_zero,
        comm_of φ N A' B ψ hb' (hb'.1 i φ.zero) hY, comm_of φ N A B ψ hb (hb.1 i φ.zero) hY,
        bip_Aψ φ N A' B ψ hb' i, bip_Aψ φ N A B ψ hb i]) hx
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply, sub_eq_zero] at h
  exact h

lemma Ksub_closed : IsClosed (Ksub N.commutant ψ : Set H) := Submodule.isClosed_topologicalClosure _

/-- `[N'ψ]` reduces `A_{i0}` -/
lemma bip_reduce (hb : IsBipartite N φ A B ψ) (i : Fin d) (x : H) (hx : x ∈ Ksub N.commutant ψ) :
    A i φ.zero x ∈ Ksub N.commutant ψ ∧ (star (A i φ.zero)) x ∈ Ksub N.commutant ψ := by
  constructor
  · have h := closure_ind N ψ (L := (Ksub N.commutant ψ).comap ((A i φ.zero : H →L[ℂ] H) : H →ₗ[ℂ] H))
      ((Ksub_closed N ψ).preimage (A i φ.zero).continuous) (fun Y hY => by
        rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe,
          comm_of φ N A B ψ hb (hb.1 i φ.zero) hY, bip_Aψ φ N A B ψ hb i, map_smul]
        refine Submodule.smul_mem _ _ ?_
        have := mem_Ksub N.commutant ψ (mul_mem hY (star_mem (hb.2.1 i φ.zero)))
        exact this) hx
    exact h
  · have h := closure_ind N ψ
      (L := (Ksub N.commutant ψ).comap (((star (A i φ.zero)) : H →L[ℂ] H) : H →ₗ[ℂ] H))
      ((Ksub_closed N ψ).preimage (star (A i φ.zero)).continuous) (fun Y hY => by
        rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, bip_22 φ N A B ψ hb hY, if_pos rfl]
        refine Submodule.smul_mem _ _ ?_
        exact mem_Ksub N.commutant ψ (mul_mem hY (hb.2.1 i φ.zero))) hx
    exact h

lemma bip_AAstar (hb : IsBipartite N φ A B ψ) (j : Fin d) (x : H) (hx : x ∈ Ksub N.commutant ψ) :
    A j φ.zero ((star (A j φ.zero)) x) = x := by
  have hα : ((φ.α j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (φ.pos j).ne'
  have h := closure_ind N ψ
    (L := LinearMap.ker ((A j φ.zero * star (A j φ.zero) - 1 : H →L[ℂ] H) : H →ₗ[ℂ] H))
    (ContinuousLinearMap.isClosed_ker _) (fun Y hY => by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply, sub_eq_zero,
        bip_22 φ N A B ψ hb hY, if_pos rfl, map_smul,
        comm_of φ N A B ψ hb (hb.1 j φ.zero) hY, bip_AB φ N A B ψ hb, if_pos rfl, map_smul,
        smul_smul, inv_mul_cancel₀ hα, one_smul]) hx
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply, sub_eq_zero] at h
  exact h

lemma bip_sumAA (hb : IsBipartite N φ A B ψ) (x : H) (hx : x ∈ Ksub N.commutant ψ) :
    ∑ i, (star (A i φ.zero)) (A i φ.zero x) = x := by
  have h := closure_ind N ψ
    (L := LinearMap.ker ((∑ i, star (A i φ.zero) * A i φ.zero - 1 : H →L[ℂ] H) : H →ₗ[ℂ] H))
    (ContinuousLinearMap.isClosed_ker _) (fun Y hY => by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.one_apply, sub_eq_zero]
      have hsA := bip_sumA φ N A B ψ hb
      have hc : (∑ i, star (A i φ.zero) * A i φ.zero) (Y ψ) =
          Y ((∑ i, star (A i φ.zero) * A i φ.zero) ψ) := by
        have hmem : (∑ i, star (A i φ.zero) * A i φ.zero) ∈ N :=
          sum_mem (fun i _ => mul_mem (star_mem (hb.1 i φ.zero)) (hb.1 i φ.zero))
        exact comm_of φ N A B ψ hb hmem hY ψ
      rw [hc, hsA]) hx
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply, sub_eq_zero, ContinuousLinearMap.sum_apply] at h
  simpa only [ContinuousLinearMap.mul_apply] using h

lemma psi_mem (hb : IsBipartite N φ A B ψ) : ψ ∈ Ksub N.commutant ψ := by
  have := mem_Ksub N.commutant ψ (one_mem N.commutant)
  rwa [ContinuousLinearMap.one_apply] at this

/-- equation (2.3), one-sided -/
lemma bip_23 (hb : IsBipartite N φ A B ψ) {X : H →L[ℂ] H} (hX : X ∈ N) (i j : Fin d) :
    marginal ψ (star (A i φ.zero) * X * A j φ.zero) =
      marginal ψ ((Ksub N.commutant ψ).starProjection * star (A i φ.zero) *
        (Ksub N.commutant ψ).starProjection * X *
        star ((Ksub N.commutant ψ).starProjection * star (A i φ.zero) *
          (Ksub N.commutant ψ).starProjection |> fun _ =>
          (Ksub N.commutant ψ).starProjection * star (A j φ.zero) *
            (Ksub N.commutant ψ).starProjection)) := by
  set L := Ksub N.commutant ψ
  set P := L.starProjection with hPdef
  have hPs : star P = P := (isSelfAdjoint_starProjection L).star_eq
  have hstar : star (P * star (A j φ.zero) * P) = P * A j φ.zero * P := by
    rw [star_mul, star_mul, hPs, star_star, mul_assoc]
  show _ = marginal ψ (P * star (A i φ.zero) * P * X * star (P * star (A j φ.zero) * P))
  rw [hstar]
  have hψL := psi_mem φ N A B ψ hb
  have hPψ : P ψ = ψ := (Submodule.starProjection_eq_self_iff (K := L)).mpr hψL
  have hAjψ : P (A j φ.zero ψ) = A j φ.zero ψ :=
    (Submodule.starProjection_eq_self_iff (K := L)).mpr (bip_reduce φ N A B ψ hb j ψ hψL).1
  have hAiψ : P (A i φ.zero ψ) = A i φ.zero ψ :=
    (Submodule.starProjection_eq_self_iff (K := L)).mpr (bip_reduce φ N A B ψ hb i ψ hψL).1
  unfold marginal
  simp only [ContinuousLinearMap.mul_apply]
  rw [hPψ, hAjψ, ← Submodule.inner_starProjection_left_eq_right, hPψ,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, ← Submodule.inner_starProjection_left_eq_right,
    hAiψ]

lemma bip_cuntz1 (hb : IsBipartite N φ A B ψ) (j : Fin d) :
    star ((Ksub N.commutant ψ).starProjection * star (A j φ.zero) *
      (Ksub N.commutant ψ).starProjection) *
    ((Ksub N.commutant ψ).starProjection * star (A j φ.zero) *
      (Ksub N.commutant ψ).starProjection) = (Ksub N.commutant ψ).starProjection := by
  set L := Ksub N.commutant ψ
  set P := L.starProjection with hPdef
  have hPs : star P = P := (isSelfAdjoint_starProjection L).star_eq
  have hstar : star (P * star (A j φ.zero) * P) = P * A j φ.zero * P := by
    rw [star_mul, star_mul, hPs, star_star, mul_assoc]
  rw [hstar]
  ext x
  have hu : P x ∈ L := Submodule.starProjection_apply_mem L x
  have h1 := (bip_reduce φ N A B ψ hb j (P x) hu).2
  have hP1 : P ((star (A j φ.zero)) (P x)) = (star (A j φ.zero)) (P x) :=
    (Submodule.starProjection_eq_self_iff (K := L)).mpr h1
  have hAA := bip_AAstar φ N A B ψ hb j (P x) hu
  have hPP : P (P x) = P x := (Submodule.starProjection_eq_self_iff (K := L)).mpr hu
  simp only [ContinuousLinearMap.mul_apply]
  rw [hP1, hP1, hAA, hPP]

lemma bip_cuntz2 (hb : IsBipartite N φ A B ψ) :
    ∑ i, ((Ksub N.commutant ψ).starProjection * star (A i φ.zero) *
      (Ksub N.commutant ψ).starProjection) *
      star ((Ksub N.commutant ψ).starProjection * star (A i φ.zero) *
      (Ksub N.commutant ψ).starProjection) = (Ksub N.commutant ψ).starProjection := by
  set L := Ksub N.commutant ψ
  set P := L.starProjection with hPdef
  have hPs : star P = P := (isSelfAdjoint_starProjection L).star_eq
  have hstar : ∀ i, star (P * star (A i φ.zero) * P) = P * A i φ.zero * P := by
    intro i; rw [star_mul, star_mul, hPs, star_star, mul_assoc]
  simp_rw [hstar]
  ext x
  have hu : P x ∈ L := Submodule.starProjection_apply_mem L x
  have hPP : P (P x) = P x := (Submodule.starProjection_eq_self_iff (K := L)).mpr hu
  rw [ContinuousLinearMap.sum_apply]
  have hterm : ∀ i, (P * star (A i φ.zero) * P * (P * A i φ.zero * P)) x =
      (star (A i φ.zero)) (A i φ.zero (P x)) := by
    intro i
    have h1 := (bip_reduce φ N A B ψ hb i (P x) hu).1
    have hP1 : P (A i φ.zero (P x)) = A i φ.zero (P x) :=
      (Submodule.starProjection_eq_self_iff (K := L)).mpr h1
    have h2 := (bip_reduce φ N A B ψ hb i (A i φ.zero (P x)) h1).2
    have hP2 : P ((star (A i φ.zero)) (A i φ.zero (P x))) = (star (A i φ.zero)) (A i φ.zero (P x)) :=
      (Submodule.starProjection_eq_self_iff (K := L)).mpr h2
    simp only [ContinuousLinearMap.mul_apply]
    rw [hP1, hP1, hP2]
  simp_rw [hterm]
  exact bip_sumAA φ N A B ψ hb (P x) hu

/-- swapping the roles of Alice and Bob -/
lemma bip_flip (hb : IsBipartite N φ A B ψ) : IsBipartite N.commutant φ B A ψ := by
  have hAB := bip_AB φ N A B ψ hb
  obtain ⟨hA, hB, hAc, hBc, hψ, heq⟩ := hb
  have hA' : ∀ i j, A i j ∈ N.commutant.commutant := by
    intro i j; rw [VonNeumannAlgebra.commutant_commutant]; exact hA i j
  have h25 := proposition_2_5 φ N.commutant B A ψ hB hA' hBc hAc hψ
  refine h25.1.mpr (fun i j => ?_)
  unfold marginal
  rw [ContinuousLinearMap.mul_apply]
  have hc : B i φ.zero (A j φ.zero ψ) = A j φ.zero (B i φ.zero ψ) :=
    (comm_of φ N A B ψ ⟨hA, hB, hAc, hBc, hψ, heq⟩ (hA j φ.zero) (hB i φ.zero) ψ).symm
  rw [hc, hAB j i]
  split_ifs with h1 h2 h2
  · subst h1
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]; simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact inner_zero_right _

end OneSided2

end W54
end ExactEmbezzlement

namespace ExactEmbezzlement
namespace W54

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Corner

variable (A : VonNeumannAlgebra H) (L : Submodule ℂ H) [L.HasOrthogonalProjection] [CompleteSpace L]

lemma inner_compress (X : H →L[ℂ] H) (u v : L) :
    ⟪u, compress L X v⟫_ℂ = ⟪(u : H), X v⟫_ℂ := by
  unfold compress
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rfl

lemma unitary_inner {U : L →L[ℂ] L} (hU : U ∈ unitary (L →L[ℂ] L)) (u v : L) :
    ⟪U u, U v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.star_eq_adjoint, Unitary.star_mul_self_of_mem hU,
    ContinuousLinearMap.one_apply]

/-- generic: a closed subspace reducing `g` commutes with `g` -/
lemma proj_comm_gen (K : Submodule ℂ H) [K.HasOrthogonalProjection] (g : H →L[ℂ] H)
    (hg : ∀ k ∈ K, g k ∈ K) (hg' : ∀ k ∈ K, (star g) k ∈ K) (u : H) :
    K.starProjection (g u) = g (K.starProjection u) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hg _ (Submodule.starProjection_apply_mem _ u)
  · intro w hw
    rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right]
    have hw' : (ContinuousLinearMap.adjoint g) w ∈ K := by
      rw [← ContinuousLinearMap.star_eq_adjoint]; exact hg' w hw
    exact Submodule.starProjection_inner_eq_zero u _ hw'

/-- the vectors `a y` -/
def vA : A × L → H := fun p => (p.1 : H →L[ℂ] H) (p.2 : H)

/-- the vectors `a (U y)` -/
def vU (U : L →L[ℂ] L) : A × L → H := fun p => (p.1 : H →L[ℂ] H) ((U p.2 : L) : H)

noncomputable def e0 : ((A × L) →₀ ℂ) →ₗ[ℂ] H := Finsupp.linearCombination ℂ (vA A L)

noncomputable def fU (U : L →L[ℂ] L) : ((A × L) →₀ ℂ) →ₗ[ℂ] H :=
  Finsupp.linearCombination ℂ (vU A L U)

noncomputable def KA : Submodule ℂ H := (LinearMap.range (e0 A L)).topologicalClosure

instance KA_complete : CompleteSpace (KA A L) := by unfold KA; infer_instance

lemma mem_KA (x : (A × L) →₀ ℂ) : e0 A L x ∈ KA A L :=
  (LinearMap.range (e0 A L)).le_topologicalClosure (LinearMap.mem_range_self _ x)

noncomputable def eA : ((A × L) →₀ ℂ) →ₗ[ℂ] KA A L :=
  LinearMap.codRestrict (KA A L) (e0 A L) (mem_KA A L)

lemma eA_dense : DenseRange (eA A L) := by
  rw [DenseRange, Subtype.dense_iff]
  intro k hk
  have hk' : k ∈ closure (LinearMap.range (e0 A L) : Set H) := by
    rw [← Submodule.topologicalClosure_coe]; exact hk
  refine closure_mono ?_ hk'
  rintro _ ⟨x, rfl⟩
  exact ⟨eA A L x, ⟨x, rfl⟩, rfl⟩

lemma vU_inner (U : L →L[ℂ] L) (hU : U ∈ unitary (L →L[ℂ] L))
    (hc : ∀ a ∈ A, compress L a * U = U * compress L a) (p p' : A × L) :
    ⟪vU A L U p, vU A L U p'⟫_ℂ = ⟪vA A L p, vA A L p'⟫_ℂ := by
  unfold vU vA
  have hm : star (p.1 : H →L[ℂ] H) * (p'.1 : H →L[ℂ] H) ∈ A := mul_mem (star_mem p.1.2) p'.1.2
  have h1 : ∀ u v : L, ⟪(p.1 : H →L[ℂ] H) (u : H), (p'.1 : H →L[ℂ] H) (v : H)⟫_ℂ =
      ⟪u, compress L (star (p.1 : H →L[ℂ] H) * (p'.1 : H →L[ℂ] H)) v⟫_ℂ := by
    intro u v
    rw [inner_compress, ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  rw [h1, h1]
  have hcomm := congrArg (fun F : L →L[ℂ] L => F p'.2) (hc _ hm)
  simp only [ContinuousLinearMap.mul_apply] at hcomm
  rw [hcomm, unitary_inner L hU]

lemma fU_inner (U : L →L[ℂ] L) (hU : U ∈ unitary (L →L[ℂ] L))
    (hc : ∀ a ∈ A, compress L a * U = U * compress L a) (x x' : (A × L) →₀ ℂ) :
    ⟪fU A L U x, fU A L U x'⟫_ℂ = ⟪e0 A L x, e0 A L x'⟫_ℂ := by
  unfold fU e0
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  congr 1
  refine Finset.sum_congr rfl (fun p' _ => ?_)
  rw [vU_inner A L U hU hc p' p]

lemma fU_norm (U : L →L[ℂ] L) (hU : U ∈ unitary (L →L[ℂ] L))
    (hc : ∀ a ∈ A, compress L a * U = U * compress L a) (x : (A × L) →₀ ℂ) :
    ‖fU A L U x‖ = ‖eA A L x‖ := by
  have h := fU_inner A L U hU hc x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖fU A L U x‖ ^ 2 = ‖e0 A L x‖ ^ 2 := by exact_mod_cast h
  rw [show ‖eA A L x‖ = ‖e0 A L x‖ from rfl]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

noncomputable def FU (U : L →L[ℂ] L) : KA A L →L[ℂ] H := (fU A L U).extendOfNorm (eA A L)

lemma FU_eA (U : L →L[ℂ] L) (hU : U ∈ unitary (L →L[ℂ] L))
    (hc : ∀ a ∈ A, compress L a * U = U * compress L a) (x : (A × L) →₀ ℂ) :
    FU A L U (eA A L x) = fU A L U x :=
  LinearMap.extendOfNorm_eq (eA_dense A L)
    ⟨1, fun x => by rw [one_mul]; exact (fU_norm A L U hU hc x).le⟩ x

noncomputable def XU (U : L →L[ℂ] L) : H →L[ℂ] H :=
  (FU A L U).comp (KA A L).orthogonalProjectionOnto

/-- left multiplication by `g ∈ A` on the index set -/
def mulIdx {g : H →L[ℂ] H} (hg : g ∈ A) : A × L → A × L :=
  fun p => (⟨g * (p.1 : H →L[ℂ] H), mul_mem hg p.1.2⟩, p.2)

lemma e0_map {g : H →L[ℂ] H} (hg : g ∈ A) (x : (A × L) →₀ ℂ) :
    e0 A L (Finsupp.mapDomain (mulIdx A L hg) x) = g (e0 A L x) := by
  unfold e0
  rw [Finsupp.linearCombination_mapDomain]
  have := Finsupp.apply_linearCombination ℂ (g : H →ₗ[ℂ] H) (vA A L) x
  rw [ContinuousLinearMap.coe_coe] at this
  rw [this]
  rfl

lemma fU_map (U : L →L[ℂ] L) {g : H →L[ℂ] H} (hg : g ∈ A) (x : (A × L) →₀ ℂ) :
    fU A L U (Finsupp.mapDomain (mulIdx A L hg) x) = g (fU A L U x) := by
  unfold fU
  rw [Finsupp.linearCombination_mapDomain]
  have := Finsupp.apply_linearCombination ℂ (g : H →ₗ[ℂ] H) (vU A L U) x
  rw [ContinuousLinearMap.coe_coe] at this
  rw [this]
  rfl

lemma KA_inv {g : H →L[ℂ] H} (hg : g ∈ A) {k : H} (hk : k ∈ KA A L) : g k ∈ KA A L := by
  have hk' : k ∈ closure (LinearMap.range (e0 A L) : Set H) := by
    rw [← Submodule.topologicalClosure_coe]; exact hk
  have := map_mem_closure g.continuous hk' (t := (LinearMap.range (e0 A L) : Set H)) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨Finsupp.mapDomain (mulIdx A L hg) x, e0_map A L hg x⟩)
  rw [← Submodule.topologicalClosure_coe] at this
  exact this

lemma FU_comm (U : L →L[ℂ] L) (hU : U ∈ unitary (L →L[ℂ] L))
    (hc : ∀ a ∈ A, compress L a * U = U * compress L a) {g : H →L[ℂ] H} (hg : g ∈ A)
    (k : KA A L) : FU A L U ⟨g k, KA_inv A L hg k.2⟩ = g (FU A L U k) := by
  have hcont : Continuous (fun k : KA A L => (⟨g k, KA_inv A L hg k.2⟩ : KA A L)) :=
    (g.continuous.comp continuous_subtype_val).subtype_mk _
  refine DenseRange.induction_on (eA_dense A L) k
    (p := fun k => FU A L U ⟨g k, KA_inv A L hg k.2⟩ = g (FU A L U k))
    (isClosed_eq ((FU A L U).continuous.comp hcont)
      (g.continuous.comp (FU A L U).continuous)) (fun x => ?_)
  show FU A L U ⟨g (eA A L x), _⟩ = g (FU A L U (eA A L x))
  have : (⟨g (eA A L x), KA_inv A L hg (eA A L x).2⟩ : KA A L) =
      eA A L (Finsupp.mapDomain (mulIdx A L hg) x) := by
    ext; exact (e0_map A L hg x).symm
  rw [this, FU_eA A L U hU hc, FU_eA A L U hU hc, fU_map]

lemma XU_mem (U : L →L[ℂ] L) (hU : U ∈ unitary (L →L[ℂ] L))
    (hc : ∀ a ∈ A, compress L a * U = U * compress L a) : XU A L U ∈ A.commutant := by
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro g hg
  ext u
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
  unfold XU
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have e : (KA A L).orthogonalProjectionOnto (g u) =
      ⟨g ((KA A L).orthogonalProjectionOnto u), KA_inv A L hg
        ((KA A L).orthogonalProjectionOnto u).2⟩ := by
    ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply,
      proj_comm_gen (KA A L) g (fun k hk => KA_inv A L hg hk)
        (fun k hk => KA_inv A L (star_mem hg) hk) u]
    rfl
  rw [e, FU_comm A L U hU hc hg]

lemma XU_apply (U : L →L[ℂ] L) (hU : U ∈ unitary (L →L[ℂ] L))
    (hc : ∀ a ∈ A, compress L a * U = U * compress L a) (y : L) :
    XU A L U (y : H) = (U y : H) := by
  set p : A × L := (⟨1, one_mem A⟩, y)
  have he : e0 A L (Finsupp.single p 1) = (y : H) := by
    unfold e0; rw [Finsupp.linearCombination_single, one_smul]; rfl
  have hmem : (y : H) ∈ KA A L := he ▸ mem_KA A L _
  unfold XU
  rw [ContinuousLinearMap.comp_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := KA A L) ⟨(y : H), hmem⟩]
  have : (⟨(y : H), hmem⟩ : KA A L) = eA A L (Finsupp.single p 1) := by
    ext; exact he.symm
  rw [this, FU_eA A L U hU hc]
  unfold fU
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

lemma compress_star (a : H →L[ℂ] H) : star (compress L a) = compress L (star a) := by
  ext1 u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    inner_compress, ← inner_conj_symm (compress L (star a) u) v, inner_compress,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

/-- **commutant of a corner**: an operator on `L` commuting with all compressions of `A`
extends to an element of `A'` -/
lemma corner (T : L →L[ℂ] L) (hT : ∀ a ∈ A, compress L a * T = T * compress L a) :
    ∃ X ∈ A.commutant, ∀ y : L, X (y : H) = (T y : H) := by
  set S : Set (L →L[ℂ] L) := (compress L) '' (A : Set (H →L[ℂ] H)) with hS
  set C := StarSubalgebra.centralizer ℂ S with hC
  have hCcl : IsClosed (C : Set (L →L[ℂ] L)) := by
    rw [hC, StarSubalgebra.coe_centralizer]
    have e : (S ∪ star S).centralizer = ⋂ g ∈ S ∪ star S, {z : L →L[ℂ] L | g * z = z * g} := by
      ext z; simp only [Set.mem_centralizer_iff, Set.mem_iInter, Set.mem_setOf_eq]
    rw [e]
    exact isClosed_biInter (fun g _ => isClosed_eq
      ((ContinuousLinearMap.compL ℂ L L L g).continuous.congr (fun z => rfl))
      (((ContinuousLinearMap.compL ℂ L L L).flip g).continuous.congr (fun z => rfl)))
  have hmemC : ∀ Z : L →L[ℂ] L, (∀ a ∈ A, compress L a * Z = Z * compress L a) → Z ∈ C := by
    intro Z hZ
    rw [hC, StarSubalgebra.mem_centralizer_iff]
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨hZ a ha, by rw [compress_star]; exact hZ _ (star_mem ha)⟩
  obtain ⟨u, c, hsum, -⟩ := CStarAlgebra.exists_sum_four_unitary (⟨T, hmemC T hT⟩ : C)
  have hu : ∀ l, ((u l : C) : L →L[ℂ] L) ∈ unitary (L →L[ℂ] L) := by
    intro l
    rw [Unitary.mem_iff]
    have h1 := Unitary.star_mul_self_of_mem (u l).2
    have h2 := Unitary.mul_star_self_of_mem (u l).2
    exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
  have hcu : ∀ l, ∀ a ∈ A, compress L a * ((u l : C) : L →L[ℂ] L) =
      ((u l : C) : L →L[ℂ] L) * compress L a := by
    intro l a ha
    exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp (u l : C).2 _ ⟨a, ha, rfl⟩).1
  choose Xl hXl using fun l => (⟨XU A L ((u l : C) : L →L[ℂ] L), XU_mem A L _ (hu l) (hcu l),
    XU_apply A L _ (hu l) (hcu l)⟩ : ∃ X ∈ A.commutant, ∀ y : L, X (y : H) =
      (((u l : C) : L →L[ℂ] L) y : H))
  refine ⟨∑ l, c l • Xl l, sum_mem (fun l _ => A.commutant.toStarSubalgebra.smul_mem (hXl l).1 (c l)), fun y => ?_⟩
  have hT' : T = ∑ l, c l • ((u l : C) : L →L[ℂ] L) := by
    have := congrArg Subtype.val hsum
    simpa using this
  rw [hT', ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, (hXl l).2 y,
    Submodule.coe_smul]

end Corner

section Prop214

variable {d : ℕ} (φ : SchmidtState d) (M : VonNeumannAlgebra H) (R : BlockMat d H) (ψ : H)

lemma mono_bip (h : IsMonopartite M φ R ψ) : IsBipartite M φ R (Tmat φ M R ψ) ψ :=
  (proposition_2_5 φ M R (Tmat φ M R ψ) ψ h.1 (Tmat_mem φ M R ψ h) h.2.1
    (Tmat_contr φ M R ψ h) h.2.2.1).1.mpr (Tmat_marg φ M R ψ h h.2.2.1)

lemma memL_iff {x : H} :
    x ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ ↔ x ∈ Ksub M.commutant ψ := by
  rw [support_eq]

lemma red_L (h : IsMonopartite M φ R ψ) (i : Fin d) (x : H)
    (hx : x ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ) :
    R i φ.zero x ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ ∧
      (star (R i φ.zero)) x ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ := by
  rw [memL_iff] at hx ⊢
  rw [memL_iff]
  exact bip_reduce φ M R (Tmat φ M R ψ) ψ (mono_bip φ M R ψ h) i x hx

lemma P_commR (h : IsMonopartite M φ R ψ) (i : Fin d) :
    (supportSubspace (M : Set (H →L[ℂ] H)) ψ).starProjection * R i φ.zero =
      R i φ.zero * (supportSubspace (M : Set (H →L[ℂ] H)) ψ).starProjection := by
  ext u
  exact proj_comm_gen _ (R i φ.zero) (fun k hk => (red_L φ M R ψ h i k hk).1)
    (fun k hk => (red_L φ M R ψ h i k hk).2) u

lemma P_commRs (h : IsMonopartite M φ R ψ) (i : Fin d) :
    (supportSubspace (M : Set (H →L[ℂ] H)) ψ).starProjection * star (R i φ.zero) =
      star (R i φ.zero) * (supportSubspace (M : Set (H →L[ℂ] H)) ψ).starProjection := by
  ext u
  exact proj_comm_gen _ (star (R i φ.zero)) (fun k hk => (red_L φ M R ψ h i k hk).2)
    (fun k hk => by rw [star_star]; exact (red_L φ M R ψ h i k hk).1) u

lemma P_kill (h : IsMonopartite M φ R ψ) (i j : Fin d) (hj : j ≠ φ.zero) :
    (supportSubspace (M : Set (H →L[ℂ] H)) ψ).starProjection * R i j = 0 := by
  have hb := mono_bip φ M R ψ h
  have hvan : ∀ k ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ, (star (R i j)) k = 0 := by
    intro k hk
    rw [memL_iff] at hk
    have hc := closure_ind M ψ
      (L := LinearMap.ker (((star (R i j)) : H →L[ℂ] H) : H →ₗ[ℂ] H))
      (ContinuousLinearMap.isClosed_ker _) (fun Y hY => by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
          bip_22 φ M R (Tmat φ M R ψ) ψ hb hY, if_neg hj]) hk
    rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hc
  ext x
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.zero_apply,
    Submodule.starProjection_apply_eq_zero_iff]
  intro k hk
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    hvan k hk, inner_zero_left]

/-- compression is multiplicative when `P` commutes with the right factor -/
lemma compress_mul_right (L : Submodule ℂ H) [L.HasOrthogonalProjection] (X Y : H →L[ℂ] H)
    (hY : L.starProjection * Y = Y * L.starProjection) :
    compress L X * compress L Y = compress L (X * Y) := by
  ext y
  simp only [compress, ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]
  have : ((L.orthogonalProjectionOnto (Y y)) : H) = Y y := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    have := congrArg (fun F : H →L[ℂ] H => F y) hY
    simp only [ContinuousLinearMap.mul_apply] at this
    rw [this, (Submodule.starProjection_eq_self_iff (K := L)).mpr y.2]
  rw [this]

/-- compression is multiplicative when `P` commutes with the left factor -/
lemma compress_mul_left (L : Submodule ℂ H) [L.HasOrthogonalProjection] (X Y : H →L[ℂ] H)
    (hX : L.starProjection * X = X * L.starProjection) :
    compress L X * compress L Y = compress L (X * Y) := by
  ext y
  simp only [compress, ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]
  have e1 : X ((L.orthogonalProjectionOnto (Y y)) : H) = L.starProjection (X (Y y)) := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    have := congrArg (fun F : H →L[ℂ] H => F (Y y)) hX
    simp only [ContinuousLinearMap.mul_apply] at this
    rw [this]
  rw [e1]
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply,
    ← ContinuousLinearMap.mul_apply, (Submodule.isIdempotentElem_starProjection L).eq]

lemma compress_apply_comm (L : Submodule ℂ H) [L.HasOrthogonalProjection] (g : H →L[ℂ] H)
    (hg : L.starProjection * g = g * L.starProjection) (w : L) : (compress L g w : H) = g w := by
  simp only [compress, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Submodule.coe_orthogonalProjectionOnto_apply]
  have := congrArg (fun F : H →L[ℂ] H => F w) hg
  simp only [ContinuousLinearMap.mul_apply] at this
  rw [this, (Submodule.starProjection_eq_self_iff (K := L)).mpr w.2]

lemma proj_apply_comm (L : Submodule ℂ H) [L.HasOrthogonalProjection] (g : H →L[ℂ] H)
    (hg : L.starProjection * g = g * L.starProjection) (u : H) :
    L.orthogonalProjectionOnto (g u) = compress L g (L.orthogonalProjectionOnto u) := by
  ext1
  rw [compress_apply_comm L g hg, Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.coe_orthogonalProjectionOnto_apply]
  have := congrArg (fun F : H →L[ℂ] H => F u) hg
  simp only [ContinuousLinearMap.mul_apply] at this
  exact this

/-- the extension `ι Z π` of an operator on `L` commutes with `g` when `Z` commutes with `PgP` -/
lemma ext_comm (L : Submodule ℂ H) [L.HasOrthogonalProjection] (g : H →L[ℂ] H)
    (hg : L.starProjection * g = g * L.starProjection) (Z : L →L[ℂ] L)
    (hZ : compress L g * Z = Z * compress L g) :
    g * (L.subtypeL ∘L Z ∘L L.orthogonalProjectionOnto) =
      (L.subtypeL ∘L Z ∘L L.orthogonalProjectionOnto) * g := by
  ext u
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [proj_apply_comm L g hg u]
  have := congrArg (fun F : L →L[ℂ] L => F (L.orthogonalProjectionOnto u)) hZ
  simp only [ContinuousLinearMap.mul_apply] at this
  rw [← this, compress_apply_comm L g hg]

end Prop214

end W54
end ExactEmbezzlement

namespace ExactEmbezzlement
namespace W54

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Cor417

open scoped ComplexConjugate

lemma inner_move (A : H →L[ℂ] H) (x y : H) : ⟪A x, y⟫_ℂ = ⟪x, (star A) y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

lemma delta_symm (A : Set (H →L[ℂ] H)) (ξ : H) {x u x' u' : H} (h : (x, u) ∈ deltaGraph A ξ)
    (h' : (x', u') ∈ deltaGraph A ξ) : ⟪x', u⟫_ℂ = conj ⟪x, u'⟫_ℂ := by
  obtain ⟨y, hy1, hy2⟩ := h
  obtain ⟨y', hy1', hy2'⟩ := h'
  have e1 : ⟪y, y'⟫_ℂ = ⟪x', u⟫_ℂ := hy2 (x', y') hy1'
  have e2 : ⟪y', y⟫_ℂ = ⟪x, u'⟫_ℂ := hy2' (x, y) hy1
  rw [← e1, ← e2, inner_conj_symm]

/-- the positive point spectrum of `Δ` -/
def eigSet (A : Set (H →L[ℂ] H)) (ξ : H) : Set ℝ :=
  {c | ∃ x : H, x ≠ 0 ∧ (x, (c : ℂ) • x) ∈ deltaGraph A ξ}

lemma eig_orth (A : Set (H →L[ℂ] H)) (ξ : H) {c c' : ℝ} (hcc : c ≠ c') {x x' : H}
    (hx : (x, (c : ℂ) • x) ∈ deltaGraph A ξ) (hx' : (x', (c' : ℂ) • x') ∈ deltaGraph A ξ) :
    ⟪x', x⟫_ℂ = 0 := by
  have h := delta_symm A ξ hx hx'
  rw [inner_smul_right, inner_smul_right, map_mul, Complex.conj_ofReal, inner_conj_symm] at h
  have h2 : ((c : ℂ) - c') * ⟪x', x⟫_ℂ = 0 := by rw [sub_mul, h, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (by exact_mod_cast sub_eq_zero.mp h3) hcc
  · exact h3

lemma eigSet_countable [TopologicalSpace.SeparableSpace H] (A : Set (H →L[ℂ] H)) (ξ : H) :
    (eigSet A ξ).Countable := by
  classical
  let w : ℝ → H := fun c => if hc : c ∈ eigSet A ξ then Classical.choose hc else 0
  have hw : ∀ c ∈ eigSet A ξ, w c ≠ 0 ∧ (w c, (c : ℂ) • w c) ∈ deltaGraph A ξ := by
    intro c hc
    have := Classical.choose_spec hc
    simp only [w, dif_pos hc]
    exact this
  let v : ℝ → H := fun c => ((‖w c‖⁻¹ : ℝ) : ℂ) • w c
  have hvn : ∀ c ∈ eigSet A ξ, ‖v c‖ = 1 := by
    intro c hc
    simp only [v]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw c hc).1)]
  have hvo : ∀ c ∈ eigSet A ξ, ∀ c' ∈ eigSet A ξ, c ≠ c' → ⟪v c', v c⟫_ℂ = 0 := by
    intro c hc c' hc' hcc
    simp only [v]
    rw [inner_smul_left, inner_smul_right, eig_orth A ξ hcc (hw c hc).2 (hw c' hc').2, mul_zero,
      mul_zero]
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun c => Metric.ball (v c) (1 / 2)) ?_
    (fun _ _ => Metric.isOpen_ball) (fun c _ => ⟨v c, Metric.mem_ball_self (by norm_num)⟩)
  intro c hc c' hc' hcc
  apply Metric.ball_disjoint_ball
  rw [dist_eq_norm]
  have h2 : ‖v c - v c'‖ ^ 2 = 2 := by
    rw [@norm_sub_sq ℂ, hvn c hc, hvn c' hc', hvo c' hc' c hc (Ne.symm hcc)]
    simp; norm_num
  have h3 : (1 : ℝ) ≤ ‖v c - v c'‖ := by
    nlinarith [norm_nonneg (v c - v c')]
  linarith

variable {d : ℕ} (φ : SchmidtState d) (M : VonNeumannAlgebra H) (R : BlockMat d H) (ψ : H)

lemma suppP_mem : supportProj (M : Set (H →L[ℂ] H)) ψ ∈ M := by
  rw [supportProj_eq]
  have h : (Ksub M.commutant ψ).starProjection ∈ M.commutant.commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro g hg; ext u
    simp only [ContinuousLinearMap.mul_apply]
    exact (proj_comm_gen _ g (fun k hk => Ksub_inv M.commutant ψ hg hk)
      (fun k hk => Ksub_inv M.commutant ψ (star_mem hg) hk) u).symm
  exact (SetLike.ext_iff.mp (VonNeumannAlgebra.commutant_commutant M) _).mp h

lemma suppP_psi : supportProj (M : Set (H →L[ℂ] H)) ψ ψ = ψ := by
  rw [supportProj_eq]
  apply (Submodule.starProjection_eq_self_iff (K := Ksub M.commutant ψ)).mpr
  have := mem_Ksub M.commutant ψ (one_mem M.commutant)
  rwa [ContinuousLinearMap.one_apply] at this

lemma suppP_sa : star (supportProj (M : Set (H →L[ℂ] H)) ψ) = supportProj (M : Set (H →L[ℂ] H)) ψ := by
  unfold supportProj
  exact (isSelfAdjoint_starProjection _).star_eq

/-- the eigenvalues `(α_i/α_j)²` -/
lemma ratio_mem_eig (h : IsMonopartite M φ R ψ) (i j : Fin d) :
    φ.α i ^ 2 / φ.α j ^ 2 ∈ eigSet (M : Set (H →L[ℂ] H)) ψ := by
  set P := supportProj (M : Set (H →L[ℂ] H)) ψ with hP
  set V : Fin d → H →L[ℂ] H := fun i => P * star (R i φ.zero) * P with hV
  have h212 := (theorem_2_12 φ M R ψ h.1 h.2.1 h.2.2.1).mp h
  obtain ⟨_, hVV, hsum, hrel⟩ := h212
  have hPM : P ∈ M := suppP_mem M ψ
  have hPψ : P ψ = ψ := suppP_psi M ψ
  have hPs : star P = P := suppP_sa M ψ
  have hVM : ∀ k, V k ∈ M := fun k => mul_mem (mul_mem hPM (star_mem (h.1 k φ.zero))) hPM
  have hψ1 : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h.2.2.1]; simp
  have hα : ∀ k, ((φ.α k : ℝ) : ℂ) ≠ 0 := fun k => Complex.ofReal_ne_zero.mpr (φ.pos k).ne'
  -- marginal identities
  have hrel' : ∀ X ∈ M, ∀ a b, ⟪ψ, (V a * X * star (V b)) ψ⟫_ℂ =
      if a = b then ((φ.α a ^ 2 : ℝ) : ℂ) * ⟪ψ, X ψ⟫_ℂ else 0 := hrel
  -- `ω(Z) = Σ_k ω(Z V_k V_k^*)` and `ω(Z) = Σ_k ω(V_k V_k^* Z)`
  have hR1 : ∀ Z : H →L[ℂ] H, ⟪ψ, Z ψ⟫_ℂ = ∑ k, ⟪ψ, (Z * V k * star (V k)) ψ⟫_ℂ := by
    intro Z
    have : Z ψ = Z ((∑ k, V k * star (V k)) ψ) := by rw [hsum, hPψ]
    rw [this, ContinuousLinearMap.sum_apply, map_sum, inner_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [ContinuousLinearMap.mul_apply]
  have hL1 : ∀ Z : H →L[ℂ] H, ⟪ψ, Z ψ⟫_ℂ = ∑ k, ⟪ψ, (V k * star (V k) * Z) ψ⟫_ℂ := by
    intro Z
    have : ⟪ψ, Z ψ⟫_ℂ = ⟪(∑ k, V k * star (V k)) ψ, Z ψ⟫_ℂ := by rw [hsum, hPψ]
    rw [this, ContinuousLinearMap.sum_apply, sum_inner]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [inner_move, star_mul, star_star]
    simp only [ContinuousLinearMap.mul_apply]
  -- twisted trace
  have htw : ∀ Y ∈ M, ((φ.α j ^ 2 : ℝ) : ℂ) * ⟪ψ, (V i * star (V j) * Y) ψ⟫_ℂ =
      ((φ.α i ^ 2 : ℝ) : ℂ) * ⟪ψ, (Y * (V i * star (V j))) ψ⟫_ℂ := by
    intro Y hY
    have e1 : ⟪ψ, (V i * star (V j) * Y) ψ⟫_ℂ =
        ((φ.α i ^ 2 : ℝ) : ℂ) * ⟪ψ, (star (V j) * Y * V i) ψ⟫_ℂ := by
      rw [hR1, Finset.sum_eq_single i]
      · have := hrel' (star (V j) * Y * V i) (mul_mem (mul_mem (star_mem (hVM j)) hY) (hVM i)) i i
        rw [if_pos rfl] at this
        rw [← this]
        try simp only [mul_assoc]
      · intro k _ hk
        have := hrel' (star (V j) * Y * V k) (mul_mem (mul_mem (star_mem (hVM j)) hY) (hVM k)) i k
        rw [if_neg (Ne.symm hk)] at this
        rw [← this]
        try simp only [mul_assoc]
      · intro hh; exact absurd (Finset.mem_univ i) hh
    have e2 : ⟪ψ, (Y * (V i * star (V j))) ψ⟫_ℂ =
        ((φ.α j ^ 2 : ℝ) : ℂ) * ⟪ψ, (star (V j) * Y * V i) ψ⟫_ℂ := by
      rw [hL1, Finset.sum_eq_single j]
      · have := hrel' (star (V j) * Y * V i) (mul_mem (mul_mem (star_mem (hVM j)) hY) (hVM i)) j j
        rw [if_pos rfl] at this
        rw [← this]
        try simp only [mul_assoc]
      · intro k _ hk
        have := hrel' (star (V k) * Y * V i) (mul_mem (mul_mem (star_mem (hVM k)) hY) (hVM i)) k j
        rw [if_neg hk] at this
        rw [← this]
        try simp only [mul_assoc]
      · intro hh; exact absurd (Finset.mem_univ j) hh
    rw [e1, e2]; ring
  -- the eigenvector
  set X0 : H →L[ℂ] H := V i * star (V j) with hX0
  have hX0M : X0 ∈ M := mul_mem (hVM i) (star_mem (hVM j))
  refine ⟨X0 ψ, ?_, ?_⟩
  · -- nonzero
    intro hz
    have hn : ⟪X0 ψ, X0 ψ⟫_ℂ = ((φ.α j ^ 2 : ℝ) : ℂ) := by
      rw [inner_move, ← ContinuousLinearMap.mul_apply]
      have e : star X0 * X0 = V j * P * star (V j) := by
        rw [hX0, star_mul, star_star, mul_assoc, ← mul_assoc (star (V i)), hVV i]
        simp only [mul_assoc]
        rfl
      rw [e, hrel' P hPM j j, if_pos rfl]
      have : ⟪ψ, P ψ⟫_ℂ = 1 := by rw [hPψ, hψ1]
      rw [this, mul_one]
    rw [hz, inner_zero_left] at hn
    exact absurd hn.symm (by
      have := pow_pos (φ.pos j) 2
      exact_mod_cast this.ne')
  · -- in the graph of `Δ`
    refine ⟨(star X0) ψ, subset_closure ⟨X0, hX0M, rfl⟩, ?_⟩
    intro p hp
    -- closed condition
    have hcl : IsClosed {p : H × H | ⟪(star X0) ψ, p.2⟫_ℂ =
        ⟪p.1, (((φ.α i ^ 2 / φ.α j ^ 2 : ℝ)) : ℂ) • X0 ψ⟫_ℂ} :=
      isClosed_eq (continuous_const.inner continuous_snd) (continuous_fst.inner continuous_const)
    have hgen : {p : H × H | ∃ Z ∈ (M : Set (H →L[ℂ] H)), p = (Z ψ, (star Z) ψ)} ⊆
        {p : H × H | ⟪(star X0) ψ, p.2⟫_ℂ =
          ⟪p.1, (((φ.α i ^ 2 / φ.α j ^ 2 : ℝ)) : ℂ) • X0 ψ⟫_ℂ} := by
      rintro _ ⟨Z, hZ, rfl⟩
      show ⟪(star X0) ψ, (star Z) ψ⟫_ℂ = ⟪Z ψ, (((φ.α i ^ 2 / φ.α j ^ 2 : ℝ)) : ℂ) • X0 ψ⟫_ℂ
      have hL : ⟪(star X0) ψ, (star Z) ψ⟫_ℂ = ⟪ψ, (X0 * star Z) ψ⟫_ℂ := by
        rw [← inner_move Z, ← ContinuousLinearMap.mul_apply, inner_move, star_mul, star_star]
      have hR : ⟪Z ψ, X0 ψ⟫_ℂ = ⟪ψ, (star Z * X0) ψ⟫_ℂ := by
        rw [inner_move, ContinuousLinearMap.mul_apply]
        simp only [hX0, ContinuousLinearMap.mul_apply]
      have htw' := htw (star Z) (star_mem hZ)
      have hj : ((φ.α j ^ 2 : ℝ) : ℂ) ≠ 0 := by
        have := pow_pos (φ.pos j) 2
        exact_mod_cast this.ne'
      rw [inner_smul_right, hL, hR]
      calc ⟪ψ, (X0 * star Z) ψ⟫_ℂ
          = (((φ.α j ^ 2 : ℝ) : ℂ))⁻¹ * ((((φ.α j ^ 2 : ℝ) : ℂ)) * ⟪ψ, (X0 * star Z) ψ⟫_ℂ) := by
            field_simp
        _ = (((φ.α j ^ 2 : ℝ) : ℂ))⁻¹ * ((((φ.α i ^ 2 : ℝ) : ℂ)) * ⟪ψ, (star Z * X0) ψ⟫_ℂ) := by
            rw [htw']
        _ = _ := by push_cast; field_simp
    exact closure_minimal hgen hcl hp

end Cor417

end W54
end ExactEmbezzlement

open ExactEmbezzlement

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (M : VonNeumannAlgebra H)
    (d : ℕ) (hd : 2 ≤ d) (ψ : H) (hψ : ‖ψ‖ = 1) : (Eset M ψ d).Countable := by
  classical
  set E := W54.eigSet (M : Set (H →L[ℂ] H)) ψ with hEdef
  have hE : E.Countable := W54.eigSet_countable _ ψ
  let z0 : Fin d := ⟨0, by omega⟩
  let g : (Fin d → ℝ) → (Fin d → ℝ) := fun r i => Real.sqrt (r i / ∑ k, r k)
  have hsub : Eset M ψ d ⊆ g '' {r : Fin d → ℝ | ∀ i, r i ∈ E} := by
    rintro a ⟨φ, rfl, R, hR⟩
    refine ⟨fun i => φ.α i ^ 2 / φ.α z0 ^ 2, fun i => W54.ratio_mem_eig φ M R ψ hR i z0, ?_⟩
    funext i
    simp only [g]
    have h0 : 0 < φ.α z0 ^ 2 := pow_pos (φ.pos z0) 2
    have hz0 : φ.α z0 ≠ 0 := (φ.pos z0).ne'
    have hs : ∑ k, φ.α k ^ 2 / φ.α z0 ^ 2 = 1 / φ.α z0 ^ 2 := by
      rw [← Finset.sum_div, φ.sum_sq]
    rw [hs, show φ.α i ^ 2 / φ.α z0 ^ 2 / (1 / φ.α z0 ^ 2) = φ.α i ^ 2 by field_simp]
    exact Real.sqrt_sq (φ.pos i).le
  exact ((Set.countable_pi (fun _ => hE)).image g).mono hsub
