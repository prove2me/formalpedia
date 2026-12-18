-- Prove2me | solution 1 for ExactEmbezzlement.lemma_2_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:29:11.937565+00:00
-- url     : https://prove2.me/submissions/184e961a-b465-43e4-b140-db9b527286ea

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support
import Theorems.hex_7f.hex_50.Thm_ExactEmbezzlement_proposition_2_4
import Theorems.hex_84.hex_32.Thm_ExactEmbezzlement_proposition_2_5

set_option autoImplicit false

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

open ExactEmbezzlement

theorem solution {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R T : BlockMat d H) (ψ : H) (h : IsBipartite M φ R T ψ) :
    let P := supportProj (M : Set (H →L[ℂ] H)) ψ
    let P' := supportProj (M.commutant : Set (H →L[ℂ] H)) ψ
    let V : Fin d → H →L[ℂ] H := fun i => P * star (R i φ.zero) * P
    let W : Fin d → H →L[ℂ] H := fun j => P' * star (T j φ.zero) * P'
    -- (1), equation (2.2)
    (∀ X ∈ M, ∀ Y ∈ M.commutant, ∀ i j,
      star (R i j) (Y ψ) =
          (if j = φ.zero then ((φ.α i : ℝ) : ℂ)⁻¹ • Y (T i φ.zero ψ) else 0) ∧
        star (T i j) (X ψ) =
          (if j = φ.zero then ((φ.α i : ℝ) : ℂ)⁻¹ • X (R i φ.zero ψ) else 0)) ∧
    -- (1), uniqueness on `PH` and `P'H`
    (∀ R' : BlockMat d H, IsBipartite M φ R' T ψ →
      ∀ i, ∀ x ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ, R' i φ.zero x = R i φ.zero x) ∧
    (∀ T' : BlockMat d H, IsBipartite M φ R T' ψ →
      ∀ i, ∀ x ∈ supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ,
        T' i φ.zero x = T i φ.zero x) ∧
    -- (1), reducing subspaces
    (∀ i, ∀ x ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ,
      R i φ.zero x ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ ∧
        star (R i φ.zero) x ∈ supportSubspace (M : Set (H →L[ℂ] H)) ψ) ∧
    (∀ i, ∀ x ∈ supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ,
      T i φ.zero x ∈ supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ ∧
        star (T i φ.zero) x ∈ supportSubspace (M.commutant : Set (H →L[ℂ] H)) ψ) ∧
    -- (2), equations (2.3) and (2.4)
    (∀ X ∈ M, ∀ i j,
      marginal ψ (star (R i φ.zero) * X * R j φ.zero) = marginal ψ (V i * X * star (V j)) ∧
        marginal ψ (V i * X * star (V j)) =
          if i = j then ((φ.α i ^ 2 : ℝ) : ℂ) * marginal ψ X else 0) ∧
    (∀ Y ∈ M.commutant, ∀ i j,
      marginal ψ (star (T i φ.zero) * Y * T j φ.zero) = marginal ψ (W i * Y * star (W j)) ∧
        marginal ψ (W i * Y * star (W j)) =
          if i = j then ((φ.α i ^ 2 : ℝ) : ℂ) * marginal ψ Y else 0) ∧
    -- (3), Cuntz relations
    (∀ j, star (V j) * V j = P) ∧ (∑ i, V i * star (V i) = P) ∧
    (∀ j, star (W j) * W j = P') ∧ (∑ i, W i * star (W i) = P') := by
  intro P P' V W
  have hT' := W54.bip_flip φ M R T ψ h
  have hP : P = (W54.Ksub M.commutant ψ).starProjection := W54.supportProj_eq M ψ
  have hP' : P' = (W54.Ksub M.commutant.commutant ψ).starProjection :=
    W54.supportProj_eq M.commutant ψ
  have hS := W54.support_eq M ψ
  have hS' := W54.support_eq M.commutant ψ
  have hMM : ∀ X, X ∈ M → X ∈ M.commutant.commutant := fun X hX => by
    rwa [VonNeumannAlgebra.commutant_commutant]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hX Y hY i j
    exact ⟨W54.bip_22 φ M R T ψ h hY i j, W54.bip_22 φ M.commutant T R ψ hT' (hMM X hX) i j⟩
  · intro R' hR' i x hx
    rw [hS] at hx
    exact W54.bip_unique φ M R T ψ h R' hR' i x hx
  · intro T' hT'' i x hx
    rw [hS'] at hx
    exact W54.bip_unique φ M.commutant T R ψ hT' T' (W54.bip_flip φ M R T' ψ hT'') i x hx
  · intro i x hx
    rw [hS] at hx ⊢
    exact W54.bip_reduce φ M R T ψ h i x hx
  · intro i x hx
    rw [hS'] at hx ⊢
    exact W54.bip_reduce φ M.commutant T R ψ hT' i x hx
  · intro X hX i j
    have hm := (W54.bip_to_mono φ M R T ψ h).2.2.2 X hX i j
    have e := W54.bip_23 φ M R T ψ h hX i j
    show marginal ψ (star (R i φ.zero) * X * R j φ.zero) =
        marginal ψ (P * star (R i φ.zero) * P * X * star (P * star (R j φ.zero) * P)) ∧
      marginal ψ (P * star (R i φ.zero) * P * X * star (P * star (R j φ.zero) * P)) =
        if i = j then ((φ.α i ^ 2 : ℝ) : ℂ) * marginal ψ X else 0
    rw [hP]
    exact ⟨e, e.symm.trans hm⟩
  · intro Y hY i j
    have hm := (W54.bip_to_mono φ M.commutant T R ψ hT').2.2.2 Y hY i j
    have e := W54.bip_23 φ M.commutant T R ψ hT' hY i j
    show marginal ψ (star (T i φ.zero) * Y * T j φ.zero) =
        marginal ψ (P' * star (T i φ.zero) * P' * Y * star (P' * star (T j φ.zero) * P')) ∧
      marginal ψ (P' * star (T i φ.zero) * P' * Y * star (P' * star (T j φ.zero) * P')) =
        if i = j then ((φ.α i ^ 2 : ℝ) : ℂ) * marginal ψ Y else 0
    rw [hP']
    exact ⟨e, e.symm.trans hm⟩
  · intro j
    show star (P * star (R j φ.zero) * P) * (P * star (R j φ.zero) * P) = P
    rw [hP]
    exact W54.bip_cuntz1 φ M R T ψ h j
  · show ∑ i, (P * star (R i φ.zero) * P) * star (P * star (R i φ.zero) * P) = P
    rw [hP]
    exact W54.bip_cuntz2 φ M R T ψ h
  · intro j
    show star (P' * star (T j φ.zero) * P') * (P' * star (T j φ.zero) * P') = P'
    rw [hP']
    exact W54.bip_cuntz1 φ M.commutant T R ψ hT' j
  · show ∑ i, (P' * star (T i φ.zero) * P') * star (P' * star (T i φ.zero) * P') = P'
    rw [hP']
    exact W54.bip_cuntz2 φ M.commutant T R ψ hT'
