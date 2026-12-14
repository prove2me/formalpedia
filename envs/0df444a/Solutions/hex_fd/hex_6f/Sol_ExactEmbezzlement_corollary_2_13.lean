-- Prove2me | solution 1 for ExactEmbezzlement.corollary_2_13
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:38:28.55947+00:00
-- url     : https://prove2.me/submissions/f3a1a097-e658-4c13-9b78-11582b7e7356

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_db.hex_34.Def_ExactEmbezzlement_Types

open scoped InnerProductSpace

open ExactEmbezzlement

namespace P2M_fd6fef59

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma blockOp_apply {d : ℕ} (R : BlockMat d H) (x : PiLp 2 (fun _ : Fin d => H)) (i : Fin d) :
    blockOp R x i = ∑ j, R i j (x j) := by
  simp [blockOp]

lemma blockOp_single {d : ℕ} (R : BlockMat d H) (j : Fin d) (x : H) (i : Fin d) :
    blockOp R (PiLp.single (β := fun _ : Fin d => H) 2 j x) i = R i j x := by
  rw [blockOp_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

lemma norm_blockOp_single_le {d : ℕ} (R : BlockMat d H) (hR : IsContraction R) (j : Fin d)
    (x : H) : ‖blockOp R (PiLp.single (β := fun _ : Fin d => H) 2 j x)‖ ≤ ‖x‖ := by
  calc ‖blockOp R (PiLp.single (β := fun _ : Fin d => H) 2 j x)‖
      ≤ ‖blockOp R‖ * ‖PiLp.single (β := fun _ : Fin d => H) 2 j x‖ :=
        ContinuousLinearMap.le_opNorm _ _
  _ ≤ 1 * ‖x‖ := by
        rw [PiLp.norm_single 2 (fun _ : Fin d => H) j x]
        exact mul_le_mul_of_nonneg_right hR (norm_nonneg _)
  _ = ‖x‖ := one_mul _

lemma col_sum_sq_le {d : ℕ} (R : BlockMat d H) (hR : IsContraction R) (j : Fin d) (x : H) :
    ∑ i, ‖R i j x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h1 := norm_blockOp_single_le R hR j x
  have h2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => H)
    (blockOp R (PiLp.single (β := fun _ : Fin d => H) 2 j x))
  simp only [blockOp_single] at h2
  rw [← h2]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

lemma sum_eq_of_le {ι : Type*} [Fintype ι] (f g : ι → ℝ) (hfg : ∀ i, f i ≤ g i)
    (hs : ∑ i, g i ≤ ∑ i, f i) (i : ι) : g i = f i := by
  have hnn : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ g j - f j := fun j _ => sub_nonneg.mpr (hfg j)
  have h0 : ∑ j, (g j - f j) = 0 := by
    apply le_antisymm
    · rw [Finset.sum_sub_distrib]; linarith
    · exact Finset.sum_nonneg hnn
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 i (Finset.mem_univ i)
  linarith

lemma inner_self_cplx (x : H) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow] <;> rfl

lemma norm_inner_self' (u : H) : ‖⟪u, u⟫_ℂ‖ = ‖u‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]

lemma amp_eq {d : ℕ} (φ : SchmidtState d) (R T : BlockMat d H) (ψ : H) (a c : Fin d) :
    ampLeft R (ampRight T (e0ψe0 φ ψ)) a c = R a φ.zero (T c φ.zero ψ) := by
  simp only [ampLeft, ampRight, e0ψe0, tensorCHC]
  rw [Finset.sum_eq_single φ.zero]
  · rw [Finset.sum_eq_single φ.zero]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · intro b _ hb
    simp [hb]
  · simp

lemma entry_le {d : ℕ} (R : BlockMat d H) (hR : IsContraction R) (j a : Fin d) (x : H) :
    ‖R a j x‖ ≤ ‖x‖ := by
  have h1 : ‖R a j x‖ ^ 2 ≤ ∑ i, ‖R i j x‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ‖R i j x‖ ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ a)
  have h2 := col_sum_sq_le R hR j x
  nlinarith [norm_nonneg (R a j x), norm_nonneg x]

lemma col_norm_eq {d : ℕ} (φ : SchmidtState d) (R : BlockMat d H) (hRc : IsContraction R)
    (ψ : H) (hψ : ‖ψ‖ = 1) (hlow : ∀ c, φ.α c ≤ ‖R c φ.zero ψ‖) (c : Fin d) :
    ‖R c φ.zero ψ‖ = φ.α c := by
  have hle : ∀ c, φ.α c ^ 2 ≤ ‖R c φ.zero ψ‖ ^ 2 :=
    fun c => pow_le_pow_left₀ (φ.pos c).le (hlow c) 2
  have hs : ∑ c, ‖R c φ.zero ψ‖ ^ 2 ≤ ∑ c, φ.α c ^ 2 := by
    rw [φ.sum_sq]
    have := col_sum_sq_le R hRc φ.zero ψ
    rw [hψ, one_pow] at this
    exact this
  have e := sum_eq_of_le _ _ hle hs c
  exact (sq_eq_sq₀ (norm_nonneg _) (φ.pos c).le).mp e

lemma alpha_sq_lt_one {d : ℕ} (φ : SchmidtState d) (k : Fin d) : φ.α k ^ 2 < 1 := by
  obtain ⟨j, hj⟩ : ∃ j : Fin d, j ≠ k := by
    by_contra hcon
    push Not at hcon
    have h1 : Fintype.card (Fin d) ≤ 1 :=
      Fintype.card_le_one_iff.mpr (fun a b => (hcon a).trans (hcon b).symm)
    rw [Fintype.card_fin] at h1
    have := φ.two_le
    omega
  have h1 : φ.α k ^ 2 + φ.α j ^ 2 ≤ ∑ i, φ.α i ^ 2 := by
    have : ∑ i ∈ ({k, j} : Finset (Fin d)), φ.α i ^ 2 = φ.α k ^ 2 + φ.α j ^ 2 :=
      Finset.sum_pair (Ne.symm hj)
    rw [← this]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => sq_nonneg _)
  have h2 : 0 < φ.α j ^ 2 := by have := φ.pos j; positivity
  rw [φ.sum_sq] at h1
  linarith

variable [CompleteSpace H]

lemma star_inner_left (T : H →L[ℂ] H) (x y : H) : ⟪star T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

lemma star_inner_right (T : H →L[ℂ] H) (x y : H) : ⟪x, star T y⟫_ℂ = ⟪T x, y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- A contraction which preserves the norm of `x` satisfies `T^* T x = x`. -/
lemma iso_of_norm (T : H →L[ℂ] H) (hT : ∀ y, ‖T y‖ ≤ ‖y‖) (x : H) (hx : ‖x‖ ≤ ‖T x‖) :
    star T (T x) = x := by
  have hTn : ‖T‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => by rw [one_mul]; exact hT y)
  have hTs : ‖star T‖ ≤ 1 := by rw [norm_star]; exact hTn
  have hTx : ‖T x‖ = ‖x‖ := le_antisymm (hT x) hx
  set u := star T (T x) with hu
  have hux : RCLike.re ⟪u, x⟫_ℂ = ‖x‖ ^ 2 := by
    rw [hu, star_inner_left, inner_self_eq_norm_sq, hTx]
  have huu : ‖u‖ ≤ ‖x‖ := by
    calc ‖u‖ ≤ ‖star T‖ * ‖T x‖ := (star T).le_opNorm _
      _ ≤ 1 * ‖T x‖ := by gcongr
      _ = ‖x‖ := by rw [one_mul, hTx]
  have hsq : ‖u - x‖ ^ 2 ≤ 0 := by
    rw [@norm_sub_sq ℂ, hux]
    nlinarith [norm_nonneg u, norm_nonneg x]
  have h0 : ‖u - x‖ = 0 := by nlinarith [norm_nonneg (u - x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- The projection onto `[N' ψ]`: it lies in `N`, fixes `N' ψ`, and the marginal of `ψ` is faithful
on its compression. -/
lemma exists_supp (N : VonNeumannAlgebra H) (ψ : H) :
    ∃ P : H →L[ℂ] H, P ∈ N ∧ star P = P ∧ P * P = P ∧ P ψ = ψ ∧
      (∀ B ∈ N.commutant, P (B ψ) = B ψ) ∧ (∀ Z ∈ N, Z ψ = 0 → Z * P = 0) := by
  set S : Submodule ℂ H := Submodule.span ℂ {x | ∃ y ∈ N.commutant, x = y ψ} with hS
  set K : Submodule ℂ H := S.topologicalClosure with hK
  haveI : CompleteSpace K := (Submodule.isClosed_topologicalClosure S).completeSpace_coe
  have hmemK : ∀ B ∈ N.commutant, B ψ ∈ K := by
    intro B hB
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨B, hB, rfl⟩
  refine ⟨K.starProjection, ?_, (isSelfAdjoint_starProjection K).star_eq,
    (Submodule.isIdempotentElem_starProjection K).eq, ?_, ?_, ?_⟩
  · rw [VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection N]
    intro y hy
    rw [Submodule.range_starProjection, Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    have hSle : S ≤ K.comap (y : H →ₗ[ℂ] H) := by
      rw [hS, Submodule.span_le]
      rintro x ⟨y', hy', rfl⟩
      show y (y' ψ) ∈ K
      rw [← ContinuousLinearMap.mul_apply]
      exact hmemK _ (mul_mem hy hy')
    have hKle : K ≤ K.comap (y : H →ₗ[ℂ] H) :=
      Submodule.topologicalClosure_minimal S hSle
        ((Submodule.isClosed_topologicalClosure S).preimage y.continuous)
    intro x hx
    exact hKle hx
  · have h1 := hmemK 1 (one_mem _)
    rw [ContinuousLinearMap.one_apply] at h1
    exact Submodule.starProjection_eq_self_iff.mpr h1
  · intro B hB
    exact Submodule.starProjection_eq_self_iff.mpr (hmemK B hB)
  · intro Z hZ hZψ
    have hSle : S ≤ Z.ker := by
      rw [hS, Submodule.span_le]
      rintro x ⟨y', hy', rfl⟩
      show Z (y' ψ) = 0
      have hc : Z * y' = y' * Z := (VonNeumannAlgebra.mem_commutant_iff.mp hy') Z hZ
      rw [← ContinuousLinearMap.mul_apply, hc, ContinuousLinearMap.mul_apply, hZψ, map_zero]
    have hKle : K ≤ Z.ker :=
      Submodule.topologicalClosure_minimal S hSle (ContinuousLinearMap.isClosed_ker Z)
    ext x
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.zero_apply]
    exact hKle (Submodule.starProjection_apply_mem K x)

/-- The core construction: a non-unitary isometry `P A^* P + (1 - P)` in `M`. -/
lemma key_nonfinite (M : VonNeumannAlgebra H) (ψ : H) (hψ : ‖ψ‖ = 1) (P : H →L[ℂ] H)
    (hPM : P ∈ M) (hPsa : star P = P) (hPP : P * P = P) (hPψ : P ψ = ψ)
    (hfaith : ∀ Z ∈ M, Z ψ = 0 → Z * P = 0)
    (A B : H →L[ℂ] H) (hA : A ∈ M) (hAc : ∀ x, ‖A x‖ ≤ ‖x‖) (hPB : P (B ψ) = B ψ)
    (a : ℝ) (ha : 0 < a) (ha1 : a < 1) (hAB : A (B ψ) = (a : ℂ) • ψ)
    (hAψ : ‖A ψ‖ ≤ a) (hBψ : ‖B ψ‖ ≤ a) :
    ¬ IsFiniteAlg (M : Set (H →L[ℂ] H)) := by
  intro hfin
  have inner_P : ∀ x y, ⟪x, P y⟫_ℂ = ⟪P x, y⟫_ℂ := by
    intro x y
    have := star_inner_right P x y
    rwa [hPsa] at this
  have hPle : ∀ x, ‖P x‖ ≤ ‖x‖ := by
    intro x
    have e : ⟪P x, P x⟫_ℂ = ⟪x, P x⟫_ℂ := by
      rw [← inner_P, ← ContinuousLinearMap.mul_apply, hPP]
    have h1 : ‖P x‖ ^ 2 ≤ ‖x‖ * ‖P x‖ := by
      have := norm_inner_le_norm (𝕜 := ℂ) x (P x)
      rw [← e, norm_inner_self'] at this
      exact this
    nlinarith [norm_nonneg (P x), norm_nonneg x]
  have hAn : ‖A‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by rw [one_mul]; exact hAc x)
  have hAsle : ∀ y, ‖star A y‖ ≤ ‖y‖ := by
    intro y
    calc ‖star A y‖ ≤ ‖star A‖ * ‖y‖ := (star A).le_opNorm y
      _ = ‖A‖ * ‖y‖ := by rw [norm_star]
      _ ≤ 1 * ‖y‖ := by gcongr
      _ = ‖y‖ := one_mul _
  set V := P * star A * P with hV
  have hVM : V ∈ M := mul_mem (mul_mem hPM (star_mem hA)) hPM
  have hVle : ∀ y, ‖V y‖ ≤ ‖y‖ := by
    intro y
    rw [hV, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
    exact (hPle _).trans ((hAsle _).trans (hPle y))
  have hVψ : V ψ = P (star A ψ) := by
    rw [hV, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hPψ]
  have hVψn : 1 ≤ ‖V ψ‖ := by
    have e : ⟪V ψ, B ψ⟫_ℂ = (a : ℂ) := by
      rw [hVψ, ← inner_P, hPB, star_inner_left, hAB, inner_smul_right, inner_self_cplx, hψ]
      simp
    have h1 : a ≤ ‖V ψ‖ * ‖B ψ‖ := by
      have := norm_inner_le_norm (𝕜 := ℂ) (V ψ) (B ψ)
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at this
      exact this
    by_contra hlt
    push_neg at hlt
    have : ‖V ψ‖ * ‖B ψ‖ < a := by
      calc ‖V ψ‖ * ‖B ψ‖ ≤ ‖V ψ‖ * a := mul_le_mul_of_nonneg_left hBψ (norm_nonneg _)
      _ < 1 * a := mul_lt_mul_of_pos_right hlt ha
      _ = a := one_mul a
    linarith
  have hiso : star V (V ψ) = ψ := iso_of_norm V hVle ψ (by rw [hψ]; exact hVψn)
  have hVP : V * P = V := by rw [hV, mul_assoc, hPP]
  have hPV : P * V = V := by rw [hV, ← mul_assoc, ← mul_assoc, hPP]
  have hVV : star V * V = P := by
    have hZM : P - star V * V ∈ M := sub_mem hPM (mul_mem (star_mem hVM) hVM)
    have hZψ : (P - star V * V) ψ = 0 := by
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, hiso, hPψ, sub_self]
    have h0 := hfaith _ hZM hZψ
    rw [sub_mul, hPP, mul_assoc, hVP, sub_eq_zero] at h0
    exact h0.symm
  have hsV : star V = P * A * P := by
    rw [hV]; simp only [star_mul, star_star, hPsa, mul_assoc]
  set W := V + (1 - P) with hW
  have hWM : W ∈ M := add_mem hVM (sub_mem (one_mem M) hPM)
  have hsW : star W = star V + (1 - P) := by
    rw [hW, star_add, star_sub, star_one, hPsa]
  have hWW : star W * W = 1 := by
    have e1 : star V * (1 - P) = 0 := by
      rw [hsV, mul_sub, mul_one, mul_assoc (P * A) P P, hPP, sub_self]
    have e2 : (1 - P) * V = 0 := by
      rw [sub_mul, one_mul, hPV, sub_self]
    have e3 : (1 - P) * (1 - P) = 1 - P := by
      rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hPP]; abel
    rw [hsW, hW, add_mul, mul_add, mul_add, hVV, e1, e2, e3]; abel
  have hWW' := hfin W hWM hWW
  have hWsψ : star W ψ = P (A ψ) := by
    rw [hsW, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, hPψ, sub_self, add_zero, hsV, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply, hPψ]
  have e : ⟪star W ψ, star W ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
    rw [star_inner_left, ← ContinuousLinearMap.mul_apply, hWW', ContinuousLinearMap.one_apply]
  rw [inner_self_cplx, inner_self_cplx, hψ] at e
  have e' : ‖star W ψ‖ ^ 2 = 1 ^ 2 := Complex.ofReal_injective e
  have hle : ‖star W ψ‖ ≤ a := by rw [hWsψ]; exact (hPle _).trans hAψ
  nlinarith [norm_nonneg (star W ψ)]

end P2M_fd6fef59

open P2M_fd6fef59 in
theorem solution {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R T : BlockMat d H) (ψ : H) (h : IsBipartite M φ R T ψ) :
    ¬ IsFiniteAlg (M : Set (H →L[ℂ] H)) ∧ ¬ IsFiniteAlg (M.commutant : Set (H →L[ℂ] H)) := by
  obtain ⟨hR, hT, hRc, hTc, hψ, heq⟩ := h
  have hR' : ∀ i j, R i j ∈ M := fun i j => hR i j
  have hT' : ∀ i j, T i j ∈ M.commutant := fun i j => hT i j
  have h3 : ∀ a c, R a φ.zero (T c φ.zero ψ) =
      if a = c then ((φ.α a : ℝ) : ℂ) • ψ else 0 := by
    intro a c
    have := congrFun (congrFun heq a) c
    rw [amp_eq] at this
    rw [this]
    rfl
  have hRT : ∀ a c, R a φ.zero * T c φ.zero = T c φ.zero * R a φ.zero := by
    intro a c
    exact (VonNeumannAlgebra.mem_commutant_iff.mp (hT' c φ.zero)) _ (hR' a φ.zero)
  have h3' : ∀ a, T a φ.zero (R a φ.zero ψ) = ((φ.α a : ℝ) : ℂ) • ψ := by
    intro a
    rw [← ContinuousLinearMap.mul_apply, ← hRT, ContinuousLinearMap.mul_apply, h3, if_pos rfl]
  have hnα : ∀ a, ‖((φ.α a : ℝ) : ℂ) • ψ‖ = φ.α a := by
    intro a
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (φ.pos a), hψ, mul_one]
  have hTψ : ∀ c, ‖T c φ.zero ψ‖ = φ.α c := by
    apply col_norm_eq φ T hTc ψ hψ
    intro c
    have e : ‖R c φ.zero (T c φ.zero ψ)‖ = φ.α c := by rw [h3, if_pos rfl, hnα]
    rw [← e]
    exact entry_le R hRc φ.zero c _
  have hRψ : ∀ a, ‖R a φ.zero ψ‖ = φ.α a := by
    apply col_norm_eq φ R hRc ψ hψ
    intro a
    have e : ‖T a φ.zero (R a φ.zero ψ)‖ = φ.α a := by rw [h3', hnα]
    rw [← e]
    exact entry_le T hTc φ.zero a _
  have hα0 : φ.α φ.zero < 1 := by
    have h1 := alpha_sq_lt_one φ φ.zero
    have h2 := φ.pos φ.zero
    nlinarith
  constructor
  · obtain ⟨P, hPM, hPsa, hPP, hPψ, hPB, hfaith⟩ := exists_supp M ψ
    exact key_nonfinite M ψ hψ P hPM hPsa hPP hPψ hfaith (R φ.zero φ.zero) (T φ.zero φ.zero)
      (hR' _ _) (entry_le R hRc φ.zero φ.zero) (hPB _ (hT' _ _)) (φ.α φ.zero) (φ.pos _) hα0
      (by rw [h3, if_pos rfl]) (hRψ _).le (hTψ _).le
  · obtain ⟨P, hPM, hPsa, hPP, hPψ, hPB, hfaith⟩ := exists_supp M.commutant ψ
    have hRcc : ∀ i j, R i j ∈ M.commutant.commutant := by
      rw [VonNeumannAlgebra.commutant_commutant]; exact hR'
    exact key_nonfinite M.commutant ψ hψ P hPM hPsa hPP hPψ hfaith (T φ.zero φ.zero)
      (R φ.zero φ.zero) (hT' _ _) (entry_le T hTc φ.zero φ.zero) (hPB _ (hRcc _ _))
      (φ.α φ.zero) (φ.pos _) hα0 (h3' _) (hTψ _).le (hRψ _).le
