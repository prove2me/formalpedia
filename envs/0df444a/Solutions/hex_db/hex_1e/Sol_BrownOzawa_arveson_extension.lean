-- Prove2me | solution 1 for BrownOzawa.arveson_extension
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T11:13:59.49262+00:00
-- url     : https://prove2.me/submissions/c125547a-3a03-48d2-b3e8-94b8e6adb43b

import Definitions.hex_84.hex_7a.Def_BrownOzawa_Arveson
import Theorems.hex_6f.hex_4b.Thm_BrownOzawa_IsOperatorSystem_exists_cp_extension
import Theorems.hex_ac.hex_b4.Thm_BrownOzawa_cstarMatrix_clm_nonneg_iff
import Theorems.hex_ce.hex_51.Thm_BrownOzawa_cstarMatrix_nonneg_iff
import Definitions.hex_fe.hex_6d.Def_BrownOzawa_BlockOperator
import Definitions.hex_48.hex_5c.Def_BrownOzawa_OperatorSystem
import Definitions.hex_1b.hex_c7.Def_BrownOzawa_Nuclear
import Definitions.hex_4a.hex_cc.Def_BrownOzawa_Stinespring
import Mathlib

/-!
# Arveson's extension theorem (Brown–Ozawa, Theorem 1.6.1)

Let `E ⊆ A` be an operator system in a unital C⋆-algebra and `φ : E → 𝔹(H)` a contractive
completely positive map. Then `φ` extends to a contractive completely positive map `A → 𝔹(H)`
(`BrownOzawa.arveson_extension`).

The proof is the one in the book. For a finite set `S ⊆ H`, let `b` be an orthonormal basis of
`W = span S` and compress `φ` to `φ_S : E → Mₖ(ℂ)`, `φ_S(x)_ij = ⟪bᵢ, φ(x) bⱼ⟫`. This is completely
positive, so it extends to `A` by Corollary 1.5.16 (`IsOperatorSystem.exists_cp_extension`).
Putting the extension back on `H` through `T ↦ ∑ᵢⱼ Tᵢⱼ |bᵢ⟩⟨bⱼ|` gives a contractive completely
positive map `Φ_S : A → 𝔹(H)` which agrees with `φ` on `E` when compressed to `W`. A limit of the
`Φ_S` along an ultrafilter finer than the filter of finite sets converges in the weak operator
topology. We take this limit entrywise, on the scalars `⟪ξ, Φ_S(a) η⟫`, and rebuild the operator by
the Riesz representation theorem; positivity of the amplifications is read off from quadratic forms
through `BrownOzawa.cstarMatrix_clm_nonneg_iff`.
-/

open scoped ComplexOrder InnerProductSpace Topology CStarAlgebra
open ContinuousLinearMap Filter

noncomputable section

namespace BrownOzawa

namespace Arveson

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Matrices acting through a finite family of vectors -/



omit [CompleteSpace H] in
lemma inner_matOp {k : ℕ} (b : Fin k → H) (T : CStarMatrix (Fin k) (Fin k) ℂ) (ξ η : H) :
    ⟪ξ, matOp b T η⟫_ℂ = ∑ i, ∑ j, T i j * (⟪ξ, b i⟫_ℂ * ⟪b j, η⟫_ℂ) := by
  simp only [matOp, LinearMap.coe_mk, AddHom.coe_mk, sum_apply, inner_sum, smul_apply,
    smulRight_apply, innerSL_apply_apply, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [CompleteSpace H] in
/-- Expanding `⟪∑ uᵢ bᵢ, T (∑ wⱼ bⱼ)⟫`. -/
lemma inner_comb {k : ℕ} (b : Fin k → H) (T : H →L[ℂ] H) (u w : Fin k → ℂ) :
    ⟪∑ i, u i • b i, T (∑ j, w j • b j)⟫_ℂ = ∑ i, ∑ j, star (u i) * ⟪b i, T (b j)⟫_ℂ * w j := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.star_def]
  ring


/-- `T ↦ ∑ᵢⱼ Tᵢⱼ |bᵢ⟩⟨bⱼ|` is completely positive. -/
lemma matOp_cp {k : ℕ} (b : Fin k → H) (n : ℕ)
    (M : CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin k) (Fin k) ℂ)) (hM : 0 ≤ M) :
    0 ≤ M.map (matOp b) := by
  refine (cstarMatrix_clm_nonneg_iff _).mpr fun ξ => ?_
  have h := (cstarMatrix_nonneg_iff M).mp hM fun p i => ⟪b i, ξ p⟫_ℂ
  convert h using 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  change ⟪ξ p, matOp b (M p q) (ξ q)⟫_ℂ = _
  rw [inner_matOp]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, inner_conj_symm]
  ring

omit [CompleteSpace H] in
/-- An operator whose matrix coefficients are bounded by `C ‖ξ‖ ‖η‖` has norm at most `C`. -/
lemma opNorm_le_of_inner {T : H →L[ℂ] H} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ξ η, ‖⟪ξ, T η⟫_ℂ‖ ≤ C * ‖ξ‖ * ‖η‖) : ‖T‖ ≤ C := by
  refine opNorm_le_bound _ hC fun η => ?_
  have h1 : ‖T η‖ ^ 2 ≤ C * ‖T η‖ * ‖η‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact (RCLike.re_le_norm _).trans (h (T η) η)
  rcases (norm_nonneg (T η)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

/-! ### Compression to the span of a finite set -/

section

variable (S : Finset H)







omit [CompleteSpace H] in
lemma inner_bas (i j : Fin (dim S)) : ⟪bas S i, bas S j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ (W S)).orthonormal i j



omit [CompleteSpace H] in
lemma proj_of_mem {ξ : H} (hξ : ξ ∈ W S) : proj S ξ = ξ := by
  have h := (stdOrthonormalBasis ℂ (W S)).sum_repr' ⟨ξ, hξ⟩
  have h2 := congrArg Subtype.val h
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
  exact h2

omit [CompleteSpace H] in
lemma inner_bas_proj (i : Fin (dim S)) (ξ : H) : ⟪bas S i, proj S ξ⟫_ℂ = ⟪bas S i, ξ⟫_ℂ := by
  simp only [proj, inner_sum, inner_smul_right, inner_bas, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [CompleteSpace H] in
lemma inner_proj_left (ξ y : H) :
    ⟪proj S ξ, y⟫_ℂ = ∑ i, starRingEnd ℂ ⟪bas S i, ξ⟫_ℂ * ⟪bas S i, y⟫_ℂ := by
  simp only [proj, sum_inner, inner_smul_left]

omit [CompleteSpace H] in
lemma norm_proj_le (ξ : H) : ‖proj S ξ‖ ≤ ‖ξ‖ := by
  have h1 : ⟪proj S ξ, proj S ξ⟫_ℂ = ⟪proj S ξ, ξ⟫_ℂ := by
    rw [inner_proj_left, inner_proj_left]
    simp only [inner_bas_proj]
  have h2 : ‖proj S ξ‖ ^ 2 ≤ ‖proj S ξ‖ * ‖ξ‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h1]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  rcases (norm_nonneg (proj S ξ)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

omit [CompleteSpace H] in
lemma inner_matOp_eq (T : H →L[ℂ] H) (ξ η : H) :
    ⟪ξ, matOp (bas S) (CStarMatrix.ofMatrix fun i j => ⟪bas S i, T (bas S j)⟫_ℂ) η⟫_ℂ =
      ⟪proj S ξ, T (proj S η)⟫_ℂ := by
  rw [inner_matOp, proj, proj, inner_comb]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, inner_conj_symm]
  change ⟪bas S i, T (bas S j)⟫_ℂ * _ = _
  ring

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {E : Submodule ℂ A}



end

end Arveson

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {E : Submodule ℂ A}



namespace Arveson

variable {φ : E →ₗ[ℂ] (H →L[ℂ] H)}

lemma compress_cp (S : Finset H) (hφ : IsCompletelyPositiveOnB φ) :
    IsOperatorSystem.IsCompletelyPositiveOn (compress S φ) := by
  intro n X hX hX0
  refine (cstarMatrix_nonneg_iff _).mpr fun v => ?_
  have h := sum_inner_nonneg_of_nonneg _ (hφ n X hX hX0) fun p => ∑ i, v p i • bas S i
  convert h using 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [inner_comb]
  rfl


variable (hE : IsOperatorSystem E) (hφ : IsCompletelyPositiveOnB φ)

include hE hφ in
/-- `Φ_S : A → 𝔹(H)`: a completely positive extension of the compression `φ_S`, put back on `H`. -/
theorem exists_big (hφ1 : ‖φ hE.one‖ ≤ 1) (S : Finset H) :
    ∃ Φ : A →CP (H →L[ℂ] H),
      (∀ (x : E) (ξ η : H), ⟪ξ, Φ x η⟫_ℂ = ⟪proj S ξ, φ x (proj S η)⟫_ℂ) ∧ ∀ a, ‖Φ a‖ ≤ ‖a‖ := by
  obtain ⟨Ψ, hΨ⟩ := hE.exists_cp_extension (compress S φ) (compress_cp S hφ)
  let Φ : A →CP (H →L[ℂ] H) := cpComp ⟨matOp (bas S), matOp_cp (bas S)⟩ Ψ
  have hin : ∀ (x : E) (ξ η : H), ⟪ξ, Φ x η⟫_ℂ = ⟪proj S ξ, φ x (proj S η)⟫_ℂ := fun x ξ η => by
    show ⟪ξ, matOp (bas S) (Ψ x) η⟫_ℂ = _
    rw [hΨ]
    exact inner_matOp_eq S (φ x) ξ η
  refine ⟨Φ, hin, fun a => ?_⟩
  have h1 : ‖Φ 1‖ ≤ 1 := by
    refine opNorm_le_of_inner zero_le_one fun ξ η => ?_
    show ‖⟪ξ, Φ ((hE.one : E) : A) η⟫_ℂ‖ ≤ _
    rw [hin]
    calc ‖⟪proj S ξ, φ hE.one (proj S η)⟫_ℂ‖ ≤ ‖proj S ξ‖ * (‖φ hE.one‖ * ‖proj S η‖) :=
          (norm_inner_le_norm _ _).trans (by gcongr; exact le_opNorm _ _)
      _ ≤ ‖ξ‖ * (1 * ‖η‖) := by
          gcongr
          · exact norm_proj_le S ξ
          · exact norm_proj_le S η
      _ = 1 * ‖ξ‖ * ‖η‖ := by ring
  calc ‖Φ a‖ ≤ ‖Φ 1‖ * ‖a‖ := norm_map_le _ a
    _ ≤ 1 * ‖a‖ := by gcongr
    _ = ‖a‖ := one_mul _

/-! ### The ultralimit -/



omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma eventually_mem (ξ : H) : ∀ᶠ S in ((ufil : Ultrafilter (Finset H)) : Filter (Finset H)), ξ ∈ S :=
  Ultrafilter.of_le (atTop : Filter (Finset H)) <|
    (eventually_ge_atTop {ξ}).mono fun _ h => h (Finset.mem_singleton_self ξ)



variable (Ψ : Finset H → (A →CP (H →L[ℂ] H)))



variable (hΨ : ∀ (S : Finset H) (a : A), ‖Ψ S a‖ ≤ ‖a‖)





include hΨ in
lemma lim_add (a a' : A) (ξ η : H) :
    lim Ψ (a + a') ξ η = lim Ψ a ξ η + lim Ψ a' ξ η := by
  refine tendsto_nhds_unique (tendsto_lim Ψ hΨ _ ξ η) ?_
  have := (tendsto_lim Ψ hΨ a ξ η).add (tendsto_lim Ψ hΨ a' ξ η)
  simpa only [map_add, add_apply, inner_add_right] using this

include hΨ in
lemma lim_smul (c : ℂ) (a : A) (ξ η : H) : lim Ψ (c • a) ξ η = c * lim Ψ a ξ η := by
  refine tendsto_nhds_unique (tendsto_lim Ψ hΨ _ ξ η) ?_
  have := (tendsto_lim Ψ hΨ a ξ η).const_mul c
  simpa only [map_smul, smul_apply, inner_smul_right] using this











include hΨ in
lemma lim_mem (hin : ∀ (S : Finset H) (x : E) (ξ η : H),
      ⟪ξ, Ψ S x η⟫_ℂ = ⟪proj S ξ, φ x (proj S η)⟫_ℂ) (x : E) (ξ η : H) :
    lim Ψ x ξ η = ⟪ξ, φ x η⟫_ℂ := by
  refine tendsto_nhds_unique (tendsto_lim Ψ hΨ _ ξ η) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_mem ξ, eventually_mem η] with S hξ hη
  rw [hin, proj_of_mem S (Submodule.subset_span hξ), proj_of_mem S (Submodule.subset_span hη)]

include hΨ in
lemma lim_cp {n : ℕ} (M : CStarMatrix (Fin n) (Fin n) A) (hM : 0 ≤ M) (ξ : Fin n → H) :
    0 ≤ ∑ p, ∑ q, lim Ψ (M p q) (ξ p) (ξ q) := by
  have ht := tendsto_finsetSum Finset.univ fun p _ =>
    tendsto_finsetSum Finset.univ fun q _ => tendsto_lim Ψ hΨ (M p q) (ξ p) (ξ q)
  refine ge_of_tendsto' ht fun S => ?_
  exact sum_inner_nonneg_of_nonneg _ ((Ψ S).map_cstarMatrix_nonneg M hM) ξ

/-! ### Back to operators -/





lemma inner_op (a : A) (ξ η : H) : ⟪ξ, op Ψ hΨ a η⟫_ℂ = lim Ψ a ξ η := by
  rw [← inner_conj_symm, op, InnerProductSpace.continuousLinearMapOfBilin_apply]
  simp [form, LinearMap.mkContinuous₂_apply]

lemma op_add (a a' : A) : op Ψ hΨ (a + a') = op Ψ hΨ a + op Ψ hΨ a' :=
  ContinuousLinearMap.ext fun η => ext_inner_left ℂ fun ξ => by
    rw [add_apply, inner_add_right]
    simp only [inner_op, lim_add Ψ hΨ]

lemma op_smul (c : ℂ) (a : A) : op Ψ hΨ (c • a) = c • op Ψ hΨ a :=
  ContinuousLinearMap.ext fun η => ext_inner_left ℂ fun ξ => by
    rw [smul_apply, inner_smul_right]
    simp only [inner_op, lim_smul Ψ hΨ]

lemma op_cp (n : ℕ) (M : CStarMatrix (Fin n) (Fin n) A) (hM : 0 ≤ M) :
    0 ≤ M.map (op Ψ hΨ) := by
  refine (cstarMatrix_clm_nonneg_iff _).mpr fun ξ => ?_
  have h := lim_cp Ψ hΨ M hM ξ
  convert h using 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  exact inner_op Ψ hΨ (M p q) (ξ p) (ξ q)

end Arveson

end BrownOzawa
end

/-!
# Arveson's extension theorem (Brown–Ozawa, Theorem 1.6.1)

Let `E ⊆ A` be an operator system in a unital C⋆-algebra and `φ : E → 𝔹(H)` a contractive
completely positive map. Then `φ` extends to a contractive completely positive map `A → 𝔹(H)`
(`BrownOzawa.arveson_extension`).

The proof is the one in the book. For a finite set `S ⊆ H`, let `b` be an orthonormal basis of
`W = span S` and compress `φ` to `φ_S : E → Mₖ(ℂ)`, `φ_S(x)_ij = ⟪bᵢ, φ(x) bⱼ⟫`. This is completely
positive, so it extends to `A` by Corollary 1.5.16 (`IsOperatorSystem.exists_cp_extension`).
Putting the extension back on `H` through `T ↦ ∑ᵢⱼ Tᵢⱼ |bᵢ⟩⟨bⱼ|` gives a contractive completely
positive map `Φ_S : A → 𝔹(H)` which agrees with `φ` on `E` when compressed to `W`. A limit of the
`Φ_S` along an ultrafilter finer than the filter of finite sets converges in the weak operator
topology. We take this limit entrywise, on the scalars `⟪ξ, Φ_S(a) η⟫`, and rebuild the operator by
the Riesz representation theorem; positivity of the amplifications is read off from quadratic forms
through `BrownOzawa.cstarMatrix_clm_nonneg_iff`.
-/

open scoped ComplexOrder InnerProductSpace Topology CStarAlgebra
open ContinuousLinearMap Filter

noncomputable section

section
open BrownOzawa

section
open BrownOzawa.Arveson

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Matrices acting through a finite family of vectors -/

/-! ### Compression to the span of a finite set -/

section

variable (S : Finset H)

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {E : Submodule ℂ A}

end

end

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {E : Submodule ℂ A}

section
open BrownOzawa.Arveson

variable {φ : E →ₗ[ℂ] (H →L[ℂ] H)}

variable (hE : IsOperatorSystem E) (hφ : IsCompletelyPositiveOnB φ)

/-! ### The ultralimit -/

variable (Ψ : Finset H → (A →CP (H →L[ℂ] H)))

variable (hΨ : ∀ (S : Finset H) (a : A), ‖Ψ S a‖ ≤ ‖a‖)

/-! ### Back to operators -/

end
theorem solution (hE : IsOperatorSystem E) (φ : E →ₗ[ℂ] (H →L[ℂ] H))
    (hφ : IsCompletelyPositiveOnB φ) (hφ1 : ∀ x : E, ‖φ x‖ ≤ ‖(x : A)‖) :
    ∃ Φ : A →CP (H →L[ℂ] H), (∀ x : E, Φ x = φ x) ∧ ∀ a, ‖Φ a‖ ≤ ‖a‖ := by
  have h1 : ‖φ hE.one‖ ≤ 1 := (hφ1 hE.one).trans (by
    show ‖(1 : A)‖ ≤ 1
    rcases subsingleton_or_nontrivial A with h | h
    · simp [Subsingleton.elim (1 : A) 0]
    · rw [CStarRing.norm_one])
  choose Ψ hin hΨ using Arveson.exists_big hE hφ h1
  let Φ : A →CP (H →L[ℂ] H) :=
    ⟨⟨⟨Arveson.op Ψ hΨ, Arveson.op_add Ψ hΨ⟩, Arveson.op_smul Ψ hΨ⟩, Arveson.op_cp Ψ hΨ⟩
  refine ⟨Φ, fun x => ?_, fun a => ?_⟩
  · refine ContinuousLinearMap.ext fun η => ext_inner_left ℂ fun ξ => ?_
    show ⟪ξ, Arveson.op Ψ hΨ x η⟫_ℂ = _
    rw [Arveson.inner_op, Arveson.lim_mem Ψ hΨ hin]
  · show ‖Arveson.op Ψ hΨ a‖ ≤ ‖a‖
    refine Arveson.opNorm_le_of_inner (norm_nonneg a) fun ξ η => ?_
    rw [Arveson.inner_op]
    exact Arveson.norm_lim_le Ψ hΨ a ξ η
