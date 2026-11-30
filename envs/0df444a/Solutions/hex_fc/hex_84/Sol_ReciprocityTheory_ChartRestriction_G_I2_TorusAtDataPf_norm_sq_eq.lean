-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.TorusAtDataPf.norm_sq_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:20:26.8209+00:00
-- url     : https://prove2.me/submissions/e9c85b24-896e-4bdc-ac86-40c3a338aedd

import Definitions.hex_37.hex_1b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtDataPfA
import Definitions.hex_bd.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtDataPf
import Theorems.hex_25.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_I2_TorusAtDataPf_sum_castLE_eq
import Theorems.hex_1e.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_I2_TorusAtDataPf_sum_shift_eq
import Theorems.hex_77.hex_f5.Thm_ReciprocityTheory_ChartRestriction_G_I2_TorusAtDataPf_conj_conj_X
import Theorems.hex_37.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_I2_TorusAtDataPf_cols_linInd
import Theorems.hex_7e.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_I2_TorusAtDataPf_maj_eq_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.I2.TorusAtDataPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.I2.TorusAtDataPf
theorem _root_.solution (X : Data E r) (x : Frame X.Ψ r) (A : TorusAt X x) (v : Fin r → E) :
    ‖A.φ v‖ ^ 2 = ∑ τ : X.Ψ, X.c τ * X.maj x τ (Data.emb τ.1 v) := by
  classical
  have hc : ∀ τ : X.Ψ, 0 ≤ X.c τ := fun τ => by unfold Data.c; positivity
  have hmaj : ∀ τ : X.Ψ, X.maj x τ (Data.emb τ.1 v) =
      ∑ b : Fin r, ‖hermC τ.1 X.Gm (Data.emb τ.1 v) (A.e τ b)‖ ^ 2 := fun τ =>
    maj_eq_sum X τ (A.e τ) (A.e_orth τ) x (A.e_flag τ X.p0 X.p0_le) (cols_linInd X x A τ) _
  let F : (E →+* ℂ) → ℝ := fun σ => ∑ a : Fin (A.T.dim σ), ‖A.φ v ⟨σ, a⟩‖ ^ 2
  have hpos : ∀ τ : X.Ψ, F τ.1 = X.c τ * ∑ b ∈ Finset.univ.filter (fun b : Fin r => (b : ℕ) < X.p0),
      ‖hermC τ.1 X.Gm (Data.emb τ.1 v) (A.e τ b)‖ ^ 2 := by
    intro τ
    have hle : A.T.dim τ.1 ≤ r := by rw [A.dim_pos τ]; exact X.p0_le
    have e1 : ∀ a : Fin (A.T.dim τ.1), ‖A.φ v ⟨τ.1, a⟩‖ ^ 2 =
        X.c τ * ‖hermC τ.1 X.Gm (Data.emb τ.1 v) (A.e τ (Fin.castLE hle a))‖ ^ 2 := by
      intro a
      rw [A.coord_pos τ a v, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (hc τ)]
    show ∑ a : Fin (A.T.dim τ.1), ‖A.φ v ⟨τ.1, a⟩‖ ^ 2 = _
    rw [Finset.sum_congr rfl fun a _ => e1 a, ← Finset.mul_sum,
      sum_castLE_eq hle (fun b => ‖hermC τ.1 X.Gm (Data.emb τ.1 v) (A.e τ b)‖ ^ 2), A.dim_pos τ]
  have hneg : ∀ τ : X.Ψ, F (ComplexEmbedding.conjugate τ.1) =
      X.c τ * ∑ b ∈ Finset.univ.filter (fun b : Fin r => ¬ (b : ℕ) < X.p0),
        ‖hermC τ.1 X.Gm (Data.emb τ.1 v) (A.e τ b)‖ ^ 2 := by
    intro τ
    have hlt : ∀ a : Fin (A.T.dim (ComplexEmbedding.conjugate τ.1)), X.p0 + a.1 < r := by
      intro a
      have h1 : a.1 < r - X.p0 := lt_of_lt_of_eq a.2 (A.dim_neg τ)
      have := X.p0_le
      omega
    have e1 : ∀ a : Fin (A.T.dim (ComplexEmbedding.conjugate τ.1)),
        ‖A.φ v ⟨ComplexEmbedding.conjugate τ.1, a⟩‖ ^ 2 =
          X.c τ * ‖hermC τ.1 X.Gm (Data.emb τ.1 v) (A.e τ ⟨X.p0 + a.1, hlt a⟩)‖ ^ 2 := by
      intro a
      rw [A.coord_neg τ a v, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (hc τ), Complex.norm_conj, norm_neg]
    show ∑ a : Fin (A.T.dim (ComplexEmbedding.conjugate τ.1)),
      ‖A.φ v ⟨ComplexEmbedding.conjugate τ.1, a⟩‖ ^ 2 = _
    rw [Finset.sum_congr rfl fun a _ => e1 a, ← Finset.mul_sum]
    congr 1
    exact sum_shift_eq X.p0_le (A.dim_neg τ) (fun b => ‖hermC τ.1 X.Gm (Data.emb τ.1 v) (A.e τ b)‖ ^ 2)
      (fun a => ⟨X.p0 + a.1, hlt a⟩) (fun a => rfl)
  have hsplit : ∑ σ, F σ = ∑ τ : X.Ψ, (F τ.1 + F (ComplexEmbedding.conjugate τ.1)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ => σ ∈ X.Ψ)]
    have hfilt : Finset.univ.filter (fun σ => σ ∈ X.Ψ) = X.Ψ := by ext; simp
    have hcomp : ∑ σ ∈ Finset.univ.filter (fun σ => σ ∉ X.Ψ), F σ =
        ∑ τ ∈ X.Ψ, F (ComplexEmbedding.conjugate τ) := by
      refine Finset.sum_nbij' (fun σ => ComplexEmbedding.conjugate σ)
        (fun τ => ComplexEmbedding.conjugate τ) ?_ ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        rw [X.cmType, conj_conj_X]
        exact hσ
      · intro τ hτ
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        exact (X.cmType τ).mp hτ
      · intro σ _; exact conj_conj_X σ
      · intro τ _; exact conj_conj_X τ
      · intro σ _; rw [conj_conj_X]
    rw [hfilt, hcomp, ← Finset.sum_add_distrib,
      ← Finset.sum_coe_sort X.Ψ (fun σ => F σ + F (ComplexEmbedding.conjugate σ))]
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
  show ∑ σ, F σ = _
  rw [hsplit]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [hpos τ, hneg τ, hmaj τ, ← mul_add, Finset.sum_filter_add_sum_filter_not]
end ReciprocityTheory.ChartRestriction.G.I2.TorusAtDataPf
