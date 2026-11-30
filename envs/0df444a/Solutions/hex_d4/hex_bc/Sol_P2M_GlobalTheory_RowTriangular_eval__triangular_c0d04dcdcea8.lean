-- Prove2me | solution 1 for P2M_GlobalTheory_RowTriangular_eval__triangular_c0d04dcdcea8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:54:09.661671+00:00
-- url     : https://prove2.me/submissions/9236ffe3-01f5-4c81-925e-c5dfd4586824

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_bb.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_InvariantDerivationsCommuteFormalConnection
import Definitions.hex_27.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_WeightAddLeOfMemSupportDividedContraction
import Definitions.hex_ad.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InvariantOperatorValueTriangularChange
import Theorems.hex_17.hex_05.Thm_P2M_GlobalTheory_RowTriangular_eval__unip_450ff3a92c12
import Theorems.hex_dd.hex_ea.Thm_P2M_GlobalTheory_RowTriangular_eval__diag_83138e8c904f
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Wick.dividedContraction_one



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RowTriangular
open MvPolynomial
variable {Ty : Type} {r : Ty → ℕ} {n : ℕ} {k T : Type} [Field k] [CommRing T]
namespace GlobalTheory.RowTriangular
theorem _root_.solution [Infinite k] [Fintype Ty] (φ : k →+* T) {a : Ty → ℕ → ℕ}
    {P : MvPolynomial (Letter Ty r n) k} (hI : RowInv r n k P) (hD : RowDeg r n k a P)
    (c : ∀ σ, Fin (r σ) → Fin (r σ) → T) (hc : ∀ σ i j, i < j → c σ i j = 0) (hu : ∀ σ i, IsUnit (c σ i i))
    (y : Letter Ty r n → T) :
    eval₂Hom φ (fun ℓ : Letter Ty r n => ∑ j, c ℓ.1 ℓ.2.1 j * y ⟨ℓ.1, j, ℓ.2.2⟩) P =
      (∏ p : (Σ σ : Ty, Fin (r σ)), c p.1 p.2 p.2 ^ a p.1 p.2) * eval₂Hom φ y P := by
  classical
  let N : ∀ σ, Fin (r σ) → Fin (r σ) → T := fun σ i j => if j < i then ↑(hu σ i).unit⁻¹ * c σ i j else 0
  have hN : ∀ σ i j, i ≤ j → N σ i j = 0 := fun σ i j h => by simp [N, not_lt.2 h]
  have hfun : (fun ℓ : Letter Ty r n => ∑ j, c ℓ.1 ℓ.2.1 j * y ⟨ℓ.1, j, ℓ.2.2⟩) =
      fun ℓ => c ℓ.1 ℓ.2.1 ℓ.2.1 * (y ℓ + ∑ j, N ℓ.1 ℓ.2.1 j * y ⟨ℓ.1, j, ℓ.2.2⟩) := by
    funext ℓ
    rcases ℓ with ⟨σ, i, b⟩
    have e : ∀ j, c σ i j * y ⟨σ, j, b⟩ =
        (if j = i then c σ i i * y ⟨σ, i, b⟩ else 0) + c σ i i * (N σ i j * y ⟨σ, j, b⟩) := by
      intro j
      rcases lt_trichotomy j i with h | h | h
      · simp only [N, if_pos h, if_neg h.ne, zero_add]
        rw [← _root_.mul_assoc, ← _root_.mul_assoc, (hu σ i).mul_val_inv, _root_.one_mul]
      · subst h
        simp [N]
      · simp [N, h.ne', not_lt.2 h.le, hc σ i j h]
    dsimp only
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _), mul_add, Finset.mul_sum]
  have h1 := eval₂_diag φ hD (fun σ i => c σ i i) (fun ℓ => y ℓ + ∑ j, N ℓ.1 ℓ.2.1 j * y ⟨ℓ.1, j, ℓ.2.2⟩)
  have h2 := eval₂_unip φ hI N hN y
  rw [hfun]
  exact h1.trans (by rw [h2])
end GlobalTheory.RowTriangular
