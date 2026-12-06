-- Prove2me | solution 1 for GlobalTheory.TrEll.RealClasses.card_pos_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:15:29.705473+00:00
-- url     : https://prove2.me/submissions/12dc905b-d27e-4261-9f9d-f50970252b40

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_b9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryTorusRealPlaceTensorEqComplexPowStatement
import Definitions.hex_44.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableEmbeddingEquiv
import Definitions.hex_f3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceCompactTorusClassesCompactWeylCosets
import Theorems.hex_4a.hex_99.Thm_GlobalTheory_TrEll_RealClasses_form_diagonal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TrEll.RealClasses
section Mat
variable {r : ℕ}
private lemma eq_zero_of_mem_span_single_of_not {r : ℕ} (p : Fin r → Prop) (w : Fin r → ℂ)
    (hw : w ∈ Submodule.span ℂ (Set.range fun i : {i // p i} => (Pi.single i.1 1 : Fin r → ℂ))) :
    ∀ k, ¬ p k → w k = 0 := by
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    intro k hk
    have hne : k ≠ i.1 := fun h => hk (by rw [h]; exact i.2)
    simp [Pi.single_apply, hne]
  | zero => intro k _; rfl
  | add y z _ _ hy hz => intro k hk; simp [hy k hk, hz k hk]
  | smul a y _ hy => intro k hk; simp [hy k hk]
end Mat
end GlobalTheory.TrEll.RealClasses
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TrEll.RealClasses
section Mat
variable {r : ℕ}
private lemma eq_zero_of_sum_weighted_normSq_nonpos {r : ℕ} (x : Fin r → ℝ) (w : Fin r → ℂ) (hw : ∀ k, ¬ 0 < x k → w k = 0)
    (hs : ∑ k, x k * Complex.normSq (w k) ≤ 0) : w = 0 := by
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ x k * Complex.normSq (w k) := by
    intro k _
    by_cases hk : 0 < x k
    · exact mul_nonneg hk.le (Complex.normSq_nonneg _)
    · rw [hw k hk, map_zero, mul_zero]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hs (Finset.sum_nonneg hnn))
  funext k
  by_cases hk : 0 < x k
  · rcases mul_eq_zero.1 (hz k (Finset.mem_univ k)) with h0 | h0
    · exact absurd h0 hk.ne'
    · exact Complex.normSq_eq_zero.1 h0
  · exact hw k hk
end Mat
end GlobalTheory.TrEll.RealClasses
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.RealClasses
variable {r : ℕ}
theorem solution (d x : Fin r → ℝ) (N : Matrix (Fin r) (Fin r) ℂ)
    (h : Nᴴ * Matrix.diagonal (fun i => (d i : ℂ)) * N = Matrix.diagonal fun i => (x i : ℂ)) :
    Fintype.card {i // 0 < x i} ≤ Fintype.card {i // 0 < d i} := by
  classical
  have key : ∀ w : Fin r → ℂ, ∑ k, d k * Complex.normSq ((N *ᵥ w) k) = ∑ k, x k * Complex.normSq (w k) := by
    intro w
    have e1 := form_diagonal d (N *ᵥ w)
    have e2 := form_diagonal x w
    have e3 : star (N *ᵥ w) ⬝ᵥ (Matrix.diagonal (fun i => (d i : ℂ)) *ᵥ (N *ᵥ w)) =
        star w ⬝ᵥ (Matrix.diagonal (fun i => (x i : ℂ)) *ᵥ w) := by
      rw [← h]
      simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]
    exact_mod_cast e1.symm.trans (e3.trans e2)
  have li : ∀ p : Fin r → Prop, LinearIndependent ℂ (fun i : {i // p i} => (Pi.single i.1 1 : Fin r → ℂ)) := by
    intro p
    have := (Pi.basisFun ℂ (Fin r)).linearIndependent.comp (Subtype.val : {i // p i} → Fin r) Subtype.val_injective
    simpa [Function.comp_def] using this
  have hv : LinearIndependent ℂ (Matrix.mulVecLin N ∘ fun i : {i // 0 < x i} => (Pi.single i.1 1 : Fin r → ℂ)) := by
    refine (li _).map ?_
    rw [Submodule.disjoint_def]
    intro w hw hk
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hk
    refine eq_zero_of_sum_weighted_normSq_nonpos x w (eq_zero_of_mem_span_single_of_not _ w hw) ?_
    rw [← key, hk]
    simp
  have hvw : Disjoint (Submodule.span ℂ (Set.range (Matrix.mulVecLin N ∘ fun i : {i // 0 < x i} => (Pi.single i.1 1 : Fin r → ℂ))))
      (Submodule.span ℂ (Set.range fun j : {j // ¬ 0 < d j} => (Pi.single j.1 1 : Fin r → ℂ))) := by
    rw [Submodule.disjoint_def]
    intro z hz1 hz2
    rw [Set.range_comp, Submodule.span_image, Submodule.mem_map] at hz1
    obtain ⟨w, hw, rfl⟩ := hz1
    have hsupp := eq_zero_of_mem_span_single_of_not _ _ hz2
    rw [Matrix.mulVecLin_apply] at hsupp ⊢
    have hle : ∑ k, d k * Complex.normSq ((N *ᵥ w) k) ≤ 0 := by
      refine Finset.sum_nonpos fun k _ => ?_
      by_cases hk : 0 < d k
      · rw [hsupp k (not_not.2 hk), map_zero, mul_zero]
      · exact mul_nonpos_iff.2 (Or.inr ⟨not_lt.1 hk, Complex.normSq_nonneg _⟩)
    rw [key] at hle
    rw [eq_zero_of_sum_weighted_normSq_nonpos x w (eq_zero_of_mem_span_single_of_not _ w hw) hle, Matrix.mulVec_zero]
  have hli := LinearIndependent.sum_type hv (li fun j => ¬ 0 < d j) hvw
  have hc := hli.fintype_card_le_finrank
  rw [Fintype.card_sum, Module.finrank_fin_fun] at hc
  have h1 := Fintype.card_subtype_compl (fun j => 0 < d j)
  have h2 := Fintype.card_subtype_le (fun j => 0 < d j)
  simp only [Fintype.card_fin] at h1 h2
  omega
