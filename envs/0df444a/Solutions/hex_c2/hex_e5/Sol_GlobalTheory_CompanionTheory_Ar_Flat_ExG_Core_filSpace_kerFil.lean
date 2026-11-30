-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core.filSpace_kerFil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:46:15.200438+00:00
-- url     : https://prove2.me/submissions/a0007598-3e43-4827-9816-4efb26161d98

import Mathlib
import Definitions.hex_66.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigCoordApply
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantOrder
import Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValuationLatticeMatrixReduction
import Theorems.hex_be.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExG_Core_exists_clear_denom
import Theorems.hex_9a.hex_93.Thm_GlobalTheory_Div_kerFil
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open scoped NNReal
open NumberField GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core
variable {C : Type} [Field C] {w : Valuation C ℝ≥0} {S W : Type} [AddCommGroup W] [Module C W]
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core
theorem _root_.solution [Fintype S] [DecidableEq S] (a : S → w.valuationSubring)
    (ha : Function.Injective a) (N : ℕ) (g : S → (Fin N → C) →ₗ[C] W) (s : S) :
    filSpace (kerFil a N g) s = LinearMap.ker (g s) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, hf, rfl⟩
    exact hf.2 s
  · intro y hy
    obtain ⟨c, hc, hcy⟩ := exists_clear_denom (w := w) y
    let Q : Polynomial w.valuationSubring :=
      ∏ t ∈ Finset.univ.erase s, (Polynomial.X - Polynomial.C (a t))
    have hQ0 : ∀ t, t ≠ s → Q.eval (a t) = 0 := by
      intro t ht
      simp only [Q, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨ht, Finset.mem_univ t⟩) (by simp)
    have hQ : Q.eval (a s) ≠ 0 := by
      simp only [Q, Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun t ht => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.2 fun e => (Finset.mem_erase.1 ht).1 (ha e).symm
    have hQ' : ((Q.eval (a s) : w.valuationSubring) : C) ≠ 0 := fun e => hQ (Subtype.ext e)
    have hc' : (c : C) ≠ 0 := fun e => hc (Subtype.ext e)
    let d : C := ((Q.eval (a s) : w.valuationSubring) : C) * c
    have hd : d ≠ 0 := mul_ne_zero hQ' hc'
    have hmem : d • y ∈ filSpace (kerFil a N g) s := by
      refine Submodule.subset_span (Submodule.mem_map.2 ⟨Pi.single s (d • y), ⟨fun i => ?_, fun t => ?_⟩, by simp⟩)
      · refine ⟨Polynomial.C ⟨_, hcy i⟩ * Q, fun t => ?_⟩
        by_cases ht : t = s
        · subst ht
          simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul,
            Polynomial.eval_C, d]
          push_cast
          ring
        · rw [Pi.single_eq_of_ne ht, Polynomial.eval_mul, hQ0 t ht]
          simp
      · by_cases ht : t = s
        · subst ht
          rw [Pi.single_eq_same, map_smul, LinearMap.mem_ker.1 hy, smul_zero]
        · rw [Pi.single_eq_of_ne ht, map_zero]
    have h2 := Submodule.smul_mem _ d⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hd, one_smul] at h2
end GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core
