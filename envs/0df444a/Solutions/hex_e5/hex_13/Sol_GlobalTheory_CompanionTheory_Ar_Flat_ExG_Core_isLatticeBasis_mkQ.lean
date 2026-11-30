-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core.isLatticeBasis_mkQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:17:08.287235+00:00
-- url     : https://prove2.me/submissions/ffde35b4-0d06-4b65-b234-a752282a929a

import Mathlib
import Definitions.hex_66.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigCoordApply
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantOrder
import Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValuationLatticeMatrixReduction
import Theorems.hex_c2.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExG_Core_filSpace_kerFil
import Theorems.hex_42.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExG_Core_mkQ_mem_eigenSub_iff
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
variable [Fintype S] [DecidableEq S] [Module w.valuationSubring W]
  [IsScalarTower w.valuationSubring C W]
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core
theorem _root_.solution (a : S → w.valuationSubring) (ha : Function.Injective a) (N : ℕ)
    (g : S → (Fin N → C) →ₗ[C] W) (τ : S) {p : ℕ} (v : Fin p → W)
    (hind : ∀ f : S → Fin N → C, ∑ s, g s (f s) = 0 → ∀ s, g s (f s) = 0)
    (hv : LinearIndependent C v)
    (hL : ∀ y, y ∈ Submodule.span w.valuationSubring (Set.range v) ↔
      y ∈ LinearMap.range (g τ) ∧ ∃ f ∈ freeLattice a N, ∑ s, g s (f s) = y)
    (u : Fin p → Fin N → C) (hu : ∀ i, g τ (u i) = v i) :
    IsLatticeBasis w (fun i => (filSpace (kerFil a N g) τ).mkQ (u i))
      (eigenSub (lie (freeLattice a N) (kerFil a N g)) τ) := by
  have hfs : ∀ x : Fin N → C, (filSpace (kerFil a N g) τ).mkQ x = 0 ↔ g τ x = 0 := by
    intro x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, filSpace_kerFil a ha N g τ,
      LinearMap.mem_ker]
  have hmem := mkQ_mem_eigenSub_iff a ha N g τ _ hind hL
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : g τ (∑ i, c i • u i) = 0 := (hfs _).1 (by
      rw [map_sum]
      simpa only [map_smul] using hc)
    rw [map_sum] at h1
    simp only [map_smul, hu] at h1
    exact Fintype.linearIndependent_iff.1 hv c h1
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (hmem _).2 (by rw [hu]; exact Submodule.subset_span ⟨i, rfl⟩)
    · intro zq hz
      obtain ⟨z, rfl⟩ := (filSpace (kerFil a N g) τ).mkQ_surjective zq
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun w.valuationSubring).1
        ((hmem z).1 hz)
      have h0 : (filSpace (kerFil a N g) τ).mkQ (z - ∑ i, (c i : C) • u i) = 0 := (hfs _).2 (by
        rw [map_sub, map_sum, sub_eq_zero, ← hc]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, hu]
        exact (algebraMap_smul C (c i) (v i)).symm)
      rw [map_sub, sub_eq_zero, map_sum] at h0
      rw [h0]
      refine sum_mem fun i _ => ?_
      rw [map_smul]
      rw [show (c i : C) • (filSpace (kerFil a N g) τ).mkQ (u i) =
        c i • (filSpace (kerFil a N g) τ).mkQ (u i) from algebraMap_smul C (c i) _]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core
