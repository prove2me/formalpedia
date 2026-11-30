-- Prove2me | solution 1 for PositivityTheory.Xgn.GermHodgeLattice.exists_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:39:28.5099+00:00
-- url     : https://prove2.me/submissions/34ecc34c-91df-4e0b-8dfd-875ff40a2886

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_9d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalDataBaseChangeStatement
import Definitions.hex_f3.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalHermitianActionPairingStatement
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_cb.hex_5e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_GermHodgeLatticeExists
import Theorems.hex_52.hex_3b.Thm_PositivityTheory_Xgn_GermHodgeLattice_decomp
import Theorems.hex_7c.hex_ae.Thm_PositivityTheory_Xgn_GermHodgeLattice_mp_sum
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GermHodgeLattice
variable {R Ω : Type} [CommRing R] [Field Ω] {d : ℕ}
namespace PositivityTheory.Xgn.GermHodgeLattice
theorem _root_.solution (f : R →+* Ω) {J : Type} [Fintype J] (w : J → (Fin d → R) × (Fin d → R))
    (hw : Submodule.span R (Set.range w) = ⊤) :
    ∃ s : Set R, s.Finite ∧ ∀ A : Subring Ω, (∀ r ∈ s, f r ∈ A) →
      ∀ T : ((Fin d → Ω) × (Fin d → Ω)) →ₗ[Ω] (Fin d → Ω) × (Fin d → Ω),
        stdLat A T = Submodule.span A (Set.range fun i => T (mp f (w i))) := by
  choose c hc using fun y => (Submodule.mem_span_range_iff_exists_fun R).1 (hw.ge (Submodule.mem_top (x := y)))
  refine ⟨Set.range (fun k : Fin d × J => c (Pi.single k.1 1, 0) k.2) ∪
    Set.range (fun k : Fin d × J => c (0, Pi.single k.1 1) k.2) ∪
    Set.range (fun k : Fin d × J => (w k.2).1 k.1) ∪ Set.range (fun k : Fin d × J => (w k.2).2 k.1),
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _),
    fun A hA T => le_antisymm ?_ ?_⟩
  · have key : ∀ y, (∀ k, f (c y k) ∈ A) → T (mp f y) ∈ Submodule.span A (Set.range fun i => T (mp f (w i))) := by
      intro y hy
      rw [← hc y, mp_sum, map_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ (⟨_, hy k⟩ : A) (Submodule.subset_span ⟨k, rfl⟩)
    rw [stdLat, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    rw [decomp y, map_add, map_sum, map_sum]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_) (Submodule.sum_mem _ fun i _ => ?_) <;>
      rw [map_smul]
    · refine Submodule.smul_mem _ (⟨_, (hy i).1⟩ : A) ?_
      convert key (Pi.single i 1, 0) fun k => hA _ (Or.inl (Or.inl (Or.inl ⟨(i, k), rfl⟩))) using 2
      ext j <;> simp [mp, Pi.single_apply, apply_ite f]
    · refine Submodule.smul_mem _ (⟨_, (hy i).2⟩ : A) ?_
      convert key (0, Pi.single i 1) fun k => hA _ (Or.inl (Or.inl (Or.inr ⟨(i, k), rfl⟩))) using 2
      ext j <;> simp [mp, Pi.single_apply, apply_ite f]
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨_, fun i => ⟨hA _ (Or.inl (Or.inr ⟨(i, k), rfl⟩)), hA _ (Or.inr ⟨(i, k), rfl⟩)⟩, rfl⟩
end PositivityTheory.Xgn.GermHodgeLattice
