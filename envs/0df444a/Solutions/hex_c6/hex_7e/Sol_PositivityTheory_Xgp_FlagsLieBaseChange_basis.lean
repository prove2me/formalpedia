-- Prove2me | solution 1 for PositivityTheory.Xgp.FlagsLieBaseChange.basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:23:34.896162+00:00
-- url     : https://prove2.me/submissions/6c5571be-827e-4d7a-8bb4-a80739a6741b

import Mathlib
import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenUIsGenFam
import Definitions.hex_9f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompat
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_96.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackActionRing
import Definitions.hex_38.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceFieldExtension
import Definitions.hex_bb.hex_87.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HodgeComponentFactorPoint
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieBc
import Definitions.hex_97.hex_3d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsFlagsLieCompactDominated
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.FlagsLieBaseChange
namespace PositivityTheory.Xgp.FlagsLieBaseChange
theorem _root_.solution {F Ω V W : Type} [Field F] [Field Ω] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module Ω W]
    [Module.Finite F V] {i : F →+* Ω} {j : V →+ W} (hj : IsExtOver i j) (U : Submodule F V) (U' : Submodule Ω W)
    (h : U' = Submodule.span Ω (j '' (U : Set V))) {n : ℕ} (B : Module.Basis (Fin n) Ω U') :
    ∃ b : Fin n → V, LinearIndependent F b ∧ Submodule.span F (Set.range b) = U := by
  let b := Module.finBasis F U
  have h1 : LinearIndependent F (fun k => (b k : V)) := b.linearIndependent.map' U.subtype U.ker_subtype
  have h2 : Submodule.span F (Set.range fun k => (b k : V)) = U := by
    have := congrArg (Submodule.map U.subtype) b.span_eq
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at this
  have h3 := hj.2 _ _ h1
  have h4 : Submodule.span Ω (Set.range fun k => j (b k : V)) = U' := by
    rw [h]
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨k, rfl⟩
      exact ⟨_, (b k).2, rfl⟩
    · rintro _ ⟨e, he, rfl⟩
      rw [← h2] at he
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 he
      rw [map_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [hj.1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have h5 : Module.finrank F U = n := by
    have := finrank_span_eq_card h3
    rw [h4, Module.finrank_eq_card_basis B, Fintype.card_fin, Fintype.card_fin] at this
    exact this.symm
  subst h5
  exact ⟨_, h1, h2⟩
end PositivityTheory.Xgp.FlagsLieBaseChange
