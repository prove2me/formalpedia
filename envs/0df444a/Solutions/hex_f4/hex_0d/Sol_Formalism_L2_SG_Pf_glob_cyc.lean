-- Prove2me | solution 1 for Formalism.L2.SG.Pf.glob_cyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:11:05.865483+00:00
-- url     : https://prove2.me/submissions/abea3379-d5e8-4fed-a9d3-f57c5d9bff1b

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_b1.hex_25.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrExistsMeasRep
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_e9.hex_0c.Def_Lemmata_GeneralBFactRightLast_Slot
import Definitions.hex_b6.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsBij
import Theorems.hex_c1.hex_03.Thm_Formalism_L2_SG_Pf_tens_mem_of
import Theorems.hex_e8.hex_80.Thm_Formalism_L2_SG_Pf_loc_cyc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows Formalism.L2.SG.RowsDef
variable (I : AutInst) {H : InfinitePlace I.F → Type} [∀ v, NormedAddCommGroup (H v)]
  [∀ v, InnerProductSpace ℂ (H v)]
  {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
namespace Formalism.L2.SG.Pf
theorem _root_.solution [∀ v, CompleteSpace (H v)]
    (σ : ∀ v, Matrix (Fin I.n) (Fin I.n) ℂ → (H v →L[ℂ] H v)) (w : ∀ v, H v)
    (hU : ∀ v, IsURepOn (UJset (I.ε v)) (σ v)) (hIrr : ∀ v, IsIrredOn (UJset (I.ε v)) (σ v))
    (hw : ∀ v, ‖w v‖ = 1)
    (σs : I.Ginf → (Hs →L[ℂ] Hs)) (tens : (∀ v, H v) → Hs) (htens : I.IsHilbTensor σ σs tens) :
    (Submodule.span ℂ (Set.range fun g : I.Ginf => σs g (tens w))).topologicalClosure = ⊤ := by
  classical
  have htin := htens.1
  obtain ⟨M, hM⟩ : ∃ M : Submodule ℂ Hs,
      M = (Submodule.span ℂ (Set.range fun g : I.Ginf => σs g (tens w))).topologicalClosure := ⟨_, rfl⟩
  rw [← hM]
  have hMc : IsClosed (M : Set Hs) := by
    rw [hM]
    exact Submodule.isClosed_topologicalClosure _
  have hall : ∀ x, tens x ∈ M := by
    refine tens_mem_of tens htin M hMc (fun v => Set.range fun g : Formalism.REAL.UJ (I.ε v) => σ v (umat g) (w v))
      (fun v => loc_cyc (hU v) (hIrr v) (hw v)) ?_
    intro x hx
    choose g hg using hx
    have hx' : tens x = σs g (tens w) := by
      rw [htens.2.1 g w]
      congr 1
      funext v
      exact (hg v).symm
    rw [hx', hM]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g, rfl⟩)
  rw [eq_top_iff]
  intro z _
  have hsub : (Submodule.span ℂ (Set.range tens) : Set Hs) ⊆ M :=
    Submodule.span_le.mpr (by rintro _ ⟨x, rfl⟩; exact hall x)
  exact hMc.closure_subset_iff.mpr hsub (htens.2.2 z)
end Formalism.L2.SG.Pf
