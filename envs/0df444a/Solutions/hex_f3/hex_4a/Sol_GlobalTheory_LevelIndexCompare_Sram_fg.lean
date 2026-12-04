-- Prove2me | solution 1 for GlobalTheory.LevelIndexCompare.Sram_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:06:48.379707+00:00
-- url     : https://prove2.me/submissions/63be7876-0986-42ef-9e65-fcdebe4be937

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
import Theorems.hex_7c.hex_d2.Thm_Formalism_BasicNotions_D7_Sram_eq
import Theorems.hex_93.hex_7d.Thm_Formalism_BasicNotions_D7_ramL_fg
import Theorems.hex_cb.hex_62.Thm_Formalism_BasicNotions_D7_val_nonneg_iff
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelIndexCompare
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke.IndexAtLevelRanks
variable (D : D7) (u : D.what₂.Word)
namespace GlobalTheory.LevelIndexCompare
theorem _root_.solution (w : D.what₂.places.Pl) : (LT.Sram D u w).FG := by
  rw [D.Sram_eq u w]
  obtain ⟨s, hs⟩ := D.ramL_fg u
  refine ⟨s, le_antisymm (Submodule.span_mono ?_) ?_⟩
  · rw [← hs]; exact Submodule.subset_span
  · unfold locW
    rw [Submodule.span_le, ← hs]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    | smul r y _ hy =>
      have hr : (r : D.what₂.LL) ∈ LT.Ow D w := (D.val_nonneg_iff w r).2 ((D.plEq w).valuation_le_one r)
      have : r • y = (⟨r, hr⟩ : LT.Ow D w) • y := by
        rw [Subring.smul_def]; exact (algebraMap_smul D.what₂.LL r y).symm
      rw [this]
      exact Submodule.smul_mem _ _ hy
end GlobalTheory.LevelIndexCompare
