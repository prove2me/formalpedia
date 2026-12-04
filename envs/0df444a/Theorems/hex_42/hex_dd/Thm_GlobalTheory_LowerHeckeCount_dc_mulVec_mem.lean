-- Prove2me | Theorems.hex_42.hex_dd.Thm_GlobalTheory_LowerHeckeCount_dc_mulVec_mem
-- name    : GlobalTheory.LowerHeckeCount.dc_mulVec_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:06:50.319874+00:00
-- url     : https://prove2.me/theorems/42dda68a-678d-55fb-bcb0-ecf6486995e3
-- title:
--   Lower Hecke Count: dc mul Vec mem
-- statement:
--   The Lower Hecke Count construction uses the dc mul Vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CardFilterLowerHeckeRepsEqRelIndexPow.lean#L26-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CardFilterLowerHeckeRepsEqRelIndexPow.lean#L26-L42

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_bd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BlockDetLowUEmb
import Definitions.hex_12.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardFilterLowerHeckeRepsEqRelIndexPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke GlobalTheory.LowerHecke
open Classical
noncomputable section
open GlobalTheory GlobalTheory.LowerHeckeCount
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {D : Type} [Fintype D] [DecidableEq D]

theorem GlobalTheory.LowerHeckeCount.dc_mulVec_mem {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k) {s : Finset D} {g : GL D k}
    (hg : ∃ κ ∈ KO k D, ∃ κ' ∈ KO k D, g = κ * torusElt k D ϖ (indic s) * κ') (v : D → k) (hv : v ∈ mLat k D) :
    g.1 *ᵥ v ∈ mLat k D := by sorry
