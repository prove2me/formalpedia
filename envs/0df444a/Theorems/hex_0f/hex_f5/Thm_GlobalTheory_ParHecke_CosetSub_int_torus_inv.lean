-- Prove2me | Theorems.hex_0f.hex_f5.Thm_GlobalTheory_ParHecke_CosetSub_int_torus_inv
-- name    : GlobalTheory.ParHecke.CosetSub.int_torus_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:27:31.743487+00:00
-- url     : https://prove2.me/theorems/0ff5d53b-ec79-557c-a7b9-4ff3fbf50a14
-- title:
--   Coset Sub: int torus inv
-- statement:
--   The Coset Sub construction uses the int torus inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SumIntegralIndicatorCosetsKernelSubspaces.lean#L163-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SumIntegralIndicatorCosetsKernelSubspaces.lean#L163-L180

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_23.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumIntegralIndicatorCosetsKernelSubspaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
open GlobalTheory GlobalTheory.ParHecke GlobalTheory.ParHecke.CosetSub
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {D D' : Type} [Fintype D] [DecidableEq D]

theorem GlobalTheory.ParHecke.CosetSub.int_torus_inv {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k) (s : Finset D) :
    ∀ i j, ((torusElt k D ϖ (-indic s))⁻¹).1 i j ∈ 𝒪[k] := by sorry
