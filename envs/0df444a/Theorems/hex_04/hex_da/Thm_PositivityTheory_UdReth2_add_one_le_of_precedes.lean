-- Prove2me | Theorems.hex_04.hex_da.Thm_PositivityTheory_UdReth2_add_one_le_of_precedes
-- name    : PositivityTheory.UdReth2.add_one_le_of_precedes
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:22:01.024518+00:00
-- url     : https://prove2.me/theorems/04da9a71-40bf-5974-98ab-5840167744a9
-- title:
--   Ud Reth2: add one le of precedes
-- statement:
--   The Ud Reth2 construction uses the add one le of precedes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/TemperedEigenvalueNorms/AddOneLeOfPrecedes.lean#L14-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/TemperedEigenvalueNorms/AddOneLeOfPrecedes.lean#L14-L57

import Mathlib
import Definitions.hex_04.hex_e7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_TemperedEigenvalueNorms_Centred
import Definitions.hex_09.hex_fe.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_TemperedEigenvalueNorms_AddOneLeOfPrecedes
import Theorems.hex_61.hex_d0.Thm_GlobalTheory_LocGL_UnitaryOrder_add_one_le_of_precedes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open PositivityTheory PositivityTheory.UdReth2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.UdReth2.add_one_le_of_precedes (Δ Δ' : Segment k) (hΔ : IsCentred Δ) (hΔ' : IsCentred Δ') (x y : ℝ)
    (hP : (Δ.nu x).Precedes (Δ'.nu y)) : x + 1 ≤ y := by sorry
