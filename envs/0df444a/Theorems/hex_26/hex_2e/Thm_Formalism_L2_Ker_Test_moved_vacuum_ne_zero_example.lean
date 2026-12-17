-- Prove2me | Theorems.hex_26.hex_2e.Thm_Formalism_L2_Ker_Test_moved_vacuum_ne_zero_example
-- name    : Formalism.L2.Ker.Test.moved_vacuum_ne_zero_example
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:27:43.721803+00:00
-- url     : https://prove2.me/theorems/262e6633-426b-55fe-bdbe-0570a8d5e357
-- title:
--   Test: moved vacuum ne zero example
-- statement:
--   The Test construction uses the moved vacuum ne zero example property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ColDatK.lean#L210-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ColDatK.lean#L210-L213

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_2b.hex_b7.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_BaseLinkOfNonzeroDelta
import Definitions.hex_51.hex_53.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_BaseExP
import Definitions.hex_7a.hex_82.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_Smooth
import Definitions.hex_96.hex_22.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_AmbOfENeSd
import Definitions.hex_78.hex_94.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_Imports
import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SplitPairOfGen
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_42.hex_79.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_XiEquivD
import Definitions.hex_d8.hex_75.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_XiEquivCOf
import Definitions.hex_7d.hex_c8.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColDatK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.MainNotions Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.Jets
open Formalism.L2.Ker.Test
open Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits

theorem Formalism.L2.Ker.Test.moved_vacuum_ne_zero_example : ∃ (δ : ℂ) (B : Cd.Base exampleCMData exampleCMData.host.ccK δ),
    B.thMoved 2 4 (Cd.StandardLatticesGL3.stdL exampleCMData 2) (Cd.StandardLatticesGL3.stdL exampleCMData 4) ≠ 0 := by sorry
