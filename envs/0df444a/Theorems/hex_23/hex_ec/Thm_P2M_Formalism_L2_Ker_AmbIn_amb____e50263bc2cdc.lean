-- Prove2me | Theorems.hex_23.hex_ec.Thm_P2M_Formalism_L2_Ker_AmbIn_amb____e50263bc2cdc
-- name    : P2M_Formalism_L2_Ker_AmbIn_amb____e50263bc2cdc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T09:11:26.85678+00:00
-- url     : https://prove2.me/theorems/23ec6c7a-0bc2-5795-b1d1-759397e46134
-- title:
--   P2 M Formalism L2 Ker Amb In amb    e50263bc2cdc: P2 M Formalism L2 Ker Amb In amb    e50263bc2cdc
-- statement:
--   The P2 M Formalism L2 Ker Amb In amb    e50263bc2cdc construction uses the P2 M Formalism L2 Ker Amb In amb    e50263bc2cdc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/Smooth.lean#L251-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/Smooth.lean#L251-L251

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_7c.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_StdOKP
import Definitions.hex_31.hex_b9.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_SelfDual
import Definitions.hex_51.hex_53.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_BaseExP
import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_7a.hex_82.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_Smooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.Jets
variable (d : ColDat)
variable {d} (I : AmbIn d)

theorem P2M_Formalism_L2_Ker_AmbIn_amb____e50263bc2cdc : I.amb.σ₀ = d.σ₀ := by sorry

alias «Formalism».«L2».«Ker».«AmbIn».«amb_σ₀» := P2M_Formalism_L2_Ker_AmbIn_amb____e50263bc2cdc
