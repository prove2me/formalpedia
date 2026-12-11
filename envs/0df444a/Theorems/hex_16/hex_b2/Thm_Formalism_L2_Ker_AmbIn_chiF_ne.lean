-- Prove2me | Theorems.hex_16.hex_b2.Thm_Formalism_L2_Ker_AmbIn_chiF_ne
-- name    : Formalism.L2.Ker.AmbIn.chiF_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T08:17:55.459887+00:00
-- url     : https://prove2.me/theorems/16b2ca63-83a2-52b7-b4d2-a0b27abc89a4
-- title:
--   Amb In: chi F ne
-- statement:
--   The Amb In construction uses the chi F ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/Smooth.lean#L256-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/Smooth.lean#L256-L259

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
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp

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

theorem Formalism.L2.Ker.AmbIn.chiF_ne (h : d.what₂.embLL.comp d.embE = d.host.φ₀) (hχ : Cd.TaylorLogMetric.IsChi (carD d) I.χ) (i j : ℕ)
    {N : Submodule (𝓞 d.X.E) (Sp d.X.E (d.R.N i))} {N' : Submodule (𝓞 d.X.E) (Sp d.X.E (d.R.N j))} (hN : IsSdLat N) (hN' : IsSdLat N') :
    I.amb.chiF (d.R.N i) (d.R.N j) N N' ≠ 0 := by sorry
