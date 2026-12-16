-- Prove2me | solution 1 for Formalism.L2.Ker.AmbIn.eSmooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:26:15.775603+00:00
-- url     : https://prove2.me/submissions/54d8e05a-8b22-4c7e-9440-268bb3a476dd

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
import Theorems.hex_d7.hex_79.Thm_Formalism_L2_Ker_Cd_ambOf_eSmooth
import Theorems.hex_7a.hex_0f.Thm_Formalism_L2_Ker_Cd_isCurveIdeal_ccK
import Theorems.hex_78.hex_1e.Thm_Formalism_L2_Ker_seamD_ok
import Theorems.hex_2a.hex_4b.Thm_Formalism_L2_Ker_AmbIn_ambient_isTwelfthRootDisc
import Theorems.hex_31.hex_18.Thm_P2M_Formalism_L2_Ker_AmbIn___ne_4ae2ec2e67e4
import Theorems.hex_5d.hex_93.Thm_Formalism_BasicNotions_factNEven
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
namespace Formalism.L2.Ker
namespace AmbIn
theorem _root_.solution (h : d.what₂.embLL.comp d.embE = d.host.φ₀) (i j : ℕ) : I.amb.ESmooth (d.R.N i) (d.R.N j) :=
  Cd.ambOf_eSmooth (seamD d) I.B I.χ I.cD (seamD_ok d h) (Cd.isCurveIdeal_ccK (carD d)) I.ambient_isTwelfthRootDisc I.δ_ne (factNEven d.R i) (factNEven d.R j)
end AmbIn
end Formalism.L2.Ker
