-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.gammaPExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T21:00:10.645626+00:00
-- url     : https://prove2.me/submissions/5eca9f7c-e343-42e9-9aae-1917d0b63f09

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_7c.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_aa.hex_77.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerPerPair
import Definitions.hex_d6.hex_dd.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KernelLatticeT0Exists
import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerFourSq
import Definitions.hex_39.hex_87.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerExtC
import Definitions.hex_e1.hex_63.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerSelfDual
import Definitions.hex_b5.hex_71.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerSplit
import Definitions.hex_57.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerDetOrd
import Definitions.hex_41.hex_cb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerDetFin
import Definitions.hex_91.hex_ff.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerTens
import Definitions.hex_fc.hex_69.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerLocIso
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_51.hex_53.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_BaseExP
import Theorems.hex_5e.hex_b1.Thm_Formalism_L2_Ker_Cd_kQuad
import Theorems.hex_61.hex_ab.Thm_Formalism_L2_Ker_Cd_conjOnK
import Theorems.hex_54.hex_fe.Thm_Formalism_L2_Ker_Cd_gammaPExists_of
import Theorems.hex_25.hex_41.Thm_Formalism_L2_Ker_Cd_gammaZeroExists
import Theorems.hex_7c.hex_52.Thm_Formalism_L2_Ker_Cd_mmSelfDual
import Theorems.hex_2f.hex_f2.Thm_Formalism_L2_Ker_Cd_splitKSplits
import Theorems.hex_67.hex_ed.Thm_kernel_local_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open NumberField Formalism.BasicNotions Classical IntermediateField
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd
open Formalism.MainNotions Formalism.FrobeniusOrbits
variable (D : Car)
namespace Formalism.L2.Ker.Cd
theorem _root_.solution : GammaPExists D :=
  gammaPExists_of kernel_local_iso (kQuad D) (conjOnK D) (splitKSplits D) (mmSelfDual D) (gammaZeroExists D)
end Formalism.L2.Ker.Cd
