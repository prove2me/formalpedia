-- Prove2me | Theorems.hex_2c.hex_ab.Thm_Formalism_L2_Ker_host_selfDual
-- name    : Formalism.L2.Ker.host_selfDual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:16:42.270855+00:00
-- url     : https://prove2.me/theorems/2cabc496-a024-5df0-ba3a-7b5bb9f3edb9
-- title:
--   Ker: host self Dual
-- statement:
--   The Ker construction uses the host self Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/BaseEx.lean#L186-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/BaseEx.lean#L186-L187

import Mathlib
import Definitions.hex_e0.hex_11.Def_Formalism_LocalToGlobal_KernelLattices_BaseEx
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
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
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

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
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.MainNotions Formalism.FrobeniusOrbits
variable {R : Ranks} (H : Host R)

theorem Formalism.L2.Ker.host_selfDual : PI.KerIso.SelfDualI H.K H.conj H.AA0 := by sorry
