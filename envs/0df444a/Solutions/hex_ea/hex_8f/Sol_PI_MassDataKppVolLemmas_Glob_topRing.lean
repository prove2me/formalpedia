-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.Glob_topRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:14:23.216134+00:00
-- url     : https://prove2.me/submissions/7b6088ab-8df1-4454-a01a-ac1ca52fdbe1

import Mathlib
import Definitions.hex_9b.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
import Definitions.hex_bb.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_LatticeOfEntriesIntegral
import Definitions.hex_ce.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_CoordFin
import Definitions.hex_c7.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_GlobMeasureEqRelIndexMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Topology Filter
open scoped ENNReal TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst)
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
namespace PI.MassDataKppVolLemmas
theorem _root_.solution : IsTopologicalRing (Af F ⊗[F] E) := by
  first
    | infer_instance
    | exact IsModuleTopology.isTopologicalRing (Af F) (Af F ⊗[F] E)
end PI.MassDataKppVolLemmas
