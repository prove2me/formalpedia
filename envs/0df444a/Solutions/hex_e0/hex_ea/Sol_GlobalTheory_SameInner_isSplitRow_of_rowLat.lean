-- Prove2me | solution 1 for GlobalTheory.SameInner.isSplitRow_of_rowLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:52:10.20049+00:00
-- url     : https://prove2.me/submissions/930a176e-b04f-4149-9c28-921c1aa10de4

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_e0.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStepOf
import Definitions.hex_46.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_FrameReduction
import Definitions.hex_d0.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_MeasureIsomorphismAtInfinity
import Definitions.hex_89.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SecondDualReduction
import Definitions.hex_1b.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_AdjointActionReduction
import Definitions.hex_74.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameInnerDifferByRationalUnipotent
import Theorems.hex_b2.hex_b2.Thm_PI_SRW_adjoint_action_reduction
import Theorems.hex_1d.hex_0b.Thm_PI_SRW_assembly_reduction
import Theorems.hex_7f.hex_f4.Thm_PI_SRW_coreStep_of
import Theorems.hex_50.hex_69.Thm_PI_SRW_frame_reduction
import Theorems.hex_eb.hex_a4.Thm_PI_SRW_measure_isomorphism_at_infinity
import Theorems.hex_22.hex_cc.Thm_PI_SRW_trace_reduction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SameInner
namespace GlobalTheory.SameInner
theorem _root_.solution (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (hR : IsRowLat D F0 Λ) :
    Formalism.L2.SG.Saturated.IsSplitRow D F0 Λ := by
  obtain ⟨_, ⟨hlat, huni, ⟨hz, _⟩, ⟨_, hprim⟩⟩, hX⟩ := hR
  exact PI.SRW.coreStep_of PI.SRW.frame_reduction PI.SRW.measure_isomorphism_at_infinity PI.SRW.assembly_reduction
    D.host.E (VS D) D.R.rS _ (Formalism.L2.SG.Saturated.aaS D) F0 Λ
    ⟨hlat, huni, hz, hprim, hX, fun a => (PI.SRW.adjoint_action_reduction D a).1, fun a => (PI.SRW.adjoint_action_reduction D a).2,
      PI.SRW.trace_reduction D⟩
end GlobalTheory.SameInner
