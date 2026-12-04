-- Prove2me | solution 1 for GlobalTheory.AutQuot.NU_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:45:25.569619+00:00
-- url     : https://prove2.me/submissions/8a2cfade-a6d7-4b3a-86da-0bf1db177067

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UnitriangularLatticeStabiliserSubFrameAutomorphi
import Definitions.hex_fa.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralOfUnimodular
import Definitions.hex_c8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameInnerDifferByRationalUnipotentStatement
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_8d.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LiftsConjugateUnderStabilizer
import Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLatticeRepresentativeNormalisedStatement
import Definitions.hex_9d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryUnitriangularizingFlagStabilizerStatement
import Definitions.hex_09.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeAutomorphismsEqAdaptedModUnipotent
import Theorems.hex_42.hex_83.Thm_GlobalTheory_AutQuot_ind_eq_one_iff
import Theorems.hex_46.hex_3d.Thm_GlobalTheory_AutQuot_mem_NLam_iff
import Theorems.hex_5a.hex_45.Thm_GlobalTheory_AutQuot_mem_ker_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AutQuot
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : LV D)
namespace GlobalTheory.AutQuot
theorem _root_.solution : (NU F0 Λ : Set (GV D)) = NLam Λ (lf D F0) := by
  ext n
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (mem_NLam_iff F0 Λ _).2 ⟨a.2, (ind_eq_one_iff F0 Λ a).1 ((mem_ker_iff F0 Λ a).1 ha)⟩
  · intro hn
    have h := (mem_NLam_iff F0 Λ n).1 hn
    exact ⟨⟨n, h.1⟩, (mem_ker_iff F0 Λ _).2 ((ind_eq_one_iff F0 Λ ⟨n, h.1⟩).2 h.2), rfl⟩
end GlobalTheory.AutQuot
