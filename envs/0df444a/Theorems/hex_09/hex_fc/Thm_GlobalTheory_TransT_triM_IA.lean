-- Prove2me | Theorems.hex_09.hex_fc.Thm_GlobalTheory_TransT_triM_IA
-- name    : GlobalTheory.TransT.triM_IA
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:42:39.406839+00:00
-- url     : https://prove2.me/theorems/09fcf9b8-8887-555c-81d3-3de9ad8ffaaf
-- title:
--   Trans T: tri M IA
-- statement:
--   The Trans T construction uses the tri M IA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTermTranslateByAdaptedLatticeAutomorphisms.lean#L128-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTermTranslateByAdaptedLatticeAutomorphisms.lean#L128-L138

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_fe.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralRowFrameMapIsometry
import Definitions.hex_a4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameAdmissibleOfCongrUnitriangularStatement
import Definitions.hex_ee.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagCoefIntegralOfLocalIntegralStatement
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvUnitriangularMoveFrameMemFlagSubspaceStatement
import Definitions.hex_3f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTermTranslateByAdaptedLatticeAutomorphisms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TransT
open IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem GlobalTheory.TransT.triM_IA (P : HeightOneSpectrum (𝓞 E)) (w : Fin (r + 1) → Fin r → E) (hw : ∀ b c, IA P (w b c)) :
    ∀ c b, IA P (triM w c b) := by sorry
