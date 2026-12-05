-- Prove2me | Theorems.hex_47.hex_50.Thm_P2M_GlobalTheory_SameInner_perp_e__32703257ffbe
-- name    : P2M_GlobalTheory_SameInner_perp_e__32703257ffbe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:08.441496+00:00
-- url     : https://prove2.me/theorems/4750cf73-4278-5711-b430-a23231092d88
-- title:
--   P2 M Global Theory Same Inner perp e  32703257ffbe: P2 M Global Theory Same Inner perp e  32703257ffbe
-- statement:
--   The P2 M Global Theory Same Inner perp e  32703257ffbe construction uses the P2 M Global Theory Same Inner perp e  32703257ffbe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowLatticesSameInnerDifferByRationalUnipotent.lean#L118-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowLatticesSameInnerDifferByRationalUnipotent.lean#L118-L119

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {e f fa fb : Fin r → S.V}

theorem P2M_GlobalTheory_SameInner_perp_e__32703257ffbe {w : S.V} (hw : ∀ a, S.hT (e a) w = 0) (a : Fin r) : S.hT w (e a) = 0 := by sorry

alias «GlobalTheory».«SameInner».«perp_e'» := P2M_GlobalTheory_SameInner_perp_e__32703257ffbe
