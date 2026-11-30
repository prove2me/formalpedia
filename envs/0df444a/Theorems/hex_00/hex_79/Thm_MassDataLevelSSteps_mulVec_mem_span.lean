-- Prove2me | Theorems.hex_00.hex_79.Thm_MassDataLevelSSteps_mulVec_mem_span
-- name    : MassDataLevelSSteps.mulVec_mem_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:52:44.453953+00:00
-- url     : https://prove2.me/theorems/0079b44f-58fc-598a-a485-a608b3394e0f
-- title:
--   Mass Data Level SSteps: mul Vec mem span
-- statement:
--   The Mass Data Level SSteps construction uses the mul Vec mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/UnipotentIntegralInLevel.lean#L97-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/UnipotentIntegralInLevel.lean#L97-L119

import Mathlib
import Definitions.hex_c5.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviFixesAnisotropic
import Definitions.hex_dd.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviInt
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_93.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_K2uGrpHolds
import Definitions.hex_ca.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdxLift
import Definitions.hex_59.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_NLevelHolds
import Definitions.hex_8f.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_UnipotentIntegralInLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped TensorProduct
open Matrix
variable (I : Formalism.MainNotions.S.AutInst)

theorem MassDataLevelSSteps.mulVec_mem_span (p : HeightOneSpectrum (𝓞 I.F)) (M : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Af I.F))
    (hM : ∀ v, v ≠ p → M.map (PI.FinKW.psiV I v) = 0) {m : ℕ} (Y : Fin m → Fin I.n → I.E) (s : Set (Fin m))
    (w : VA I)
    (h : (M.map (PI.FinKW.psiV I p)) *ᵥ PI.FinKW.vecV I p w ∈ spanR (F := I.F) (Fv I.F p) Y s) :
    M *ᵥ w ∈ Submodule.span (I.E ⊗[I.F] Af I.F) ((fun a => incl I (Y a)) '' s) := by sorry
