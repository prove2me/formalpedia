-- Prove2me | Theorems.hex_1a.hex_b2.Thm_P2M_MassDataIdxSteps_latBasisAll_holds__0436bd8d5c2d
-- name    : P2M_MassDataIdxSteps_latBasisAll_holds__0436bd8d5c2d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:37:59.993216+00:00
-- url     : https://prove2.me/theorems/1ab25f26-476c-5b1c-ae18-54b1120ccd27
-- title:
--   P2 M Mass Data Idx Steps lat Basis All holds  0436bd8d5c2d: P2 M Mass Data Idx Steps lat Basis All holds  0436bd8d5c2d
-- statement:
--   The P2 M Mass Data Idx Steps lat Basis All holds  0436bd8d5c2d construction uses the P2 M Mass Data Idx Steps lat Basis All holds  0436bd8d5c2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/CharZeroAdicCompletion.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/CharZeroAdicCompletion.lean#L68-L70

import Mathlib
import Definitions.hex_51.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FirstEmbeddingAlgebraMap
import Definitions.hex_69.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatTop
import Definitions.hex_76.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CharZeroAdicCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets NumberField IsDedekindDomain Formalism.BasicNotions
  Formalism.L2.SG.HidaSetting
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)

theorem P2M_MassDataIdxSteps_latBasisAll_holds__0436bd8d5c2d : LatBasisAll X p := by sorry

alias «MassDataIdxSteps».«latBasisAll_holds'» := P2M_MassDataIdxSteps_latBasisAll_holds__0436bd8d5c2d
