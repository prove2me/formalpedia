-- Prove2me | Theorems.hex_06.hex_fb.Thm_GlobalTheory_CompanionTheory_WignerShift_update_eq_uPlus
-- name    : GlobalTheory.CompanionTheory.WignerShift.update_eq_uPlus
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:22:26.231427+00:00
-- url     : https://prove2.me/theorems/06fb2d4a-5339-5cbc-b3a7-9ce4c0cac0bb
-- title:
--   Wigner Shift: update eq u Plus
-- statement:
--   The Wigner Shift construction uses the update eq u Plus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/WeylGroupActions/UpdateEqUMinus.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/WeylGroupActions/UpdateEqUMinus.lean#L15-L22

import Mathlib
import Definitions.hex_43.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShiftAtRExistsEq
import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Definitions.hex_3d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsShiftedTypesLowerBound
import Definitions.hex_4e.hex_ea.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_TypeExponentsConsecutiveGapStatement
import Definitions.hex_f1.hex_cc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_WignerMapContinuousRepStatement
import Definitions.hex_93.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_WignerMapPolynomialOperatorStatement
import Definitions.hex_f0.hex_53.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_WignerMapUpperBoundStatement
import Definitions.hex_02.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_WignerPlusMinusDecompositionStatement
import Definitions.hex_86.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_UpdateEqUMinus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WignerShift

theorem GlobalTheory.CompanionTheory.WignerShift.update_eq_uPlus (u : ℕ → ℝ) (l n₀ : ℕ) :
    Function.update u (l + 1) (u (l + 1) + (n₀ : ℝ)) = uPlus u l n₀ := by sorry
