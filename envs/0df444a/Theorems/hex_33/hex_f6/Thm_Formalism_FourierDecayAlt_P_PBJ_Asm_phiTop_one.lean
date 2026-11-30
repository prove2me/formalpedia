-- Prove2me | Theorems.hex_33.hex_f6.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_phiTop_one
-- name    : Formalism.FourierDecayAlt.P.PBJ.Asm.phiTop_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:17:59.90651+00:00
-- url     : https://prove2.me/theorems/33f6b727-22e1-5452-8647-99b496bf8f9a
-- title:
--   Asm: phi Top one
-- statement:
--   The Asm construction uses the phi Top one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/KloostermanDensityOfParts.lean#L164-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/KloostermanDensityOfParts.lean#L164-L198

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_e3.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeBoundInBanachSpace
import Definitions.hex_f9.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BudgetTopConvergence
import Definitions.hex_c9.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InnerAveragingInputOfSliceData
import Definitions.hex_85.hex_a2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AveragingVanishes
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_a6.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostermanDensityOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Asm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem Formalism.FourierDecayAlt.P.PBJ.Asm.phiTop_one (β : ℂ) (σ : Equiv.Perm (Fin 1)) (d : Fin 1 → ℂ) (Φ : G.Mat 1 → V) :
    U.PhiTop (p := 1) (s := 0) β σ d Φ (fun x => x.elim0) = Φ (fun _ _ => d 0) := by sorry
