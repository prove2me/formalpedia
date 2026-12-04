-- Prove2me | Theorems.hex_18.hex_04.Thm_Formalism_L2_SG_NGAnalytic_frameInputs_unscale
-- name    : Formalism.L2.SG.NGAnalytic.frameInputs_unscale
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:47:29.141634+00:00
-- url     : https://prove2.me/theorems/18040a97-e2bb-5b05-b16e-505adcfc7975
-- title:
--   NGAnalytic: frame Inputs unscale
-- statement:
--   The NGAnalytic construction uses the frame Inputs unscale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGAnalytic.lean#L52-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGAnalytic.lean#L52-L60

import Mathlib
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGAnalytic
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.NGAnalytic.frameInputs_unscale {P : Type} [Fintype P] {κ : ℝ} {B : S3.MassData P} {rd g : ℝ} {r k f : ℕ} {Irat Ire : ℝ}
    (h : PN.FrameInputs B rd g r k f Irat Ire) : PN.FrameInputs (unscale κ B) rd g r k f (Irat * κ) (Ire * κ) := by sorry
