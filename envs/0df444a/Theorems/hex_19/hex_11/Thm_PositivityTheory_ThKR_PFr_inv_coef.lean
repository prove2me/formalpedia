-- Prove2me | Theorems.hex_19.hex_11.Thm_PositivityTheory_ThKR_PFr_inv_coef
-- name    : PositivityTheory.ThKR.PFr.inv_coef
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T22:55:22.079545+00:00
-- url     : https://prove2.me/theorems/1911fd41-f2f7-5836-a328-e2a6090dfc41
-- title:
--   PFr: inv coef
-- statement:
--   The PFr construction uses the inv coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelAbs.lean#L113-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelAbs.lean#L113-L119

import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_9c.hex_63.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LeHeightOfIsTorusElt
import Definitions.hex_69.hex_fc.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelAbs
import Theorems.hex_27.hex_b7.Thm_P2M_PositivityTheory_ThKEst_Sieg_rId_zero__7cc54c556a5a
import Theorems.hex_e8.hex_be.Thm_PositivityTheory_ThKEst_Sieg_rId_add
import Theorems.hex_b8.hex_a0.Thm_PositivityTheory_ThKEst_Sieg_rId_inf
import Theorems.hex_e7.hex_e4.Thm_PositivityTheory_ThKEst_Sieg_rId_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AdelicU GlobalTheory.SiegelSet
open Formalism.UG (cT)
open PositivityTheory.ThKEst (rId)
open PositivityTheory.ThKEst.Sieg (rId_add rId_zero' rId_snd rId_inf)
open PositivityTheory PositivityTheory.ThKR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
variable {R : Type} [CommRing R] {s : R →+* R} {Jm : Matrix (Fin n) (Fin n) R} {Xm Ym : Matrix (Fin n) (Fin r) R}

theorem PositivityTheory.ThKR.PFr.inv_coef (hF : PFr s Jm Xm Ym) {g : Matrix (Fin n) (Fin n) R} (hg : cT s g * Jm * g = Jm)
    {B : Matrix (Fin r) (Fin r) R} (hB : g * Xm = Xm * B) : cT s (cT s Xm * Jm * (g * Ym)) * B = 1 := by sorry
