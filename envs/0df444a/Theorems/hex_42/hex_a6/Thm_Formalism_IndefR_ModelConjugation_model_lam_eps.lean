-- Prove2me | Theorems.hex_42.hex_a6.Thm_Formalism_IndefR_ModelConjugation_model_lam_eps
-- name    : Formalism.IndefR.ModelConjugation.model_lam_eps
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:15:42.093891+00:00
-- url     : https://prove2.me/theorems/42a65176-3087-56a6-bc19-972853748d13
-- title:
--   Model Conjugation: model lam eps
-- statement:
--   The Model Conjugation construction uses the model lam eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RankZerothComponentEq.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RankZerothComponentEq.lean#L84-L88

import Definitions.hex_0e.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_ModelConjugation
import Definitions.hex_1a.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesParameterPos
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_41.hex_15.Def_Formalism_LocalToGlobal_IndefiniteReal_RankZerothComponentEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open Formalism Formalism.IndefR Formalism.IndefR.ModelConjugation
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.ModelConjugation.model_lam_eps (D : D7) (M : DSModel (D.sp.Y 0) (parB (tparRec D) 0)) (τ : D.what₂.Tau) :
    (∀ a : Fin (D.sp.Y 0).rank, M.lam τ a = -((lamAt (D.hc τ) ((D.sp.Y 0).rank - 1 - a) : ℚ) : ℝ)) ∧
      ∀ a : Fin (D.sp.Y 0).rank, M.ε τ a = sgA D.R ((D.sp.Y 0).rank - 1 - a) := by sorry
