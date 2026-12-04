-- Prove2me | Theorems.hex_2b.hex_f2.Thm_Formalism_IndefR_ModelConjugation_isEnum_parB_rec
-- name    : Formalism.IndefR.ModelConjugation.isEnum_parB_rec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:57:38.063417+00:00
-- url     : https://prove2.me/theorems/2bf2cba0-d919-50df-a46d-907699cfcf19
-- title:
--   Model Conjugation: is Enum par B rec
-- statement:
--   The Model Conjugation construction uses the is Enum par B rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RankZerothComponentEq.lean#L57-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RankZerothComponentEq.lean#L57-L72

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

theorem Formalism.IndefR.ModelConjugation.isEnum_parB_rec (D : D7) (τ : D.what₂.Tau) (n : ℕ) (hn : n = D.R.r) :
    IsEnum (parB (tparRec D) 0 τ) (fun a : Fin n => -((lamAt (D.hc τ) (n - 1 - a) : ℚ) : ℝ))
      (fun a : Fin n => sgA D.R (n - 1 - a)) := by sorry
