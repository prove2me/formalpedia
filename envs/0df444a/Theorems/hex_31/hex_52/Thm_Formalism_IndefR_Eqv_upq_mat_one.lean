-- Prove2me | Theorems.hex_31.hex_52.Thm_Formalism_IndefR_Eqv_upq_mat_one
-- name    : Formalism.IndefR.Eqv.upq_mat_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:47:34.78003+00:00
-- url     : https://prove2.me/theorems/3152b33e-06d7-5079-9562-369d17a14e94
-- title:
--   Eqv: upq mat one
-- statement:
--   The Eqv construction uses the upq mat one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MeasLev.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MeasLev.lean#L13-L13

import Definitions.hex_1a.hex_d4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasFr
import Definitions.hex_36.hex_24.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.Eqv.upq_mat_one {p q : ℕ} : UpqT.mat (1 : UpqT p q) = 1 := by sorry
