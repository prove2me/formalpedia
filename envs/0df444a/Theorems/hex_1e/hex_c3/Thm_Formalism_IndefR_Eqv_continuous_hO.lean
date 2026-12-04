-- Prove2me | Theorems.hex_1e.hex_c3.Thm_Formalism_IndefR_Eqv_continuous_hO
-- name    : Formalism.IndefR.Eqv.continuous_hO
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:24:41.552107+00:00
-- url     : https://prove2.me/theorems/1ec3154c-2a4f-5409-95a2-3318edf049a8
-- title:
--   Eqv: continuous h O
-- statement:
--   The Eqv construction uses the continuous h O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/SobSympl.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/SobSympl.lean#L34-L37

import Definitions.hex_3a.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SymplOHSmulRight
import Definitions.hex_9a.hex_af.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobSympl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D}
set_option maxHeartbeats 1000000

theorem Formalism.IndefR.Eqv.continuous_hO : Continuous fun p : WO S T × WO S T => hO S T p.1 p.2 := by sorry
