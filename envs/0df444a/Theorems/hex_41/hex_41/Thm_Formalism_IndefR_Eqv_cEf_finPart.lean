-- Prove2me | Theorems.hex_41.hex_41.Thm_Formalism_IndefR_Eqv_cEf_finPart
-- name    : Formalism.IndefR.Eqv.cEf_finPart
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:27:27.321038+00:00
-- url     : https://prove2.me/theorems/4141a4ca-e385-5a4b-a3d0-e9908f575549
-- title:
--   Eqv: c Ef fin Part
-- statement:
--   The Eqv construction uses the c Ef fin Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/SobFrame.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/SobFrame.lean#L29-L36

import Definitions.hex_9d.hex_d8.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThetaSquareIntegrable
import Mathlib
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_7a.hex_90.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobFrame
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
variable {D : D7}

theorem Formalism.IndefR.Eqv.cEf_finPart (x : AE D) : cEf D (finPart D x) = fun a => (cED D x a).2 := by sorry
