-- Prove2me | Theorems.hex_07.hex_a5.Thm_Formalism_IndefR_Eqv_meas_FDM
-- name    : Formalism.IndefR.Eqv.meas_FDM
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:18:29.302719+00:00
-- url     : https://prove2.me/theorems/07a5428c-aa2d-5e8a-86f4-6bfb9bd57730
-- title:
--   Eqv: meas FDM
-- statement:
--   The Eqv construction uses the meas FDM property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/FDMSubCompact.lean#L60-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/FDMSubCompact.lean#L60-L69

import Definitions.hex_a0.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedLem
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_96.hex_b4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FDMSubCompact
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
  IsDedekindDomain NumberField Formalism.IndefR.PHeisFC
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open scoped Classical

theorem Formalism.IndefR.Eqv.meas_FDM (m n : ℕ) : MeasurableSet (FDM D m n) := by sorry
