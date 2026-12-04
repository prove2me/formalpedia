-- Prove2me | Theorems.hex_2c.hex_37.Thm_Formalism_IndefR_Eqv_eFin_idem
-- name    : Formalism.IndefR.Eqv.eFin_idem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:58:55.752336+00:00
-- url     : https://prove2.me/theorems/2c37650e-3afa-5d5e-b7bf-ca6be900e7d4
-- title:
--   Eqv: e Fin idem
-- statement:
--   The Eqv construction uses the e Fin idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/SymplOHZeroRight.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/SymplOHZeroRight.lean#L17-L18

import Definitions.hex_5e.hex_c6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContReal
import Definitions.hex_da.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SymplOHZeroRight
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
  IsDedekindDomain NumberField Filter Topology
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {k : ℕ} {ψ : AddChar (AF D.host.F) ℂ}

theorem Formalism.IndefR.Eqv.eFin_idem : eFin D * eFin D = eFin D := by sorry
