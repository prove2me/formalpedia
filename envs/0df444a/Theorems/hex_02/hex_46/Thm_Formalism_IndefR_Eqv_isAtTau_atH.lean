-- Prove2me | Theorems.hex_02.hex_46.Thm_Formalism_IndefR_Eqv_isAtTau_atH
-- name    : Formalism.IndefR.Eqv.isAtTau_atH
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:56:00.777556+00:00
-- url     : https://prove2.me/theorems/024611c2-1b9e-5752-a1f0-cc9ca15d2ed6
-- title:
--   Eqv: is At Tau at H
-- statement:
--   The Eqv construction uses the is At Tau at H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/AtTauExUniqueHolds.lean#L273-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/AtTauExUniqueHolds.lean#L273-L279

import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_82.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousTensMap
import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
open Classical
variable (D : D7)
variable (V : HSp D)

theorem Formalism.IndefR.Eqv.isAtTau_atH (τ : D.what₂.Tau) (g : Matrix (Fin V.rank) (Fin V.rank) ℂ) (hg : gᴴ * gramAt D V τ * g = gramAt D V τ) :
    IsAtTau (thetaC D) V τ g (atH D V τ g hg) := by sorry
