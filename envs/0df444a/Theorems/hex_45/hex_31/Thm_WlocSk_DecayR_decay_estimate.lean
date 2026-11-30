-- Prove2me | Theorems.hex_45.hex_31.Thm_WlocSk_DecayR_decay_estimate
-- name    : WlocSk.DecayR.decay_estimate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:26:28.351395+00:00
-- url     : https://prove2.me/theorems/4531d536-7492-5c94-92d6-27e90aea812b
-- title:
--   Decay R: decay estimate
-- statement:
--   The Decay R construction uses the decay estimate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/DecayR.lean#L53-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/DecayR.lean#L53-L71

import Definitions.hex_c5.hex_54.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_UnitMulStar
import Definitions.hex_d9.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_SchurOrthogonalityRelations
import Definitions.hex_4f.hex_3f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DecayR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas Matrix
open scoped InnerProductSpace ENNReal
open WlocSk WlocSk.DecayR
variable {k r : ℕ}

theorem WlocSk.DecayR.decay_estimate : WlocSk.Decay := by sorry
