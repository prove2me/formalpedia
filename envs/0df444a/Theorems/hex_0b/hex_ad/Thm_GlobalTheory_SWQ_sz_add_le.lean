-- Prove2me | Theorems.hex_0b.hex_ad.Thm_GlobalTheory_SWQ_sz_add_le
-- name    : GlobalTheory.SWQ.sz_add_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:47:09.002017+00:00
-- url     : https://prove2.me/theorems/0bad0185-78e7-56c7-817e-d96348f9289d
-- title:
--   SWQ: sz add le
-- statement:
--   The SWQ construction uses the sz add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousBdGen.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousBdGen.lean#L49-L56

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_8b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousBdGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SWQ
variable {F : Type} [Field F] [NumberField F] {N : ℕ}

theorem GlobalTheory.SWQ.sz_add_le (u v : Fin N → AF F) : sz (u + v) ≤ sz u + sz v := by sorry
