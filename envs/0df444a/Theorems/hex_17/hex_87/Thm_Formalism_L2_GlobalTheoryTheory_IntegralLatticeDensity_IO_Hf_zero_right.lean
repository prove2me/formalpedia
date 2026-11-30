-- Prove2me | Theorems.hex_17.hex_87.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_zero_right
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.Hf_zero_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T09:05:54.428496+00:00
-- url     : https://prove2.me/theorems/17872d96-557d-4bed-8f8d-259cad27671a
-- title:
--   IO: Hf zero right
-- statement:
--   The IO construction uses the Hf zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfGen.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfGen.lean#L36-L36

import Mathlib
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
variable {D : D7} {N N' : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.Hf_zero_right (T : Tor D) (x : VC D N N') : Hf D T x 0 = 0 := by sorry
