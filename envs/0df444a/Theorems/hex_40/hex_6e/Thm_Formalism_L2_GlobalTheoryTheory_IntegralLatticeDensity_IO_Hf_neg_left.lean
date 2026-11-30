-- Prove2me | Theorems.hex_40.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_neg_left
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.Hf_neg_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:20:58.689464+00:00
-- url     : https://prove2.me/theorems/406ed5e7-1883-5b0d-85fc-b3930d1c879d
-- title:
--   IO: Hf neg left
-- statement:
--   The IO construction uses the Hf neg left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfGen.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfGen.lean#L38-L41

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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.Hf_neg_left (T : Tor D) (x y : VC D N N') : Hf D T (-x) y = -Hf D T x y := by sorry
