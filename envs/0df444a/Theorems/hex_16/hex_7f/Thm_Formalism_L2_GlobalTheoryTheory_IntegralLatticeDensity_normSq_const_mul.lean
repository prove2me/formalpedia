-- Prove2me | Theorems.hex_16.hex_7f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_normSq_const_mul
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.normSq_const_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:49:23.464203+00:00
-- url     : https://prove2.me/theorems/167f4022-bb5b-5cd8-bd5e-646d720b7b1a
-- title:
--   Integral Lattice Density: norm Sq const mul
-- statement:
--   The Integral Lattice Density construction uses the norm Sq const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PLinkThIndep.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PLinkThIndep.lean#L12-L18

import Mathlib
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory
variable {D : D7} {N N' : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.normSq_const_mul (T : Tor D) (La' : AddSubgroup (VC D N N')) (c : ℂ) (F : VC D N N' → ℂ) :
    normSq D T La' (fun z => c * F z) = ‖c‖ ^ 2 * normSq D T La' F := by sorry
