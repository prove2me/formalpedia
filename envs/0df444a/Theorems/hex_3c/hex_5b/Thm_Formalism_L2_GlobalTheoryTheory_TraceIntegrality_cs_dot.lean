-- Prove2me | Theorems.hex_3c.hex_5b.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_cs_dot
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.cs_dot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:03:13.347733+00:00
-- url     : https://prove2.me/theorems/3c5b34d1-dc35-57b4-a00d-38d3a9db01c8
-- title:
--   Trace Integrality: cs dot
-- statement:
--   The Trace Integrality construction uses the cs dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/CTEqConjTranspose.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/CTEqConjTranspose.lean#L13-L24

import Definitions.hex_32.hex_b7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsShort
import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Matrix
variable {ι : Type} [Fintype ι]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.cs_dot (u v : ι → ℂ) : ‖star u ⬝ᵥ v‖ ^ 2 ≤ ‖star u ⬝ᵥ u‖ * ‖star v ⬝ᵥ v‖ := by sorry
