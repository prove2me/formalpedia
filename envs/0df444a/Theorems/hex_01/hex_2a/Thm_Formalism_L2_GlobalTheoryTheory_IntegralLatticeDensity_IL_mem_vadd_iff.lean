-- Prove2me | Theorems.hex_01.hex_2a.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_mem_vadd_iff
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.mem_vadd_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:21:21.079386+00:00
-- url     : https://prove2.me/theorems/012ad347-0be5-5ae8-99b4-c24bf16cb750
-- title:
--   IL: mem vadd iff
-- statement:
--   The IL construction uses the mem vadd iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PIopNorm.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PIopNorm.lean#L30-L37

import Mathlib
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_e3.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EpEqOneIff
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory
open scoped Pointwise ENNReal Function
variable {D : D7} {N N' : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.mem_vadd_iff {La : AddSubgroup (VC D N N')} (g : La) (s : Set (VC D N N')) (x : VC D N N') :
    x ∈ g +ᵥ s ↔ x - (g : VC D N N') ∈ s := by sorry
