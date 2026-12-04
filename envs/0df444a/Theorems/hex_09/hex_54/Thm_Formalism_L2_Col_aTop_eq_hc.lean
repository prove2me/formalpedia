-- Prove2me | Theorems.hex_09.hex_54.Thm_Formalism_L2_Col_aTop_eq_hc
-- name    : Formalism.L2.Col.aTop_eq_hc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:02:33.646389+00:00
-- url     : https://prove2.me/theorems/0954d6cb-e665-560d-be3e-360e5db29b31
-- title:
--   Col: a Top eq hc
-- statement:
--   The Col construction uses the a Top eq hc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrwLastNeZero.lean#L91-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrwLastNeZero.lean#L91-L98

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_57.hex_1f.Def_Formalism_LocalToGlobal_Columns_BrwLastNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLattices.TraceIntegrality
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)

theorem Formalism.L2.Col.aTop_eq_hc (u : Pr.Word) (τ : X.Tau) :
    (((W.hc u τ).u (kFirst R) : ℚ) : ℝ) = (W.aTop u τ : ℝ) + ((R.k : ℝ) - 1) / 2 := by sorry
