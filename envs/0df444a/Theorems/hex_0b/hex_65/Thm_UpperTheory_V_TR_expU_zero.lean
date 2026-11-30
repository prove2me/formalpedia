-- Prove2me | Theorems.hex_0b.hex_65.Thm_UpperTheory_V_TR_expU_zero
-- name    : UpperTheory.V.TR.expU_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:20:18.636302+00:00
-- url     : https://prove2.me/theorems/0b6529e8-3c8f-5665-baaa-ca616ccf6889
-- title:
--   TR: exp U zero
-- statement:
--   The TR construction uses the exp U zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RChar2.lean#L27-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RChar2.lean#L27-L27

import Mathlib
import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Definitions.hex_c7.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RChar2
import Theorems.hex_b0.hex_d0.Thm_GlobalTheory_CuspRep_expU_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Topology
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.TR
variable {ι : Type} [Fintype ι]
omit [Fintype ι]

theorem UpperTheory.V.TR.expU_zero : expU (0 : ι → ℝ) = 1 := by sorry
