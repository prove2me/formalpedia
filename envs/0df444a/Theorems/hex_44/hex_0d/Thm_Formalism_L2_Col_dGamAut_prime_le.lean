-- Prove2me | Theorems.hex_44.hex_0d.Thm_Formalism_L2_Col_dGamAut_prime_le
-- name    : Formalism.L2.Col.dGamAut_prime_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:45.900902+00:00
-- url     : https://prove2.me/theorems/440d6f5b-9196-50e8-8975-4f0cc25cab44
-- title:
--   Col: d Gam Aut prime le
-- statement:
--   The Col construction uses the d Gam Aut prime le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DGamAut.lean#L190-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DGamAut.lean#L190-L190

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_c5.hex_03.Def_Formalism_LocalToGlobal_Columns_InputsLemmas
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.HermitianLatticesTheory
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {X : Fields} {R : Ranks}

theorem Formalism.L2.Col.dGamAut_prime_le (hX : X.Ok) {p : ℕ} (hp : p.Prime) (h : p ∣ dGamAut X R) : p ≤ 2 * X.f * R.N R.m + 1 := by sorry
