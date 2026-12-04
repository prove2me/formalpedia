-- Prove2me | Theorems.hex_05.hex_00.Thm_GlobalTheory_Mem_Col2_Princ_atIn_ok
-- name    : GlobalTheory.Mem.Col2.Princ.atIn_ok
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:37:07.910721+00:00
-- url     : https://prove2.me/theorems/05007d5e-5cbc-50d3-8e0e-fe0aea34f772
-- title:
--   Princ: at In ok
-- statement:
--   The Princ construction uses the at In ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtUHInjective.lean#L818-L829
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtUHInjective.lean#L818-L829

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
open GlobalTheory.Mem.Col2.Princ
variable (X : Fields) (Pr : Primes X) (R : Ranks) (u : Pr.Word)
variable (Jt : ∀ i, (Formalism.L2.Ker.DVar X.Tau (R.N i) (R.N (i + 1)) →₀ ℕ) → ℂ)
variable {X Pr R}

theorem GlobalTheory.Mem.Col2.Princ.atIn_ok (hX : X.Ok) (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (hf : X.f = R.f) :
    ∃ psi, (atIn X Pr R u Jt psi).Ok := by sorry
