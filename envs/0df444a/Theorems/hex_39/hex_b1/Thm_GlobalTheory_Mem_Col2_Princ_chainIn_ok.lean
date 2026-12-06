-- Prove2me | Theorems.hex_39.hex_b1.Thm_GlobalTheory_Mem_Col2_Princ_chainIn_ok
-- name    : GlobalTheory.Mem.Col2.Princ.chainIn_ok
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:48:42.766909+00:00
-- url     : https://prove2.me/theorems/39b19f29-54fd-5aad-b1d2-6848f940bc12
-- title:
--   Princ: chain In ok
-- statement:
--   The Princ construction uses the chain In ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtUHInjective.lean#L746-L752
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtUHInjective.lean#L746-L752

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

theorem GlobalTheory.Mem.Col2.Princ.chainIn_ok (hX : X.Ok) (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) : (chainIn X Pr R u Jt).Ok := by sorry
