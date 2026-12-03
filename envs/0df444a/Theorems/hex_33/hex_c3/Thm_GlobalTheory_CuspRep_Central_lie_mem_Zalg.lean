-- Prove2me | Theorems.hex_33.hex_c3.Thm_GlobalTheory_CuspRep_Central_lie_mem_Zalg
-- name    : GlobalTheory.CuspRep.Central.lie_mem_Zalg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:14:28.897601+00:00
-- url     : https://prove2.me/theorems/33c38fd0-8d4a-5bdf-9006-9160e121e8d9
-- title:
--   Central: lie mem Zalg
-- statement:
--   The Central construction uses the lie mem Zalg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHasCentChar.lean#L50-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHasCentChar.lean#L50-L79

import Mathlib
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_33.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QdetTopThreeOrders
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_CuspRep_RankOne_lie_mem_Zalg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.Central
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CuspRep.Central.lie_mem_Zalg (x : Cinf E) : lie E a (scL a x) ∈ Zalg E a := by sorry
