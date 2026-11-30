-- Prove2me | Theorems.hex_02.hex_12.Thm_GlobalTheory_MemberTorsor_mram_ne_bot
-- name    : GlobalTheory.MemberTorsor.mram_ne_bot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:35:03.793801+00:00
-- url     : https://prove2.me/theorems/0212249b-60af-47fa-81f0-09aaeae2d5f0
-- title:
--   Member Torsor: mram ne bot
-- statement:
--   The Member Torsor construction uses the mram ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMemberFormsNonempty.lean#L226-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMemberFormsNonempty.lean#L226-L254

import Mathlib
import Definitions.hex_96.hex_4b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_FmZeroHLatEmpty
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_33.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsColumnChainNonempty
import Definitions.hex_89.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemberFormsNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField
noncomputable section
open GlobalTheory GlobalTheory.MemberTorsor
variable (R : Ranks) (ι : Type) [Fintype ι] [DecidableEq ι] (hc : ι → HCParam R)
  (T : ℕ) [hT : Fact T.Prime]

theorem GlobalTheory.MemberTorsor.mram_ne_bot (hι : Fintype.card ι = R.f) (h2 : 2 < T) : (atT R ι hc T hι).Mram ≠ ⊥ := by sorry
