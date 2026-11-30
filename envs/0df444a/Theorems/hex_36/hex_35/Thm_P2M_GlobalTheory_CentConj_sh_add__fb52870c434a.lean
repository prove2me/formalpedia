-- Prove2me | Theorems.hex_36.hex_35.Thm_P2M_GlobalTheory_CentConj_sh_add__fb52870c434a
-- name    : P2M_GlobalTheory_CentConj_sh_add__fb52870c434a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:06:42.968345+00:00
-- url     : https://prove2.me/theorems/363532a0-74ab-5532-ab8a-ee18ac58902c
-- title:
--   P2 M Global Theory Cent Conj sh add  fb52870c434a: P2 M Global Theory Cent Conj sh add  fb52870c434a
-- statement:
--   The P2 M Global Theory Cent Conj sh add  fb52870c434a construction uses the P2 M Global Theory Cent Conj sh add  fb52870c434a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentraliserInvolution.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentraliserInvolution.lean#L15-L16

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentraliserInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.CentConj
variable {p : ℕ} [Fact p.Prime]

theorem P2M_GlobalTheory_CentConj_sh_add__fb52870c434a (G : HTGroup p) (x y : G.C) : sh G (x + y) = sh G x + sh G y := by sorry

alias «GlobalTheory».«CentConj».«sh_add'» := P2M_GlobalTheory_CentConj_sh_add__fb52870c434a
