-- Prove2me | Theorems.hex_09.hex_5f.Thm_GlobalTheory_PDivGroup_dual_isConn_of_isEt
-- name    : GlobalTheory.PDivGroup.dual_isConn_of_isEt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:45:30.836014+00:00
-- url     : https://prove2.me/theorems/095faeb4-4552-5173-b3d2-58fe3afef184
-- title:
--   PDiv Group: dual is Conn of is Et
-- statement:
--   The PDiv Group construction uses the dual is Conn of is Et property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualIsConnOfIsEtPDivGroup.lean#L10-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualIsConnOfIsEtPDivGroup.lean#L10-L35

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_b4.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualConvPowPrimePowApplyPowStatement
import Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowCharEqOfIsReducedFiniteStatement
import Definitions.hex_b4.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualIsConnOfIsEtPDivGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory

theorem GlobalTheory.PDivGroup.dual_isConn_of_isEt (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [PerfectRing k p] (G : PDivGroup p k) : G.IsEt → G.dual.IsConn := by sorry
