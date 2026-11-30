-- Prove2me | Theorems.hex_25.hex_2c.Thm_UpperTheory_V_QbarInst_torsionFree
-- name    : UpperTheory.V.QbarInst.torsionFree
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:28:53.746257+00:00
-- url     : https://prove2.me/theorems/252c35ca-a28c-5750-9585-1bfeb5c22335
-- title:
--   Qbar Inst: torsion Free
-- statement:
--   The Qbar Inst construction uses the torsion Free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/QbarInst.lean#L7-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/QbarInst.lean#L7-L7

import Mathlib
import Definitions.hex_7b.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_QbarInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.QbarInst

theorem UpperTheory.V.QbarInst.torsionFree : Module.IsTorsionFree ℚ (AlgebraicClosure ℚ) := by sorry
