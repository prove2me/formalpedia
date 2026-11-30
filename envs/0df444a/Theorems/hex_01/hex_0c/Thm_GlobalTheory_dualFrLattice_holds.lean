-- Prove2me | Theorems.hex_01.hex_0c.Thm_GlobalTheory_dualFrLattice_holds
-- name    : GlobalTheory.dualFrLattice_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:42:23.23497+00:00
-- url     : https://prove2.me/theorems/010cfe5e-0ec5-4065-b9bd-ea36ed2b1a36
-- title:
--   Global Theory: dual Fr Lattice holds
-- statement:
--   The Global Theory construction uses the dual Fr Lattice holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualFrLatticeHolds.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualFrLatticeHolds.lean#L7-L8

import Mathlib
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_4a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualLatticeIsLatticeAndHermitianDual
import Definitions.hex_e2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualFrLatticeHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.dualFrLattice_holds : Formalism.L2.DIV.DualFrLattice := by sorry
