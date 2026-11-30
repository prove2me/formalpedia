-- Prove2me | Theorems.hex_2e.hex_1d.Thm_GlobalTheory_IwahoriEigenObj_iwahoriEigenvalues
-- name    : GlobalTheory.IwahoriEigenObj.iwahoriEigenvalues
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T07:18:42.874243+00:00
-- url     : https://prove2.me/theorems/2e1dec2a-2490-5660-817b-07ca705e3f53
-- title:
--   Iwahori Eigen Obj: iwahori Eigenvalues
-- statement:
--   The Iwahori Eigen Obj construction uses the iwahori Eigenvalues property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IwahoriEigenvalues.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IwahoriEigenvalues.lean#L7-L8

import Mathlib
import Definitions.hex_67.hex_6d.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IwahoriSubgroup
import Definitions.hex_83.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IwahoriEigenvaluesOfNewton
import Definitions.hex_de.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IwahoriEigenvalues
import Theorems.hex_59.hex_c7.Thm_GlobalTheory_IwahoriEigen_iwahoriEigenvalues

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IwahoriEigenObj

theorem GlobalTheory.IwahoriEigenObj.iwahoriEigenvalues : GlobalTheory.IndefiniteRowSideFullHecke.IwahoriSubgroup.IwahoriEigenvalues := by sorry
