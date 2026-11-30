-- Prove2me | Theorems.hex_10.hex_f9.Thm_GlobalTheory_AnPer_dw_comm
-- name    : GlobalTheory.AnPer.dw_comm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:58:52.063871+00:00
-- url     : https://prove2.me/theorems/10f95eb9-0a6e-46fe-bdd0-1ac1361629e2
-- title:
--   An Per: dw comm
-- statement:
--   The An Per construction uses the dw comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreCoordinatePartialDerivationComm.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreCoordinatePartialDerivationComm.lean#L10-L27

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_f0.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreCoordinatePartialDerivationComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open TopologicalSpace CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts
open GlobalTheory GlobalTheory.AnPer

theorem GlobalTheory.AnPer.dw_comm (I : Type) [Fintype I] (g : ℕ) (W : Opens (Tot I g)) (a b : Fin g) (x : Hol W) :
    dw a (dw b x) = dw b (dw a x) := by sorry
