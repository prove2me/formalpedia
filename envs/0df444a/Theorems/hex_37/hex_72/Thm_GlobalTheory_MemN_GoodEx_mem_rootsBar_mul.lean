-- Prove2me | Theorems.hex_37.hex_72.Thm_GlobalTheory_MemN_GoodEx_mem_rootsBar_mul
-- name    : GlobalTheory.MemN.GoodEx.mem_rootsBar_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:50:58.33744+00:00
-- url     : https://prove2.me/theorems/3772894b-0748-5dfd-bed4-18a987ff1045
-- title:
--   Good Ex: mem roots Bar mul
-- statement:
--   The Good Ex construction uses the mem roots Bar mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L305-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L305-L308

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralBinomLePowCardPrimesBetween
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.CyclotomicNorms
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.GoodEx
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.MemN.GoodEx.mem_rootsBar_mul {P Q : (ZMod g)[X]} (hP : P.Monic) (hQ : Q.Monic) {y : Fbar g} (h : y ∈ rootsBar (P * Q)) :
    y ∈ rootsBar P ∨ y ∈ rootsBar Q := by sorry
