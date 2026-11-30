-- Prove2me | Theorems.hex_2e.hex_9f.Thm_GlobalTheory_MemN_GoodEx_Gen_root_ne
-- name    : GlobalTheory.MemN.GoodEx.Gen.root_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:41:41.335835+00:00
-- url     : https://prove2.me/theorems/2e9f6dbd-4d4b-41e4-94e8-50e2e9d70d2b
-- title:
--   Gen: root ne
-- statement:
--   The Gen construction uses the root ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L258-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L258-L261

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

theorem GlobalTheory.MemN.GoodEx.Gen.root_ne {d : ℕ} {T : Finset (ZMod g)ˣ} {x y : Fbar g} (h : Gen d T x)
    (hy : y ∈ rootsBar (minpoly (ZMod g) x)) : y ≠ 0 := by sorry
