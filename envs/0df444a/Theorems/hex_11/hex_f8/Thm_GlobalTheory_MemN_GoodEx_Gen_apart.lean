-- Prove2me | Theorems.hex_11.hex_f8.Thm_GlobalTheory_MemN_GoodEx_Gen_apart
-- name    : GlobalTheory.MemN.GoodEx.Gen.apart
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:50:54.636638+00:00
-- url     : https://prove2.me/theorems/11f8f7e4-485a-5e58-91d9-cfc89312efab
-- title:
--   Gen: apart
-- statement:
--   The Gen construction uses the apart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L279-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L279-L292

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

theorem GlobalTheory.MemN.GoodEx.Gen.apart {d : ℕ} {T : Finset (ZMod g)ˣ} {x y z : Fbar g} (h : Gen d T x) {l : ℕ} (hl : l.Prime)
    (hn : ¬ Exc g d l) (hy : y ∈ rootsBar (minpoly (ZMod g) x)) (hz : z ∈ rootsBar (minpoly (ZMod g) x))
    (he : primeToPart l y = primeToPart l z) : y = z := by sorry
