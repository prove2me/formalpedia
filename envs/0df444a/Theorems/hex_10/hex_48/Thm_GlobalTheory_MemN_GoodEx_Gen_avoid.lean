-- Prove2me | Theorems.hex_10.hex_48.Thm_GlobalTheory_MemN_GoodEx_Gen_avoid
-- name    : GlobalTheory.MemN.GoodEx.Gen.avoid
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:50:56.977461+00:00
-- url     : https://prove2.me/theorems/10488696-8452-51f9-bcfd-c2e436822fb0
-- title:
--   Gen: avoid
-- statement:
--   The Gen construction uses the avoid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L263-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L263-L270

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralBinomLePowCardPrimesBetween
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.MemN.GoodEx.Gen.avoid {d : ℕ} {T : Finset (ZMod g)ˣ} {x y : Fbar g} (h : Gen d T x) {l : ℕ} (hl : l.Prime)
    (hy : y ∈ rootsBar (minpoly (ZMod g) x)) {t : (ZMod g)ˣ} (ht : t ∈ T) :
    primeToPart l y ≠ primeToPart l (algebraMap (ZMod g) (Fbar g) (t : ZMod g)) := by sorry
