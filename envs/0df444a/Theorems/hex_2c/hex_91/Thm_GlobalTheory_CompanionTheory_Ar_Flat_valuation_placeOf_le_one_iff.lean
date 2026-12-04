-- Prove2me | Theorems.hex_2c.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_Flat_valuation_placeOf_le_one_iff
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.valuation_placeOf_le_one_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:42:51.806365+00:00
-- url     : https://prove2.me/theorems/2c91ac04-9559-5d03-a338-6f8e960e8951
-- title:
--   Flat: valuation place Of le one iff
-- statement:
--   The Flat construction uses the valuation place Of le one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/NormEqOneOfValuationEqOne.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/NormEqOneOfValuationEqOne.lean#L30-L33

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_e4.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsPowPrincipal
import Definitions.hex_ae.hex_93.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProdNormEmbeddingsEqAbsNorm
import Definitions.hex_65.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_ProductFormulaLogNormsStatement
import Definitions.hex_77.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceOverPInducedByAlgebraicPadicEmbedding
import Definitions.hex_b6.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_NormEqOneOfValuationEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Fl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.CompanionTheory.Ar.Flat.valuation_placeOf_le_one_iff (κ : F →+* ℂ_[p]) (a : F) :
    (placeOf κ).valuation F a ≤ 1 ↔ ‖κ a‖ ≤ 1 := by sorry
