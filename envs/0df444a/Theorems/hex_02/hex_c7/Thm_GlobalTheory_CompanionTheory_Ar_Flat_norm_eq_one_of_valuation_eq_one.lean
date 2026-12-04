-- Prove2me | Theorems.hex_02.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_norm_eq_one_of_valuation_eq_one
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.norm_eq_one_of_valuation_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:35:45.393969+00:00
-- url     : https://prove2.me/theorems/02c7e7d9-30e1-5131-9730-0a992be857d7
-- title:
--   Flat: norm eq one of valuation eq one
-- statement:
--   The Flat construction uses the norm eq one of valuation eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/NormEqOneOfValuationEqOne.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/NormEqOneOfValuationEqOne.lean#L35-L44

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.norm_eq_one_of_valuation_eq_one (κ : F →+* ℂ_[p]) {u : F}
    (hu : (placeOf κ).valuation F u = 1) : ‖κ u‖ = 1 := by sorry
