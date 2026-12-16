-- Prove2me | Theorems.hex_1a.hex_e5.Thm_GlobalTheory_TwU_IntegralHilbert90Unramified_adMap_val_eq_one_iff
-- name    : GlobalTheory.TwU.IntegralHilbert90Unramified.adMap_val_eq_one_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:34:07.934476+00:00
-- url     : https://prove2.me/theorems/1ae537a8-9930-5a2a-8699-d4558bc09bbd
-- title:
--   Integral Hilbert90 Unramified: ad Map val eq one iff
-- statement:
--   The Integral Hilbert90 Unramified construction uses the ad Map val eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralHilbert90FiniteIdelesTrivialWhereTrivial.lean#L77-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralHilbert90FiniteIdelesTrivialWhereTrivial.lean#L77-L81

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90RangeEqNormOneOfIsQuad
import Definitions.hex_db.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteAdeleFieldIdentificationEqBaseChangeRingEq
import Definitions.hex_43.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralHilbert90DetHostField
import Definitions.hex_96.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralHilbert90FiniteIdelesTrivialWhereTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.IntegralHilbert90Unramified
open GlobalTheory.AdeleBaseChange GlobalTheory.TwU.IntegralHilbert90

theorem GlobalTheory.TwU.IntegralHilbert90Unramified.adMap_val_eq_one_iff {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (n : FiniteAdeleRing (𝓞 F) F) (P : HeightOneSpectrum (𝓞 E)) :
    Valued.v (adMap F E n P) = 1 ↔ Valued.v (n (P.under (𝓞 F))) = 1 := by sorry
