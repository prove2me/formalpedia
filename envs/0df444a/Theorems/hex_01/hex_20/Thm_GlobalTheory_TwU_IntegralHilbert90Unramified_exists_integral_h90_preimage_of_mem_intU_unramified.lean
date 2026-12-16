-- Prove2me | Theorems.hex_01.hex_20.Thm_GlobalTheory_TwU_IntegralHilbert90Unramified_exists_integral_h90_preimage_of_mem_intU_unramified
-- name    : GlobalTheory.TwU.IntegralHilbert90Unramified.exists_integral_h90_preimage_of_mem_intU_unramified
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:33:18.335585+00:00
-- url     : https://prove2.me/theorems/01205053-e9e5-54ee-a1bd-46a5bbe4fdfe
-- title:
--   Integral Hilbert90 Unramified: exists integral h90 preimage of mem int U unramified
-- statement:
--   The Integral Hilbert90 Unramified construction uses the exists integral h90 preimage of mem int U unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralHilbert90FiniteIdelesTrivialWhereTrivial.lean#L164-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralHilbert90FiniteIdelesTrivialWhereTrivial.lean#L164-L348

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.TwU.IntegralHilbert90Unramified.exists_integral_h90_preimage_of_mem_intU_unramified (σ : E →ₐ[F] E) (hσ : IsConjOf σ) [Algebra.Unramified (𝓞 F) (𝓞 E)]
    (d : (AfE F E)ˣ) (hU : d ∈ U1 σ) (hd : d ∈ intU F E) :
    ∃ x ∈ intU F E, h90 σ x = d ∧ ∀ P : HeightOneSpectrum (𝓞 E),
      (∀ P' : HeightOneSpectrum (𝓞 E), P'.under (𝓞 F) = P.under (𝓞 F) → GlobalTheory.Mem.Col2.afIso F E (d : AfE F E) P' = 1) →
        GlobalTheory.Mem.Col2.afIso F E (x : AfE F E) P = 1 := by sorry
