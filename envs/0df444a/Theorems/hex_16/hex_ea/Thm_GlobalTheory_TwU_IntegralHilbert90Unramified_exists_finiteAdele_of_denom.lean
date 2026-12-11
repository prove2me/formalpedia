-- Prove2me | Theorems.hex_16.hex_ea.Thm_GlobalTheory_TwU_IntegralHilbert90Unramified_exists_finiteAdele_of_denom
-- name    : GlobalTheory.TwU.IntegralHilbert90Unramified.exists_finiteAdele_of_denom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-11T05:46:25.158558+00:00
-- url     : https://prove2.me/theorems/16eaadac-77df-5ab4-8731-0f835f4a414f
-- title:
--   Integral Hilbert90 Unramified: exists finite Adele of denom
-- statement:
--   The Integral Hilbert90 Unramified construction uses the exists finite Adele of denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralHilbert90FiniteIdelesTrivialWhereTrivial.lean#L16-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralHilbert90FiniteIdelesTrivialWhereTrivial.lean#L16-L36

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90RangeEqNormOneOfIsQuad
import Definitions.hex_db.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteAdeleFieldIdentificationEqBaseChangeRingEq
import Definitions.hex_43.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralHilbert90DetHostField
import Definitions.hex_96.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralHilbert90FiniteIdelesTrivialWhereTrivial
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.TwU.IntegralHilbert90Unramified.exists_finiteAdele_of_denom {F : Type} [Field F] [NumberField F] (r : HeightOneSpectrum (𝓞 F) → F) (D : ℕ)
    (hD : 0 < D) (h : ∀ v, Valued.v (algebraMap F (v.adicCompletion F) ((D : F) * r v)) ≤ 1) :
    ∃ c : FiniteAdeleRing (𝓞 F) F, ∀ v, c v = algebraMap F (v.adicCompletion F) (r v) := by sorry
