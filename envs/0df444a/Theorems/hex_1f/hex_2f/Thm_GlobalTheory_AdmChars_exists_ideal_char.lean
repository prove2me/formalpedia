-- Prove2me | Theorems.hex_1f.hex_2f.Thm_GlobalTheory_AdmChars_exists_ideal_char
-- name    : GlobalTheory.AdmChars.exists_ideal_char
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:52:32.139062+00:00
-- url     : https://prove2.me/theorems/1f2fa5d1-e026-54db-8c50-673f51c5d840
-- title:
--   Adm Chars: exists ideal char
-- statement:
--   The Adm Chars construction uses the exists ideal char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NotValuationNatCastLtOne.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NotValuationNatCastLtOne.lean#L87-L96

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsNumberFieldFg
import Definitions.hex_ff.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotValuationNatCastLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals GlobalTheory.QNorm WithZero
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.AdmChars
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.AdmChars.exists_ideal_char {S : Finset (HeightOneSpectrum (𝓞 E))} (hS : ∀ J, ∃ α, GenAway S J α) {B : Type} [CommGroup B]
    (ω : Eˣ →* B) (hω : sUnits E S ≤ ω.ker) :
    ∃ f : (FractionalIdeal (𝓞 E)⁰ E)ˣ →* B, ∀ J α, GenAway S J α → f J = ω α := by sorry
