-- Prove2me | Theorems.hex_08.hex_37.Thm_GlobalTheory_CompanionTheory_GE_SerreVan_comp_zero_X_mul
-- name    : GlobalTheory.CompanionTheory.GE.SerreVan.comp_zero_X_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:11.38565+00:00
-- url     : https://prove2.me/theorems/08373555-f6b5-5cd9-85e0-71409d41a5c7
-- title:
--   Serre Van: comp zero X mul
-- statement:
--   The Serre Van construction uses the comp zero X mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompatibleSectionsGlueHomogeneous.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompatibleSectionsGlueHomogeneous.lean#L26-L31

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_35.hex_75.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProjectiveCharts
import Definitions.hex_30.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Saturation
import Definitions.hex_a8.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompatibleSectionsGlueHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.SerreVan
variable {B : Type} [CommRing B] {M : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra

theorem GlobalTheory.CompanionTheory.GE.SerreVan.comp_zero_X_mul (i : Fin M) (f : MvPolynomial (Fin M) B) :
    homogeneousComponent 0 (X i * f) = 0 := by sorry
