-- Prove2me | Theorems.hex_2f.hex_bb.Thm_GlobalTheory_CompanionTheory_GE_SerreVan_charts
-- name    : GlobalTheory.CompanionTheory.GE.SerreVan.charts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:59:59.17726+00:00
-- url     : https://prove2.me/theorems/2fbb6166-dbd2-539e-9782-59684f588e7a
-- title:
--   Serre Van: charts
-- statement:
--   The Serre Van construction uses the charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompatibleSectionsGlueHomogeneous.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompatibleSectionsGlueHomogeneous.lean#L67-L71

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_35.hex_75.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProjectiveCharts
import Definitions.hex_30.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Saturation
import Definitions.hex_a8.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompatibleSectionsGlueHomogeneous
import Theorems.hex_5f.hex_9e.Thm_UpperTheory_Reformulated_B_ProjectiveCharts_charts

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
variable {P Q : Ideal (MvPolynomial (Fin M) B)}

theorem GlobalTheory.CompanionTheory.GE.SerreVan.charts [IsNoetherianRing B] (W : Finset (Fin M)) :
    ∀ P Q : Ideal (MvPolynomial (Fin M) B), HomogIdeal P → HomogIdeal Q → Q ≤ P →
      (∀ j, j ∉ W → ∃ k : ℕ, ∀ f ∈ P, X j ^ k * f ∈ Q) →
      ∃ n₀, V0 W P Q n₀ ∧ V1 W P Q n₀ := by sorry
