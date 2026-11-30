-- Prove2me | Theorems.hex_48.hex_bf.Thm_GroundTheory_LocalField_differentExponent_eq_sum_card_lowerRamificationGroup
-- name    : GroundTheory.LocalField.differentExponent_eq_sum_card_lowerRamificationGroup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:53:13.387053+00:00
-- url     : https://prove2.me/theorems/48bf0f6a-73ad-5d35-a43e-f9046c45b475
-- title:
--   Local Field: different Exponent eq sum card lower Ramification Group
-- statement:
--   The Local Field construction uses the different Exponent eq sum card lower Ramification Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/DifferentGalois.lean#L50-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/DifferentGalois.lean#L50-L87

import Mathlib
import Definitions.hex_f4.hex_29.Def_GroundTheory_LocalFields_Different
import Definitions.hex_53.hex_48.Def_GroundTheory_LocalFields_LowerIndexQuotient
import Definitions.hex_a7.hex_48.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MinpolyProductMap
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L]

theorem GroundTheory.LocalField.differentExponent_eq_sum_card_lowerRamificationGroup {N : ℕ}
    (hN : lowerRamificationGroup K L N = ⊥) :
    differentExponent K L =
      ∑ i ∈ Finset.range N, (Nat.card (lowerRamificationGroup K L i) - 1) := by sorry
