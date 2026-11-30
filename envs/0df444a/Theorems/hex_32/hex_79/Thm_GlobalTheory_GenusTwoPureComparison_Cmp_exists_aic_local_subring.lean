-- Prove2me | Theorems.hex_32.hex_79.Thm_GlobalTheory_GenusTwoPureComparison_Cmp_exists_aic_local_subring
-- name    : GlobalTheory.GenusTwoPureComparison.Cmp.exists_aic_local_subring
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:36:42.826497+00:00
-- url     : https://prove2.me/theorems/3279b291-d228-58d4-9515-f0eebb9176ee
-- title:
--   Cmp: exists aic local subring
-- statement:
--   The Cmp construction uses the exists aic local subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAicLocalSubring.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAicLocalSubring.lean#L13-L18

import Mathlib
import Definitions.hex_05.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgClosedResidueFieldOfAic
import Definitions.hex_15.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPolynomialSubringMaximalIntegralStatement
import Definitions.hex_64.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralClosureMaximalResidueOfAlgClosedStatement
import Definitions.hex_20.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalSubringMonicRootsResidueStatement
import Definitions.hex_8d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAicLocalSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenusTwoPureComparison GlobalTheory.GenusTwoPureComparison.Cmp
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC

theorem GlobalTheory.GenusTwoPureComparison.Cmp.exists_aic_local_subring (k K : Type) [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K] (φ : k →+* K) :
    ∃ T : Subring K, φ.range ≤ T ∧ (∃ _ : IsLocalRing T, AIC T ∧
      ∀ t : T, ∃ c : k, ∃ h : φ c ∈ T, t - ⟨φ c, h⟩ ∈ IsLocalRing.maximalIdeal T) ∧ IsFractionRing T K := by sorry
