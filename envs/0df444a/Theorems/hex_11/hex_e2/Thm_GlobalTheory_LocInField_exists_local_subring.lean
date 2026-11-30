-- Prove2me | Theorems.hex_11.hex_e2.Thm_GlobalTheory_LocInField_exists_local_subring
-- name    : GlobalTheory.LocInField.exists_local_subring
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:07:13.516715+00:00
-- url     : https://prove2.me/theorems/11e250a1-c964-5c53-a44d-dd8220fdbfd2
-- title:
--   Loc In Field: exists local subring
-- statement:
--   The Loc In Field construction uses the exists local subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLocalSubringMonicRootsResidue.lean#L32-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLocalSubringMonicRootsResidue.lean#L32-L104

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_72.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalSubringMonicRootsResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.EtC
open GlobalTheory GlobalTheory.LocInField
variable {K : Type} [Field K]

theorem GlobalTheory.LocInField.exists_local_subring : ∀ (k K : Type) [Field k] [Field K] [IsAlgClosed K] (φ : k →+* K) (R : Subring K) (𝔪 : Ideal R),
    φ.range ≤ R → 𝔪.IsMaximal → (∀ r : R, ∃ c : k, ∃ h : φ c ∈ R, r - ⟨φ c, h⟩ ∈ 𝔪) →
    (∀ x : K, ∃ d : R, d ≠ 0 ∧ (d : K) * x ∈ R) → (∀ x : K, IsIntegral R x → x ∈ R) →
    ∃ T : Subring K, φ.range ≤ T ∧ (∃ _ : IsLocalRing T, AIC T ∧
      ∀ t : T, ∃ c : k, ∃ h : φ c ∈ T, t - ⟨φ c, h⟩ ∈ IsLocalRing.maximalIdeal T) ∧ IsFractionRing T K := by sorry
