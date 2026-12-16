-- Prove2me | Theorems.hex_11.hex_ae.Thm_GlobalTheory_TaylorInj_rel_prod_pow
-- name    : GlobalTheory.TaylorInj.rel_prod_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:35:26.966287+00:00
-- url     : https://prove2.me/theorems/11ae943e-8c9d-5c54-9356-7e06b213b4d6
-- title:
--   Taylor Inj: rel prod pow
-- statement:
--   The Taylor Inj construction uses the rel prod pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesInjectiveLocalRing.lean#L92-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesInjectiveLocalRing.lean#L92-L101

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_b8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorIsRingHomStatement
import Definitions.hex_1c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationTaylorPowerSeriesInjectiveLocalRing
import Theorems.hex_e7.hex_a4.Thm_GlobalTheory_RelationPowers_rel_prod_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin MvPowerSeries
noncomputable section
open GlobalTheory GlobalTheory.TaylorInj
variable {σ S : Type} [CommRing S]

theorem GlobalTheory.TaylorInj.rel_prod_pow {ι : Type} (s : Finset ι) (F G : ι → MvPowerSeries σ S) (β : ι → ℕ)
    (h : ∀ i, Rel 1 (F i) (G i)) :
    Rel (∑ i ∈ s, β i) (∏ i ∈ s, F i ^ β i) (∏ i ∈ s, G i ^ β i) := by sorry
