-- Prove2me | Theorems.hex_2b.hex_da.Thm_GlobalTheory_EisDist_dist_shift
-- name    : GlobalTheory.EisDist.dist_shift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:11.812868+00:00
-- url     : https://prove2.me/theorems/2bda29e1-5d4e-4a4b-9d91-99fe91c71b7c
-- title:
--   Eis Dist: dist shift
-- statement:
--   The Eis Dist construction uses the dist shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisFDistribution.lean#L28-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisFDistribution.lean#L28-L60

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisFDistribution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisDist

theorem GlobalTheory.EisDist.dist_shift {α : Type} [AddCommMonoid α] (p : ℕ) (hp : 0 < p) (q : ℤ) (g : ℤ → α) :
    ∑ i ∈ range p, g ((q + i) % p) = ∑ k ∈ range p, g k := by sorry
