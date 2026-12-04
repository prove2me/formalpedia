-- Prove2me | Theorems.hex_18.hex_af.Thm_GlobalTheory_IoInj_prec_pi
-- name    : GlobalTheory.IoInj.prec_pi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:03:16.337958+00:00
-- url     : https://prove2.me/theorems/18afb386-5aad-5238-aa3c-72ad776e5be5
-- title:
--   Io Inj: prec pi
-- statement:
--   The Io Inj construction uses the prec pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionInjectiveSaturatedInter.lean#L56-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionInjectiveSaturatedInter.lean#L56-L74

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IoInj
open PowerSeries

theorem GlobalTheory.IoInj.prec_pi {O ι : Type} [CommRing O] (q : ℕ)
    (h : ∀ a : ℕ → O, (∀ k k', k ≤ k' → (q : O) ^ k ∣ a k - a k') → ∃ L, ∀ k, (q : O) ^ k ∣ a k - L)
    (a : ℕ → ι → O⟦X⟧) (ha : ∀ k k', k ≤ k' → (q : ι → O⟦X⟧) ^ k ∣ a k - a k') :
    ∃ L, ∀ k, (q : ι → O⟦X⟧) ^ k ∣ a k - L := by sorry
