-- Prove2me | Theorems.hex_09.hex_77.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_entire_eq_of_halfplane_51511bcf3343
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_entire_eq_of_halfplane_51511bcf3343
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:08:56.960918+00:00
-- url     : https://prove2.me/theorems/0977e571-3eb9-53c4-ae96-86356e32fad3
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations entire eq of halfplane 51511bcf3343: P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations entire eq of halfplan
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations entire eq of halfplane 51511bcf3343 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations entire eq of halfplane 51511bcf3343 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaMeromorphicFromTwists.lean#L135-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaMeromorphicFromTwists.lean#L135-L142

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaMeromorphicFromTwists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.TwoRelations
open Filter Topology

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_entire_eq_of_halfplane_51511bcf3343 {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hfg : ∀ s : ℂ, 1 < s.re → f s = g s) : f = g := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«TwoRelations».«entire_eq_of_halfplane» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_entire_eq_of_halfplane_51511bcf3343
