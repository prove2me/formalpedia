-- Prove2me | Theorems.hex_0d.hex_14.Thm_GlobalTheory_ThK_CoinvFin_IsAvg_fix
-- name    : GlobalTheory.ThK.CoinvFin.IsAvg.fix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:34:42.179595+00:00
-- url     : https://prove2.me/theorems/0d14c085-6c1d-5cd0-9f3f-2db727e142c0
-- title:
--   Is Avg: fix
-- statement:
--   The Is Avg construction uses the fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDimensional.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDimensional.lean#L33-L38

import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensional
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Topology GlobalTheory.PRep
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CoinvFin
variable {G : Type} [Group G]

theorem GlobalTheory.ThK.CoinvFin.IsAvg.fix {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (v : V) {K : Subgroup G}
    {t : Finset G} (h : IsAvg K (stab ρ v) t) : ∀ k ∈ K, ρ k (∑ g ∈ t, ρ g v) = ∑ g ∈ t, ρ g v := by sorry
