-- Prove2me | Theorems.hex_23.hex_0d.Thm_GlobalTheory_UnrLoc_fixed_ne_bot_of_mem_iSup_range
-- name    : GlobalTheory.UnrLoc.fixed_ne_bot_of_mem_iSup_range
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:21:17.950237+00:00
-- url     : https://prove2.me/theorems/230d0659-1e6b-5367-b570-282020e744a8
-- title:
--   Unr Loc: fixed ne bot of mem i Sup range
-- statement:
--   The Unr Loc construction uses the fixed ne bot of mem i Sup range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FixedVectorsNeBotOfMemSumIntertwiningRanges.lean#L6-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FixedVectorsNeBotOfMemSumIntertwiningRanges.lean#L6-L82

import Mathlib
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_dc.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FixedVectorsNeBotOfMemSumIntertwiningRanges
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnrLoc

theorem GlobalTheory.UnrLoc.fixed_ne_bot_of_mem_iSup_range :
    ∀ {G V X : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
      {ι : Type} [Finite ι] {σ : Representation ℂ G V}, σ.IsIrreducible →
      ∀ {ρ : Representation ℂ G X} (T : ι → σ.IntertwiningMap ρ) (K : Subgroup G) {f : X},
      f ∈ ⨆ j, LinearMap.range (T j).toLinearMap → f ≠ 0 → (∀ k ∈ K, ρ k f = f) →
      GlobalTheory.PRep.fixed σ K ≠ ⊥ := by sorry
