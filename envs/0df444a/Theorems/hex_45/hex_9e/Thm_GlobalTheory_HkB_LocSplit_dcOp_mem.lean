-- Prove2me | Theorems.hex_45.hex_9e.Thm_GlobalTheory_HkB_LocSplit_dcOp_mem
-- name    : GlobalTheory.HkB.LocSplit.dcOp_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:25:06.026723+00:00
-- url     : https://prove2.me/theorems/459ef1ad-7091-5c2b-b020-3a050bdc4710
-- title:
--   Loc Split: dc Op mem
-- statement:
--   The Loc Split construction uses the dc Op mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/LocSplitProdRight.lean#L95-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/LocSplitProdRight.lean#L95-L112

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_4b.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSplitProdRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HkB
open Formalism.IndefR.Bridge
variable {G Γ : Type} [Group G] [Group Γ] (ι : Γ →* G)
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem GlobalTheory.HkB.LocSplit.dcOp_mem (ρ : Γ →* Module.End ℂ W) {J L : Subgroup G} {χ : J →* ℂˣ} (hs : LocSplit J L)
    (hχ : ∀ k : J, (k : G) ∈ L → χ k = 1) {x : G} {A : Finset G} (hA : IsDC J x A) (hAL : ∀ a ∈ A, a ∈ L)
    {F : G → W} (hF : F ∈ AdForms ι ρ J χ) : dcOp A F ∈ AdForms ι ρ J χ := by sorry
