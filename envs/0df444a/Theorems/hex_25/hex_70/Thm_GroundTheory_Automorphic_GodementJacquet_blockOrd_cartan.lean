-- Prove2me | Theorems.hex_25.hex_70.Thm_GroundTheory_Automorphic_GodementJacquet_blockOrd_cartan
-- name    : GroundTheory.Automorphic.GodementJacquet.blockOrd_cartan
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:31:18.019242+00:00
-- url     : https://prove2.me/theorems/25707650-44b0-5ba6-82e3-f742766e6ba7
-- title:
--   Godement Jacquet: block Ord cartan
-- statement:
--   The Godement Jacquet construction uses the block Ord cartan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaBlocks.lean#L197-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaBlocks.lean#L197-L205

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_26.hex_ba.Def_GroundTheory_AutomorphicForms_GL2_GJLeviSupport
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}

theorem GroundTheory.Automorphic.GodementJacquet.blockOrd_cartan (b : Set.range β) {m : levi F n β} {μ : Fin n → ℤ}
    {k₁ k₂ : GL (Fin n) F} (hk₁ : k₁ ∈ levi F n β ⊓ integralGL F n)
    (hk₂ : k₂ ∈ levi F n β ⊓ integralGL F n)
    (hm : (m : GL (Fin n) F) = k₁ * Cartan.diagPow F n μ * k₂) :
    blockOrd F b m = ∑ i : Fiber β b, μ i.1 := by sorry
