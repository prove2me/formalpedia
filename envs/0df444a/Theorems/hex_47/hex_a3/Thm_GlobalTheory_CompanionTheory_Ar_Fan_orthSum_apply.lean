-- Prove2me | Theorems.hex_47.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Fan_orthSum_apply
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.orthSum_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T08:58:06.006664+00:00
-- url     : https://prove2.me/theorems/47a3a6af-e1c4-55e5-ad6a-a5588eba4202
-- title:
--   Fan: orth Sum apply
-- statement:
--   The Fan construction uses the orth Sum apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/PsdConeAddMem.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/PsdConeAddMem.lean#L21-L22

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_b4.hex_1f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdConeAddMem
import Theorems.hex_c3.hex_07.Thm_Formalism_F_orthSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan
variable {X₁ X₂ : Type} [AddCommGroup X₁] [AddCommGroup X₂]

theorem GlobalTheory.CompanionTheory.Ar.Fan.orthSum_apply (B₁ : X₁ →ₗ[ℤ] X₁ →ₗ[ℤ] ℝ) (B₂ : X₂ →ₗ[ℤ] X₂ →ₗ[ℤ] ℝ) (u v : X₁ × X₂) :
    orthSum B₁ B₂ u v = B₁ u.1 v.1 + B₂ u.2 v.2 := by sorry

attribute [defeq] GlobalTheory.CompanionTheory.Ar.Fan.orthSum_apply
