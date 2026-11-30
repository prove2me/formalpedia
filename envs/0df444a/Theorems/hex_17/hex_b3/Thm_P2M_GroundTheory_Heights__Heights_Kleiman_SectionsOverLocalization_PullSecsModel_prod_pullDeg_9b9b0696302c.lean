-- Prove2me | Theorems.hex_17.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_prod_pullDeg_9b9b0696302c
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_prod_pullDeg_9b9b0696302c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:56:27.172374+00:00
-- url     : https://prove2.me/theorems/17b31689-9f5e-5c31-90ce-afc98a768ea7
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pull Secs Model prod pull Deg 9b9b0696302c: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pull Secs Mode
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pull Secs Model prod pull Deg 9b9b0696302c construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pull Secs Model prod pull Deg 9b9b0696302c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPowMulInvMemLatOf.lean#L82-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPowMulInvMemLatOf.lean#L82-L86

import Mathlib
import Definitions.hex_57.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestMore
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_1a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemSpanOfMemIdealMod
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_b3.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPowMulInvMemLatOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.PullSecsModel
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
  {K₁ : Type} [Fintype K₁] {ι₁ : K₁ → Type} [∀ k, Fintype (ι₁ k)]
  {K₀ : Type} [Fintype K₀] [DecidableEq K₀] {ι₀ : K₀ → Type} [∀ k, Fintype (ι₀ k)]
  {y₁ : (Σ k, ι₁ k) → Ω} {y₀ : (Σ k, ι₀ k) → Ω} {k₀ : K₀} {N N' : ℕ} {e : ι₀ k₀ ≃ Fin (N + 1)}
  {x' : Fin (N' + 1) → Ω}
omit [∀ k, Fintype (ι₁ k)] [DecidableEq K₀] [∀ k, Fintype (ι₀ k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_prod_pullDeg_9b9b0696302c (c₁ : ∀ k, ι₁ k) (c₀ : ∀ k, ι₀ k) (β : K₀ → ℤ) :
    ∏ k, IndefiniteRowSideFullHecke.Kleiman2.joinVec y₁ y₀ ⟨k, IndefiniteRowSideFullHecke.Kleiman2.joinChart c₁ c₀ k⟩ ^ (-IndefiniteRowSideFullHecke.Kleiman2.pullDeg β k) =
      genInv y₀ β c₀ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«PullSecsModel».«prod_pullDeg» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_prod_pullDeg_9b9b0696302c
