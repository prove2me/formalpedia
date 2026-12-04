-- Prove2me | Theorems.hex_43.hex_59.Thm_GlobalTheory_SmoothFactor_exists_sum_conv_ccArch
-- name    : GlobalTheory.SmoothFactor.exists_sum_conv_ccArch
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:05:44.911818+00:00
-- url     : https://prove2.me/theorems/43598b9f-004c-5afc-b932-a7e727f7e0f2
-- title:
--   Smooth Factor: exists sum conv cc Arch
-- statement:
--   The Smooth Factor construction uses the exists sum conv cc Arch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsClosedEmbeddingOfLocallyCompact.lean#L56-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsClosedEmbeddingOfLocallyCompact.lean#L56-L64

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.SplitWeil NumberField GlobalTheory.Orb Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AutomorphicL2Unitary (conv)
open scoped Topology ContDiff Matrix
noncomputable section
open GlobalTheory
open GlobalTheory.SmoothFactor
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} (J : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.SmoothFactor.exists_sum_conv_ccArch (hDM : Published.DixmierMalliavinFactorisation) (h : IsCMExt F E σ) (w : InfinitePlace F)
    (μ : Measure (GArch σ J w)) [μ.IsHaarMeasure] {V : Set (GArch σ J w)} (hV : V ∈ 𝓝 1) {f : GArch σ J w → ℂ}
    (hf : f ∈ CcArch σ J w) :
    ∃ (N : ℕ) (g h : Fin N → GArch σ J w → ℂ),
      (∀ i, g i ∈ CcArch σ J w ∧ h i ∈ CcArch σ J w ∧ tsupport (g i) ⊆ V ∧ tsupport (h i) ⊆ tsupport f) ∧
      f = ∑ i, conv μ (g i) (h i) := by sorry
