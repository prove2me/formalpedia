-- Prove2me | Theorems.hex_08.hex_89.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_prism_mul
-- name    : PositivityTheory.KB.SplitAffineSpectral.PrismSpan.prism_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:56:28.393976+00:00
-- url     : https://prove2.me/theorems/0889aed3-5e27-5980-b381-344ad06bb0e1
-- title:
--   Prism Span: prism mul
-- statement:
--   The Prism Span construction uses the prism mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanPrism.lean#L106-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanPrism.lean#L106-L117

import Mathlib
import Definitions.hex_7a.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_Transfer
import Definitions.hex_71.hex_d6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcCons
import Definitions.hex_17.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanPrism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.PrismSpan
open PositivityTheory.KB.SplitAffineSpectral
variable {Y : Type}

theorem PositivityTheory.KB.SplitAffineSpectral.PrismSpan.prism_mul {P : Type} [Group P] (φ : P → P) (h : P) : ∀ {n : ℕ} (F : (Fin (n + 1) → P) → ℝ)
    (y : Fin n → P), prism φ F (fun i => h * y i) =
      prism (fun z => h⁻¹ * φ (h * z)) (fun z => F (fun i => h * z i)) y
  := by sorry
