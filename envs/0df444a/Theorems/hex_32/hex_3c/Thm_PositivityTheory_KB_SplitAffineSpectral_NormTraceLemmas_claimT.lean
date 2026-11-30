-- Prove2me | Theorems.hex_32.hex_3c.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_claimT
-- name    : PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.claimT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:51:29.491129+00:00
-- url     : https://prove2.me/theorems/323c13d4-02e8-5d73-bdf5-1e0bdcc2b718
-- title:
--   Norm Trace Lemmas: claim T
-- statement:
--   The Norm Trace Lemmas construction uses the claim T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/CoreMain.lean#L98-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/CoreMain.lean#L98-L133

import Definitions.hex_94.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_CoreRec
import Definitions.hex_72.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_CoreMain
import Theorems.hex_a3.hex_f7.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_PInv_dv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
variable {P Q : Type} [Group P] [Group Q]

theorem PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.claimT (hB : SplitB) (hA : SplitA) (hS : SplitS) (hZ : ZInv) (hEz : E2VanishingFirstColumn) (hEs : E2VanishingOtherColumns)
    (pr : P →* Q) (s : Q →* P) (hs : ∀ g, pr (s g) = g) (u : Q) (hu : ∀ g, g * u = u * g) (m : ℕ)
    (hm : ColPoly pr s u m) (q : ℕ) (hq : q + 1 ≤ m) (x : Bi P Q 1 (q + 2)) (hx : PInv pr x)
    (hv : dv x = 0) (hh : dh x = 0) : GoodT pr x := by sorry
