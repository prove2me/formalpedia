-- Prove2me | Theorems.hex_25.hex_1b.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_q_of_mem
-- name    : PositivityTheory.KB.SpectralGap.HilbertPairing.q_of_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:56:40.280691+00:00
-- url     : https://prove2.me/theorems/251b5cb4-c188-4655-ada6-cc4a9bb68ec1
-- title:
--   Hilbert Pairing: q of mem
-- statement:
--   The Hilbert Pairing construction uses the q of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/ClosureBound.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/ClosureBound.lean#L24-L25

import Mathlib
import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
import Definitions.hex_97.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_ClosureBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.HilbertPairing
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (W : Submodule ℝ H) [W.HasOrthogonalProjection]

theorem PositivityTheory.KB.SpectralGap.HilbertPairing.q_of_mem {x : H} (hx : x ∈ W) : q W x = 0 := by sorry
