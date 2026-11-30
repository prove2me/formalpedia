-- Prove2me | Theorems.hex_09.hex_90.Thm_PositivityTheory_KB_AffineStabilizerVanishing_fc_pz_zero
-- name    : PositivityTheory.KB.AffineStabilizerVanishing.fc_pz_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:27:35.005146+00:00
-- url     : https://prove2.me/theorems/09905979-bd02-5d8d-affc-6f6af1e020ca
-- title:
--   Affine Stabilizer Vanishing: fc pz zero
-- statement:
--   The Affine Stabilizer Vanishing construction uses the fc pz zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/TkFcPzTop.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/TkFcPzTop.lean#L62-L65

import Definitions.hex_09.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_EvFinsetSum
import Definitions.hex_bc.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_TkFcPzTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {Y : Type}
variable (v : Y → Y) (f : ℕ → Y)

theorem PositivityTheory.KB.AffineStabilizerVanishing.fc_pz_zero : fc 0 (pz v 0 f) = fun j => v (f j) := by sorry
