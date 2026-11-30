-- Prove2me | Theorems.hex_2b.hex_32.Thm_PositivityTheory_KB_AffineStabilizerVanishing_tk_ext
-- name    : PositivityTheory.KB.AffineStabilizerVanishing.tk_ext
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:28:14.433445+00:00
-- url     : https://prove2.me/theorems/2b327019-03c1-411c-88ed-c174a73ce8a2
-- title:
--   Affine Stabilizer Vanishing: tk ext
-- statement:
--   The Affine Stabilizer Vanishing construction uses the tk ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/TkFcPzTop.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/TkFcPzTop.lean#L23-L29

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

theorem PositivityTheory.KB.AffineStabilizerVanishing.tk_ext {m : ℕ} (y : Fin (m + 1) → Y) : tk (m + 1) (ext y) = y := by sorry
