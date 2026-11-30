-- Prove2me | Theorems.hex_41.hex_8e.Thm_PositivityTheory_KB_AffineStabilizerVanishing_dC_prismH
-- name    : PositivityTheory.KB.AffineStabilizerVanishing.dC_prismH
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:26:07.9834+00:00
-- url     : https://prove2.me/theorems/418ee169-252c-5f2e-b7dd-399d68c883b1
-- title:
--   Affine Stabilizer Vanishing: d C prism H
-- statement:
--   The Affine Stabilizer Vanishing construction uses the d C prism H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/TkFcPzTop.lean#L140-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/TkFcPzTop.lean#L140-L165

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

theorem PositivityTheory.KB.AffineStabilizerVanishing.dC_prismH {Y : Type} (v : Y → Y) (m : ℕ) (F : (Fin (m + 2) → Y) → ℝ) (hF : dC F = 0)
    (f : ℕ → Y) : dC (prismH v m F) (tk (m + 2) f) = F (tk (m + 2) fun j => v (f j)) - F (tk (m + 2) f) := by sorry
