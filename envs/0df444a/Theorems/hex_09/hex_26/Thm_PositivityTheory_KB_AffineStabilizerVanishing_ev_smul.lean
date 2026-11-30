-- Prove2me | Theorems.hex_09.hex_26.Thm_PositivityTheory_KB_AffineStabilizerVanishing_ev_smul
-- name    : PositivityTheory.KB.AffineStabilizerVanishing.ev_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:59:58.220136+00:00
-- url     : https://prove2.me/theorems/0926df8b-27e2-53c5-b22d-379e421b3abd
-- title:
--   Affine Stabilizer Vanishing: ev smul
-- statement:
--   The Affine Stabilizer Vanishing construction uses the ev smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/MapPartialProd.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/MapPartialProd.lean#L31-L33

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_43.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_MapPartialProd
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
variable {G H K Y : Type} [Group G] [Group H] [Group K] [MulAction H Y]

theorem PositivityTheory.KB.AffineStabilizerVanishing.ev_smul (ρ : G →* H) {m : ℕ} (F : (Fin (m + 1) → Y) → ℝ) (y : Y) (c : ℝ) (z : Chn G m) :
    ev ρ F y (c • z) = c * ev ρ F y z := by sorry
