-- Prove2me | Theorems.hex_2b.hex_3d.Thm_PositivityTheory_KB_AffineStabilizerVanishing_aff_alg_inj
-- name    : PositivityTheory.KB.AffineStabilizerVanishing.aff_alg_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:15:35.492322+00:00
-- url     : https://prove2.me/theorems/2b3ddc74-f6f3-57fe-a7a6-cadcaef21616
-- title:
--   Affine Stabilizer Vanishing: aff alg inj
-- statement:
--   The Affine Stabilizer Vanishing construction uses the aff alg inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/Affine.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/Affine.lean#L15-L16

import Definitions.hex_1b.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PHeckeFormal
import Definitions.hex_c2.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_Affine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L]

theorem PositivityTheory.KB.AffineStabilizerVanishing.aff_alg_inj : Function.Injective (algebraMap (𝓞 L) L) := by sorry
