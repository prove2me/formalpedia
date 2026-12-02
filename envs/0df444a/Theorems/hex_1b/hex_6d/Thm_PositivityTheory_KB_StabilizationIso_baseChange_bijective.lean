-- Prove2me | Theorems.hex_1b.hex_6d.Thm_PositivityTheory_KB_StabilizationIso_baseChange_bijective
-- name    : PositivityTheory.KB.StabilizationIso.baseChange_bijective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T16:36:27.135754+00:00
-- url     : https://prove2.me/theorems/1b6db5e8-3042-5654-ab0d-b475986dd844
-- title:
--   Stabilization Iso: base Change bijective
-- statement:
--   The Stabilization Iso construction uses the base Change bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/BaseChangeStability/BaseChangeBijective.lean#L36-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/BaseChangeStability/BaseChangeBijective.lean#L36-L49

import Definitions.hex_e1.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_KStability
import Definitions.hex_89.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_DedekindSR
import Definitions.hex_39.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_GrpHComp
import Definitions.hex_a5.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_BaseChangeStability_BaseChangeBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory UpperTheory.V.KL
open scoped TensorProduct
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StabilizationIso

theorem PositivityTheory.KB.StabilizationIso.baseChange_bijective {M N : ModuleCat.{0} ℤ} (f : M ⟶ N) [IsIso f] :
    Function.Bijective (LinearMap.baseChange ℝ f.hom) := by sorry
