-- Prove2me | Theorems.hex_1c.hex_19.Thm_PositivityTheory_KB_sFin_of
-- name    : PositivityTheory.KB.sFin_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:15:21.453742+00:00
-- url     : https://prove2.me/theorems/1c197363-ea88-5df4-8f48-20541c40bc7f
-- title:
--   KB: s Fin of
-- statement:
--   The KB construction uses the s Fin of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/FiniteIndexCase/SFinOf.lean#L12-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/FiniteIndexCase/SFinOf.lean#L12-L41

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_95.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_FinitelyGeneratedTorsion_HglFGOf
import Definitions.hex_aa.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_FinitelyGeneratedTorsion_FgShift
import Definitions.hex_57.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_FiniteIndexCase_SFinOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField UpperTheory.V.KT UpperTheory.V.KL
open scoped TensorProduct
open PositivityTheory PositivityTheory.KB

theorem PositivityTheory.KB.sFin_of : SBridge → SFin := by sorry
