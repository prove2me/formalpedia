-- Prove2me | Theorems.hex_1b.hex_9c.Thm_UpperTheory_FiniteGenerationAndTorsion_hglFG_of
-- name    : UpperTheory.FiniteGenerationAndTorsion.hglFG_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:00:06.170409+00:00
-- url     : https://prove2.me/theorems/1b9c92c0-b742-5cea-abb9-12e64c0bb2be
-- title:
--   Finite Generation And Torsion: hgl FG of
-- statement:
--   The Finite Generation And Torsion construction uses the hgl FG of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/FinitelyGeneratedTorsion/HglFGOf.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/FinitelyGeneratedTorsion/HglFGOf.lean#L12-L23

import Definitions.hex_8f.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_FinitelyGeneratedTorsion_TensTorsion
import Definitions.hex_71.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Assembly
import Definitions.hex_95.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_FinitelyGeneratedTorsion_HglFGOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory NumberField
open UpperTheory UpperTheory.FiniteGenerationAndTorsion
open UpperTheory.V UpperTheory.V.KH

theorem UpperTheory.FiniteGenerationAndTorsion.hglFG_of (h : FgShift) : HglFG := by sorry
