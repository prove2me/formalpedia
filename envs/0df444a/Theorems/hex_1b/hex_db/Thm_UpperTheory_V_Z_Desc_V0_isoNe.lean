-- Prove2me | Theorems.hex_1b.hex_db.Thm_UpperTheory_V_Z_Desc_V0_isoNe
-- name    : UpperTheory.V.Z.Desc.V0.isoNe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T13:21:26.757344+00:00
-- url     : https://prove2.me/theorems/1bdbdd5a-0e82-53d6-b4b5-3a80bcdf1e3a
-- title:
--   V0: iso Ne
-- statement:
--   The V0 construction uses the iso Ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalDescent/GLDenseRanges/InertiaPartMaps/ValOrd.lean#L280-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalDescent/GLDenseRanges/InertiaPartMaps/ValOrd.lean#L280-L392

import Definitions.hex_c3.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalDescent_GLDenseRanges_KirCusp
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_81.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIwasawaDecompositionUpperUnitriangularInte
import Definitions.hex_06.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalDescent_GLDenseRanges_InertiaPartMaps_ValOrd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.Hi.GlAx
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Desc UpperTheory.V.Z.Desc.V0

theorem UpperTheory.V.Z.Desc.V0.isoNe : IsoNe := by sorry
