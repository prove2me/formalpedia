-- Prove2me | Theorems.hex_11.hex_cc.Thm_GlobalTheory_CompPhase_map_ex_skw
-- name    : GlobalTheory.CompPhase.map_ex_skw
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:16:45.691859+00:00
-- url     : https://prove2.me/theorems/11ccac08-cae2-5fff-a9bc-03f42790d742
-- title:
--   Comp Phase: map ex skw
-- statement:
--   The Comp Phase construction uses the map ex skw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompatiblePhaseExists.lean#L108-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompatiblePhaseExists.lean#L108-L114

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_42.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatiblePhaseExists
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompPhase
variable {R S : Type} [CommRing R] [Ring S] [Algebra R S] {st : S →+ S} {e : S} {h : R}

theorem GlobalTheory.CompPhase.map_ex_skw {T : Type} [Ring T] (π : S →+* T) {a y : S} (h1 : π (y - a) = 0) (h2 : π (st (y - a)) = 0)
    (hm : ∀ x y, st (x * y) = st y * st x) : π (ex h (skw st e h y)) = π (ex h (skw st e h a)) := by sorry
