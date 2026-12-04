-- Prove2me | Theorems.hex_0c.hex_35.Thm_P2M_GlobalTheory_CompPhase_st_one__d79a4a412b08
-- name    : P2M_GlobalTheory_CompPhase_st_one__d79a4a412b08
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:02:06.017019+00:00
-- url     : https://prove2.me/theorems/0c35b4e1-adc7-50ba-a283-db32ef22697a
-- title:
--   P2 M Global Theory Comp Phase st one  d79a4a412b08: P2 M Global Theory Comp Phase st one  d79a4a412b08
-- statement:
--   The P2 M Global Theory Comp Phase st one  d79a4a412b08 construction uses the P2 M Global Theory Comp Phase st one  d79a4a412b08 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompatiblePhaseExists.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompatiblePhaseExists.lean#L23-L26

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

theorem P2M_GlobalTheory_CompPhase_st_one__d79a4a412b08 (hm : ∀ x y, st (x * y) = st y * st x) (hi : ∀ x, st (st x) = x) : st 1 = 1 := by sorry

alias «GlobalTheory».«CompPhase».«st_one'» := P2M_GlobalTheory_CompPhase_st_one__d79a4a412b08
