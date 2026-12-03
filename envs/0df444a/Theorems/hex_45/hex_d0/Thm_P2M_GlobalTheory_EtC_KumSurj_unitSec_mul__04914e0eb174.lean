-- Prove2me | Theorems.hex_45.hex_d0.Thm_P2M_GlobalTheory_EtC_KumSurj_unitSec_mul__04914e0eb174
-- name    : P2M_GlobalTheory_EtC_KumSurj_unitSec_mul__04914e0eb174
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:22:04.192604+00:00
-- url     : https://prove2.me/theorems/45d08a3f-0ffe-57e9-88d1-b2efdfa49857
-- title:
--   P2 M Global Theory Et C Kum Surj unit Sec mul  04914e0eb174: P2 M Global Theory Et C Kum Surj unit Sec mul  04914e0eb174
-- statement:
--   The P2 M Global Theory Et C Kum Surj unit Sec mul  04914e0eb174 construction uses the P2 M Global Theory Et C Kum Surj unit Sec mul  04914e0eb174 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitKummerEqOfPicardTorsionFree.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitKummerEqOfPicardTorsionFree.lean#L15-L18

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_4a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKummerBoundaryEtaleCohomologyStatement
import Definitions.hex_3c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeZeroSectionClassPropertiesStatement
import Definitions.hex_f3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyCoefficientMapFunctorialAdditiveStatement
import Definitions.hex_83.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDescentPicardGroupStatement
import Definitions.hex_0c.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveMultiplicativeGroupSectionsUnits
import Definitions.hex_82.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitKummerEqOfPicardTorsionFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KumSurj

theorem P2M_GlobalTheory_EtC_KumSurj_unitSec_mul__04914e0eb174 {U : Scheme.{0}} (u v : (Γ(U, ⊤))ˣ) : unitSec (u * v) = unitSec u + unitSec v := by sorry

alias «GlobalTheory».«EtC».«KumSurj».«unitSec_mul'» := P2M_GlobalTheory_EtC_KumSurj_unitSec_mul__04914e0eb174
