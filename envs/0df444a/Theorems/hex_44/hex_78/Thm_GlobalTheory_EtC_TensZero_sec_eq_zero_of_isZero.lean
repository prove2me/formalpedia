-- Prove2me | Theorems.hex_44.hex_78.Thm_GlobalTheory_EtC_TensZero_sec_eq_zero_of_isZero
-- name    : GlobalTheory.EtC.TensZero.sec_eq_zero_of_isZero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:23:12.543977+00:00
-- url     : https://prove2.me/theorems/4478806e-0062-5b95-b6b5-23d27833e0e2
-- title:
--   Tens Zero: sec eq zero of is Zero
-- statement:
--   The Tens Zero construction uses the sec eq zero of is Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsZeroTensorOfDegreeZeroComplexes.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsZeroTensorOfDegreeZeroComplexes.lean#L12-L20

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_4e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigEtaleModuleSheafMonoEpiIffSections
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_45.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroTensorOfDegreeZeroComplexes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TensZero
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.TensZero.sec_eq_zero_of_isZero {F : Shv R} (hF : IsZero F) {U : Scheme.{0}} (a : Sec F U) : a = 0 := by sorry
