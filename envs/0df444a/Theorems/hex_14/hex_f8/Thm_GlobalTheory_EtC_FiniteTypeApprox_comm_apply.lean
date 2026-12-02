-- Prove2me | Theorems.hex_14.hex_f8.Thm_GlobalTheory_EtC_FiniteTypeApprox_comm_apply
-- name    : GlobalTheory.EtC.FiniteTypeApprox.comm_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:37:19.846853+00:00
-- url     : https://prove2.me/theorems/14f8e9e6-114a-5c60-9245-f51f52a407c0
-- title:
--   Finite Type Approx: comm apply
-- statement:
--   The Finite Type Approx construction uses the comm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyInjectiveOfIsoOnFiniteTypeRings.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyInjectiveOfIsoOnFiniteTypeRings.lean#L16-L18

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexCohomologyCommutesWithFilteredColimitsStatement
import Definitions.hex_6c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleFaithfullyFlatRingHomBasicPropertiesStatement
import Definitions.hex_cd.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreservesFilteredColimitsAddCommGrpIffElementsStatement
import Definitions.hex_d1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFilteredColimitFiniteTypeIntRings
import Definitions.hex_57.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyInjectiveOfIsoOnFiniteTypeRings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FiniteTypeApprox

theorem GlobalTheory.EtC.FiniteTypeApprox.comm_apply {K L : AbCx} (φ : K ⟶ L) (i j : ℤ) (x : K.X i) :
    φ.f j (K.d i j x) = L.d i j (φ.f i x) := by sorry
