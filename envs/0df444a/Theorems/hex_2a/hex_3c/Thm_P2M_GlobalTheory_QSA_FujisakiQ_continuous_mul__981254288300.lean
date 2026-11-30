-- Prove2me | Theorems.hex_2a.hex_3c.Thm_P2M_GlobalTheory_QSA_FujisakiQ_continuous_mul__981254288300
-- name    : P2M_GlobalTheory_QSA_FujisakiQ_continuous_mul__981254288300
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:20:07.201463+00:00
-- url     : https://prove2.me/theorems/2a3c4416-e9f2-58aa-a8e5-dbb3f6aeb8ff
-- title:
--   P2 M Global Theory QSA Fujisaki Q continuous mul  981254288300: P2 M Global Theory QSA Fujisaki Q continuous mul  981254288300
-- statement:
--   The P2 M Global Theory QSA Fujisaki Q continuous mul  981254288300 construction uses the P2 M Global Theory QSA Fujisaki Q continuous mul  981254288300 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FujisakiDivisionQuaternionAlgebraModCentre.lean#L80-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FujisakiDivisionQuaternionAlgebraModCentre.lean#L80-L82

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_d3.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMinkowskiExistsShortRationalVectorStatement
import Definitions.hex_91.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FujisakiDivisionQuaternionAlgebraModCentre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.QSA GlobalTheory.QSA.FujisakiQ
variable {R : Type*} [CommRing R] {a b : R}
variable [TopologicalSpace R] [IsTopologicalRing R]

theorem P2M_GlobalTheory_QSA_FujisakiQ_continuous_mul__981254288300 : Continuous fun p : ℍ[R, a, b] × ℍ[R, a, b] => p.1 * p.2 := by sorry

alias «GlobalTheory».«QSA».«FujisakiQ».«continuous_mul'» := P2M_GlobalTheory_QSA_FujisakiQ_continuous_mul__981254288300
