-- Prove2me | Theorems.hex_17.hex_dc.Thm_P2M_GlobalTheory_QSA_Grp_nrm_one__db3fe4727c58
-- name    : P2M_GlobalTheory_QSA_Grp_nrm_one__db3fe4727c58
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:45:46.877673+00:00
-- url     : https://prove2.me/theorems/17dcd7e0-3e2f-4d7d-8fd5-da880ffa798c
-- title:
--   P2 M Global Theory QSA Grp nrm one  db3fe4727c58: P2 M Global Theory QSA Grp nrm one  db3fe4727c58
-- statement:
--   The P2 M Global Theory QSA Grp nrm one  db3fe4727c58 construction uses the P2 M Global Theory QSA Grp nrm one  db3fe4727c58 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosureNormOneProductsSubgroupProperties.lean#L72-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosureNormOneProductsSubgroupProperties.lean#L72-L72

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureNormOneProductsSubgroupProperties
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
open GlobalTheory GlobalTheory.QSA GlobalTheory.QSA.Grp
variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {a b : R}
omit [TopologicalSpace R] [IsTopologicalRing R]

theorem P2M_GlobalTheory_QSA_Grp_nrm_one__db3fe4727c58 : nrm (1 : ℍ[R, a, b]) = 1 := by sorry

alias «GlobalTheory».«QSA».«Grp».«nrm_one'» := P2M_GlobalTheory_QSA_Grp_nrm_one__db3fe4727c58
