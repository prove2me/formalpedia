-- Prove2me | Theorems.hex_21.hex_b6.Thm_GlobalTheory_T_depthZeroAdmissible_all_pending_data
-- name    : GlobalTheory.T.depthZeroAdmissible_all_pending_data
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:26:17.213059+00:00
-- url     : https://prove2.me/theorems/21b6a2c9-04c5-5dc6-ba92-87b2a5ad0bfe
-- title:
--   T: depth Zero Admissible all pending data
-- statement:
--   The T construction uses the depth Zero Admissible all pending data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DepthZeroAdmissibleAllPendingDataStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DepthZeroAdmissibleAllPendingDataStatement.lean#L6-L7

import Mathlib
import Definitions.hex_5b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DepthZeroAdmissibleAllPendingData
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_ae.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DepthZeroAdmissibleAllPendingDataStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.depthZeroAdmissible_all_pending_data : ∀ (D : D7) (P : PairedCharacterCondition.Pend D), PairedCharacterCondition.RT.AdmDepthZeroTypes (D := D) → PairedCharacterCondition.admDZ P := by sorry
