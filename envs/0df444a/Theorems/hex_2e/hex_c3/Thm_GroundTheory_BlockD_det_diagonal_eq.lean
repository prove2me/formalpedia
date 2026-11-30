-- Prove2me | Theorems.hex_2e.hex_c3.Thm_GroundTheory_BlockD_det_diagonal_eq
-- name    : GroundTheory.BlockD.det_diagonal_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:54:07.301538+00:00
-- url     : https://prove2.me/theorems/2ec3a763-8af4-5e06-aa98-29996309b7a7
-- title:
--   Block D: det diagonal eq
-- statement:
--   The Block D construction uses the det diagonal eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/ClassicalIdeles/ExistsPosBoundsOfIsCompact.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/ClassicalIdeles/ExistsPosBoundsOfIsCompact.lean#L55-L61

import Mathlib
import Definitions.hex_ee.hex_4a.Def_Formalism_UnipotentAdelicQuotients_SiegelSetsSL2Adelic
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_be.hex_c3.Def_GroundTheory_IdeleRoots_ClassicalIdeles_ExistsPosBoundsOfIsCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GroundTheory GroundTheory.BlockD
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.BlockD.det_diagonal_eq {n : ℕ} (γ : GL (Fin n) K) :
    AdelicGLn.det K n (AdelicGLn.diagonal K n γ) =
      IdeleGroup.diagonal K (Matrix.GeneralLinearGroup.det γ) := by sorry
