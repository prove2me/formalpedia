-- Prove2me | Theorems.hex_02.hex_84.Thm_GroundTheory_Automorphic_isCongr_diagonal_of_sq
-- name    : GroundTheory.Automorphic.isCongr_diagonal_of_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T13:11:10.82207+00:00
-- url     : https://prove2.me/theorems/0284c11f-e18c-513e-b959-2b44c9b335fb
-- title:
--   Automorphic: is Congr diagonal of sq
-- statement:
--   The Automorphic construction uses the is Congr diagonal of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianExistenceLocal.lean#L224-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianExistenceLocal.lean#L224-L237

import Mathlib
import Definitions.hex_01.hex_e8.Def_GroundTheory_AutomorphicForms_HermitianHasse
import Definitions.hex_49.hex_8c.Def_GroundTheory_AutomorphicForms_HermitianClassification
import Definitions.hex_a1.hex_a6.Def_GroundTheory_AutomorphicForms_HermitianExistenceLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix
variable {F A : Type*} [Field F] [Field A] [Algebra F A] [Algebra.IsQuadraticExtension F A]

theorem GroundTheory.Automorphic.isCongr_diagonal_of_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (a c s : ι → F)
    (hs0 : ∀ i, s i ≠ 0) (hs : ∀ i, s i ^ 2 * a i = c i) :
    IsCongr (conjHom F A) (diagonal fun i => algebraMap F A (a i))
      (diagonal fun i => algebraMap F A (c i)) := by sorry
