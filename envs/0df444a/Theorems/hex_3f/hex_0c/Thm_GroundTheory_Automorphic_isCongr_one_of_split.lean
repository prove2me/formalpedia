-- Prove2me | Theorems.hex_3f.hex_0c.Thm_GroundTheory_Automorphic_isCongr_one_of_split
-- name    : GroundTheory.Automorphic.isCongr_one_of_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T13:11:14.22685+00:00
-- url     : https://prove2.me/theorems/3f0c1e13-9be8-541b-ae2c-aebc33cab1a6
-- title:
--   Automorphic: is Congr one of split
-- statement:
--   The Automorphic construction uses the is Congr one of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianExistenceLocal.lean#L45-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianExistenceLocal.lean#L45-L78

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
variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem GroundTheory.Automorphic.isCongr_one_of_split (H : Matrix ι ι (F × F)) (hH : IsHermitianFor (conjHom F (F × F)) H)
    (hu : IsUnit H.det) : IsCongr (conjHom F (F × F)) H 1 := by sorry
