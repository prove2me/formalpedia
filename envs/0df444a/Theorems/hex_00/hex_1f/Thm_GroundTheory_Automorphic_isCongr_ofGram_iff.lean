-- Prove2me | Theorems.hex_00.hex_1f.Thm_GroundTheory_Automorphic_isCongr_ofGram_iff
-- name    : GroundTheory.Automorphic.isCongr_ofGram_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T13:11:14.384402+00:00
-- url     : https://prove2.me/theorems/001ff734-458e-5160-b1b1-d3097cf86924
-- title:
--   Automorphic: is Congr of Gram iff
-- statement:
--   The Automorphic construction uses the is Congr of Gram iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianExistenceLocal.lean#L177-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianExistenceLocal.lean#L177-L182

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
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem GroundTheory.Automorphic.isCongr_ofGram_iff (H H' : Matrix ι ι A) (hH : IsHermitianFor (conjHom F A) H)
    (hu : IsUnit H.det) (hH' : IsHermitianFor (conjHom F A) H') (hu' : IsUnit H'.det) :
    HermitianForm.Isometric (HermitianForm.ofGram H hH hu) (HermitianForm.ofGram H' hH' hu') ↔
      IsCongr (conjHom F A) H H' := by sorry
