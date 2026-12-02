-- Prove2me | Theorems.hex_1d.hex_6e.Thm_GroundTheory_Automorphic_isometric_iff_isCongr
-- name    : GroundTheory.Automorphic.isometric_iff_isCongr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:57:21.641253+00:00
-- url     : https://prove2.me/theorems/1d6e8a9f-1821-5d7e-934c-6de1991eeb37
-- title:
--   Automorphic: isometric iff is Congr
-- statement:
--   The Automorphic construction uses the isometric iff is Congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalForms.lean#L197-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalForms.lean#L197-L216

import Mathlib
import Definitions.hex_ce.hex_b4.Def_GroundTheory_AutomorphicForms_HermitianBinaryValues
import Definitions.hex_30.hex_4a.Def_GroundTheory_AutomorphicForms_UnitaryGroupScheme
import Definitions.hex_bf.hex_10.Def_GroundTheory_AutomorphicForms_HermitianLocalForms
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
open Module Matrix TensorProduct
variable {F A : Type*} [Field F] [Field A] [Algebra F A] [Algebra.IsQuadraticExtension F A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem GroundTheory.Automorphic.isometric_iff_isCongr (h h' : HermitianForm F A (ι → A)) :
    HermitianForm.Isometric h h' ↔
      IsCongr (conjHom F A) (gram h'.toSesq (Pi.basisFun A ι)) (gram h.toSesq (Pi.basisFun A ι)) := by sorry
