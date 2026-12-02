-- Prove2me | Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
-- name    : GroundTheory.Automorphic.IsCongr.trans
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:57:21.083156+00:00
-- url     : https://prove2.me/theorems/1395b8e9-999d-5b52-ba92-69f5b923ddee
-- title:
--   Is Congr: trans
-- statement:
--   The Is Congr construction uses the trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalForms.lean#L145-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalForms.lean#L145-L151

import Mathlib
import Definitions.hex_ce.hex_b4.Def_GroundTheory_AutomorphicForms_HermitianBinaryValues
import Definitions.hex_30.hex_4a.Def_GroundTheory_AutomorphicForms_UnitaryGroupScheme
import Definitions.hex_bf.hex_10.Def_GroundTheory_AutomorphicForms_HermitianLocalForms
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans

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
variable {A : Type*} [CommRing A] (s : A →+* A) {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {s}

theorem GroundTheory.Automorphic.IsCongr.trans {H H' H'' : Matrix ι ι A} (h : IsCongr s H H') (h' : IsCongr s H' H'') :
    IsCongr s H H'' := by sorry
