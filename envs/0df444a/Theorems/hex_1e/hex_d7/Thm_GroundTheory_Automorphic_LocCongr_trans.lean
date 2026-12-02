-- Prove2me | Theorems.hex_1e.hex_d7.Thm_GroundTheory_Automorphic_LocCongr_trans
-- name    : GroundTheory.Automorphic.LocCongr.trans
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T13:04:55.114372+00:00
-- url     : https://prove2.me/theorems/1ed7cea6-d603-5f17-9f31-e562534cf1b1
-- title:
--   Loc Congr: trans
-- statement:
--   The Loc Congr construction uses the trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianHasse.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianHasse.lean#L51-L53

import Mathlib
import Definitions.hex_66.hex_2b.Def_GroundTheory_AutomorphicForms_HermitianValues
import Definitions.hex_01.hex_e8.Def_GroundTheory_AutomorphicForms_HermitianHasse
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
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
open Module Matrix TensorProduct NumberField IsDedekindDomain GroundTheory.Global
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommRing R] [Algebra K R]

theorem GroundTheory.Automorphic.LocCongr.trans {H H' H'' : Matrix ι ι E} (h : LocCongr K R H H') (h' : LocCongr K R H' H'') :
    LocCongr K R H H'' := by sorry
