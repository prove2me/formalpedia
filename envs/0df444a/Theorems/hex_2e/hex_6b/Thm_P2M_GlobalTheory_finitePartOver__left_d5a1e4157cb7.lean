-- Prove2me | Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
-- name    : P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:00:31.284305+00:00
-- url     : https://prove2.me/theorems/2e6b7286-d5ea-5d88-a4e8-6d6c8b28b5c4
-- title:
--   P2 M Global Theory finite Part Over  left d5a1e4157cb7: P2 M Global Theory finite Part Over  left d5a1e4157cb7
-- statement:
--   The P2 M Global Theory finite Part Over  left d5a1e4157cb7 construction uses the P2 M Global Theory finite Part Over  left d5a1e4157cb7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinitePartLePreimageOfClosedFibreSubset.lean#L337-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinitePartLePreimageOfClosedFibreSubset.lean#L337-L338

import Mathlib
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_64.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGrpObjOfFlatClosed
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open IsLocalRing TensorProduct CategoryTheory Limits AlgebraicGeometry
universe u
open MonoidalCategory CartesianMonoidalCategory MonObj
variable {R : CommRingCat.{u}}

theorem P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7 {S : Scheme.{u}} (G : Over S) :
    (finitePartOverι G).left = (finitePart G.hom).ι := by sorry

alias «GlobalTheory».«finitePartOverι_left» := P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7

attribute [defeq] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
