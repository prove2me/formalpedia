-- Prove2me | Theorems.hex_42.hex_8a.Thm_GlobalTheory_PDivGroup_mem_range_rigOfOmega_of_smul
-- name    : GlobalTheory.PDivGroup.mem_range_rigOfOmega_of_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T17:11:16.447878+00:00
-- url     : https://prove2.me/theorems/428a1c3a-61e5-51bf-82a7-edc244fbab2b
-- title:
--   PDiv Group: mem range rig Of Omega of smul
-- statement:
--   The PDiv Group construction uses the mem range rig Of Omega of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaInjectiveSaturation.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaInjectiveSaturation.lean#L17-L22

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_3f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearRankComparisonStatement
import Definitions.hex_d1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFiniteStatement
import Definitions.hex_92.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPullbackBasisStatement
import Definitions.hex_8f.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerschiebungFrobeniusKernelRangeStatement
import Definitions.hex_61.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaInjectiveSaturation
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory
open GlobalTheory.PDivGroup

theorem GlobalTheory.PDivGroup.mem_range_rigOfOmega_of_smul {p : ℕ} {R : Type} [CommRing R] [IsDomain R]
    (G : PDivGroup p R) [Module.Free R G.VecExt] (r : R) (x : G.RigExt) (hr : r ≠ 0)
    (hx : r • x ∈ LinearMap.range G.rigOfOmega) : x ∈ LinearMap.range G.rigOfOmega := by sorry
