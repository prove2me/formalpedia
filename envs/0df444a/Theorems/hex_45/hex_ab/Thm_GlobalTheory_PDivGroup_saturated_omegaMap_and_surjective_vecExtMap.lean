-- Prove2me | Theorems.hex_45.hex_ab.Thm_GlobalTheory_PDivGroup_saturated_omegaMap_and_surjective_vecExtMap
-- name    : GlobalTheory.PDivGroup.saturated_omegaMap_and_surjective_vecExtMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T17:09:34.146336+00:00
-- url     : https://prove2.me/theorems/45ab0b43-6ccf-5880-bbc1-855c21022292
-- title:
--   PDiv Group: saturated omega Map and surjective vec Ext Map
-- statement:
--   The PDiv Group construction uses the saturated omega Map and surjective vec Ext Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaInjectiveSaturation.lean#L24-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaInjectiveSaturation.lean#L24-L80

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

theorem GlobalTheory.PDivGroup.saturated_omegaMap_and_surjective_vecExtMap
    (hW : GlobalTheory.Published.BarsottiTateDieudonne.WittModule) (p : ℕ) [Fact p.Prime] (R : Type)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (h : (p : R) = 0)
    (G H : PDivGroup p R) (f : G ⟶ H) (hinj : Function.Injective (omegaMap G H f))
    (hgen : ∀ x : G.VecExt, ∃ r : R, r ≠ 0 ∧ r • x ∈ LinearMap.range (vecExtMap f)) :
    (∀ (r : R) (w : G.omega), r ≠ 0 → r • w ∈ LinearMap.range (omegaMap G H f) →
      w ∈ LinearMap.range (omegaMap G H f)) ∧ Function.Surjective (vecExtMap f) := by sorry
