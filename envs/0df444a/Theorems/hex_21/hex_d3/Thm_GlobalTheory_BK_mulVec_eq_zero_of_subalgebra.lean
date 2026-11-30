-- Prove2me | Theorems.hex_21.hex_d3.Thm_GlobalTheory_BK_mulVec_eq_zero_of_subalgebra
-- name    : GlobalTheory.BK.mulVec_eq_zero_of_subalgebra
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:38:02.261908+00:00
-- url     : https://prove2.me/theorems/21d3dd8f-7743-5732-85b2-bf0df8da658c
-- title:
--   BK: mul Vec eq zero of subalgebra
-- statement:
--   The BK construction uses the mul Vec eq zero of subalgebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveOfPhiModuleExactTriple.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveOfPhiModuleExactTriple.lean#L10-L22

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_34.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MulVecEqZeroOfSubalgebra
import Definitions.hex_72.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveOfPhiModuleExactTriple
import Theorems.hex_2a.hex_b8.Thm_GlobalTheory_SubalgebraMulVecZero_mulVec_eq_zero_of_subalgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open Matrix
open GlobalTheory GlobalTheory.BK

theorem GlobalTheory.BK.mulVec_eq_zero_of_subalgebra {O S : Type} [CommRing O] [CommRing S] [IsDomain S] [Algebra O S]
    (B : Subalgebra O S) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix κ ι S) (hM : ∀ i j, M i j ∈ B)
    (hinj : ∀ v : ι → S, (∀ j, v j ∈ B) → M *ᵥ v = 0 → v = 0) (w : ι → S) (hw : M *ᵥ w = 0) :
    w = 0 := by sorry
