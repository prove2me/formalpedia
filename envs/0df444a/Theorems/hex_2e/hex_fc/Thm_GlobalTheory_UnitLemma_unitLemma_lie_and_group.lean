-- Prove2me | Theorems.hex_2e.hex_fc.Thm_GlobalTheory_UnitLemma_unitLemma_lie_and_group
-- name    : GlobalTheory.UnitLemma.unitLemma_lie_and_group
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:17:37.310512+00:00
-- url     : https://prove2.me/theorems/2efc2485-80ec-57a3-8bbf-55d9be5babe2
-- title:
--   Unit Lemma: unit Lemma lie and group
-- statement:
--   The Unit Lemma construction uses the unit Lemma lie and group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitLemmaLieAlgebraUnitaryGroupOfJacquetRallis.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitLemmaLieAlgebraUnitaryGroupOfJacquetRallis.lean#L14-L17

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_60.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaSelfAdjointLieOfCountLimitDescentStatement
import Definitions.hex_6c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaUnitaryGroupOddResidueOfLieStatement
import Definitions.hex_a5.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryLatticeCountRatioTendstoStatement
import Definitions.hex_b3.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearLatticeCountDescentProofStatement
import Definitions.hex_dd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelativeFundamentalLemmaCountIdentityOfUnitMatchStatement
import Definitions.hex_f5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaLieAlgebraUnitaryGroupOfJacquetRallis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
open GlobalTheory GlobalTheory.UnitLemma

theorem GlobalTheory.UnitLemma.unitLemma_lie_and_group (hM : ∀ r : ℕ, GlobalTheory.JR.UnitMatch r) :
    UnitLemmaLie ∧ UnitLemmaGroup := by sorry
