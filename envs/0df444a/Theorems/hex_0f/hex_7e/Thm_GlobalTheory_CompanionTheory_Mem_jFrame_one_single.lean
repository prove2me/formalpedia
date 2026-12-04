-- Prove2me | Theorems.hex_0f.hex_7e.Thm_GlobalTheory_CompanionTheory_Mem_jFrame_one_single
-- name    : GlobalTheory.CompanionTheory.Mem.jFrame_one_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:07:16.261696+00:00
-- url     : https://prove2.me/theorems/0f7e0eeb-6863-5977-8737-0480be73e00d
-- title:
--   Mem: j Frame one single
-- statement:
--   The Mem construction uses the j Frame one single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IndefiniteSideRowLatticeAdopted.lean#L166-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IndefiniteSideRowLatticeAdopted.lean#L166-L169

import Mathlib
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_73.hex_dd.Def_Formalism_LocalToGlobal_HilbertRowConditions_CenterIdempotentAction
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_ab.hex_28.Def_Formalism_QuotientMetricDivisors_ClassSumDualLe
import Definitions.hex_f4.hex_e4.Def_Formalism_LocalRingCardinality_DataRows
import Definitions.hex_e4.hex_9d.Def_Formalism_HermitianLattices_StatementMaj
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_88.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndefiniteSideRowLatticeAdopted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped Matrix MatrixOrder ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Mem
variable {K : Type} [Field K]
attribute [instance] Chain.inst1 Chain.inst2 Chain.inst3

theorem GlobalTheory.CompanionTheory.Mem.jFrame_one_single {n : ℕ} (σ : K →+* ℂ) (i : Fin n) :
    jFrame σ (1 : Matrix (Fin n) (Fin n) ℂ) (Pi.single i 1) = EuclideanSpace.basisFun (Fin n) ℂ i := by sorry
