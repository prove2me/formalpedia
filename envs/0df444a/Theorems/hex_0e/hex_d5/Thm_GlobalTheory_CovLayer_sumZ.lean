-- Prove2me | Theorems.hex_0e.hex_d5.Thm_GlobalTheory_CovLayer_sumZ
-- name    : GlobalTheory.CovLayer.sumZ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T22:24:07.179478+00:00
-- url     : https://prove2.me/theorems/0ed586e1-2a80-5ea8-b025-985e74f753c8
-- title:
--   Cov Layer: sum Z
-- statement:
--   The Cov Layer construction uses the sum Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLatticeLayerCoverBasisModPow.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLatticeLayerCoverBasisModPow.lean#L20-L22

import Mathlib
import Definitions.hex_03.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TupMemLatT
import Definitions.hex_69.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepTupleSpanSaturationBoundStatement
import Definitions.hex_e9.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepTupleRelationMemPowSpanStatement
import Definitions.hex_45.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScaledProductSpanLatticeExistsPadicBasisStatement
import Definitions.hex_50.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousRepOfMatrixTuplePadicBasisStatement
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScaledProductSpanLatticeStableGaloisRepTupleStatement
import Definitions.hex_f2.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScaledProductSpanLatticeEntriesAndSpanStatement
import Definitions.hex_fc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceEstimateScaledProductSpanLatticeStatement
import Definitions.hex_14.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLatticeLayerCoverBasisModPow
import Theorems.hex_cf.hex_7f.Thm_GlobalTheory_ExpImage_Solv_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.CovLayer
open GlobalTheory.TraceConjugationCover
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CovLayer.sumZ {Γ V : Type} [AddCommGroup V] [Module (Om l) V] [Module ℤ_[l] V] [IsScalarTower ℤ_[l] (Om l) V]
    (v : Γ → V) (F : Γ →₀ ℤ_[l]) : (F.sum fun g c => zOm l c • v g) = Finsupp.linearCombination ℤ_[l] v F := by sorry
