-- Prove2me | solution 1 for GlobalTheory.CovLayer.coord_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:27:28.504508+00:00
-- url     : https://prove2.me/submissions/49f0c249-3c5b-422c-b6f4-784ae2d08c49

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
namespace GlobalTheory.CovLayer
theorem _root_.solution {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℚ_[l] V] [Module ℤ_[l] V]
    [IsScalarTower ℤ_[l] ℚ_[l] V] {b : ι → V} (hb : LinearIndependent ℚ_[l] b) {v w : ι → ℤ_[l]}
    (h : ∑ i, v i • b i = ∑ i, w i • b i) : v = w := by
  have hz : LinearIndependent ℤ_[l] b := (LinearIndependent.iff_fractionRing ℤ_[l] ℚ_[l]).2 hb
  funext i
  exact Fintype.linearIndependent_iffₛ.1 hz v w h i
end GlobalTheory.CovLayer
