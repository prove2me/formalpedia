-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MemQ.RRset_eq_iota_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:29:16.625584+00:00
-- url     : https://prove2.me/submissions/bcebe296-7c72-44b8-9dda-56e97a90054b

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
import Theorems.hex_ce.hex_59.Thm_GlobalTheory_CompanionTheory_MemQ_iota_starProjection_Qsp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
open scoped Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MemQ
namespace GlobalTheory.CompanionTheory.MemQ
theorem _root_.solution : ∀ (D : D7) (EE : Type) [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
    [FiniteDimensional ℂ EE] (X : RowSide D EE) (μ : D.what₂.Tup),
    X.RRset μ = X.iota μ '' ((X.Mtilde μ).carrier ∩ (X.V0 μ : Set (X.Amb μ))) := by
  intro D EE _ _ _ X μ
  unfold RowSide.RRset RowSide.LamSet
  rw [Set.image_image]
  refine Set.image_congr ?_
  rintro x ⟨-, hx⟩
  exact iota_starProjection_Qsp X μ hx
end GlobalTheory.CompanionTheory.MemQ
