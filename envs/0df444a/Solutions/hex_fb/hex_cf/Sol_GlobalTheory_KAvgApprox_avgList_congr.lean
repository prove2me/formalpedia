-- Prove2me | solution 1 for GlobalTheory.KAvgApprox.avgList_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:14:08.638229+00:00
-- url     : https://prove2.me/submissions/7d6051e8-6d40-4a9b-8ec6-de63b1841544

import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_af.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOnOfRapidDec
import Definitions.hex_b2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGrowthOfThetaSquareIntegrable
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_52.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspAlongOfPairLifts
import Definitions.hex_1c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TypeAtOfDiscreteSeries
import Definitions.hex_74.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsGrowthSobNeTopOfIsAutFunSm
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_56.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GrowthSobZeroNeTop
import Definitions.hex_ae.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactFiniteApproxIdentity
import Definitions.hex_7a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompactCoverIffRapidDecOne
import Definitions.hex_b2.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsKFiniteIteratedCompactAverageApprox
import Theorems.hex_8e.hex_3b.Thm_GlobalTheory_CuspApproxAll_avgList_cons
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.Grow GlobalTheory.Size
open scoped ENNReal Topology Matrix
open GlobalTheory GlobalTheory.KAvgApprox
open Formalism.REAL GlobalTheory.TypeSum
namespace GlobalTheory.KAvgApprox
theorem _root_.solution {D : D7} (θ : InfFam D) (N : GlobalTheory.Grid.Node D) {e e' : ∀ τ, KG (N.M.ε τ) → ℂ}
    (l : List D.what₂.Tau) (h : ∀ τ ∈ l, e τ = e' τ) (φ : GA D N.V → ℂ) :
    GlobalTheory.CuspApproxAll.avgList θ N e l φ = GlobalTheory.CuspApproxAll.avgList θ N e' l φ := by
  induction l with
  | nil => rfl
  | cons τ l ih =>
    rw [GlobalTheory.CuspApproxAll.avgList_cons, GlobalTheory.CuspApproxAll.avgList_cons, h τ List.mem_cons_self,
      ih fun τ' hτ' => h τ' (List.mem_cons_of_mem _ hτ')]
end GlobalTheory.KAvgApprox
