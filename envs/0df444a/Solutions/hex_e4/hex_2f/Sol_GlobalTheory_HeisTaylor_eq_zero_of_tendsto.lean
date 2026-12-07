-- Prove2me | solution 1 for GlobalTheory.HeisTaylor.eq_zero_of_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:29:44.862102+00:00
-- url     : https://prove2.me/submissions/5429a671-f2b2-4daa-8bfa-56b328999fe1

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_7d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaMatrixCoeffRapidDecayRealFunctional
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_1c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergTranslateThetaContinuousDifferentiable
import Theorems.hex_d1.hex_3e.Thm_GlobalTheory_HeisTaylor_enorm_le_supN
import Theorems.hex_70.hex_98.Thm_GlobalTheory_HeisTaylor_supN_heisO
import Theorems.hex_d8.hex_e4.Thm_P2M_GlobalTheory_HeisTaylor_heisO_sub__a8c6f5d342d2
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
import Theorems.hex_d2.hex_90.Thm_GlobalTheory_Grow_IsQuotIntL1_unique
import Theorems.hex_f8.hex_e8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TransvectionAction_IsTransv_unique
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_61.hex_de.Thm_GlobalTheory_OrientedHeis_hasDerivAt_heisO
import Theorems.hex_62.hex_d9.Thm_GlobalTheory_OrientedHeis_heisO_zero
import Theorems.hex_86.hex_11.Thm_GlobalTheory_SplitScalar_heisO_zero
import Theorems.hex_89.hex_c2.Thm_GlobalTheory_WeilVacMove_heisO_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open scoped ComplexOrder ENNReal NNReal ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.HeisTaylor
open GlobalTheory.OrientedHeis GlobalTheory.Size
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D}
namespace GlobalTheory.HeisTaylor
theorem _root_.solution (hθ : IsInfFam θ) (hψ : IsStdChar D ψ (-1)) {L : ℝ →+ WO S T} (hL : IsRealDir T S L)
    {ι : Type} {l : Filter ι} [l.NeBot] {h : ι → WO S T → ℂ} (hh : ∀ i, IsThetaFunO ψ S T (h i)) {Λ : WO S T → ℂ}
    (h0 : Filter.Tendsto (fun i => supN (h i)) l (𝓝 0))
    (h1 : Filter.Tendsto (fun i => supN (dLine ψ S T L (h i) - Λ)) l (𝓝 0)) : Λ = 0 := by
  funext p
  have key := hasDerivAt_of_tendstoUniformly (l := l) (f := fun i s => heisO ψ S T (L s) (h i) p) (g := fun _ => 0)
    (f' := fun i s => heisO ψ S T (L s) (dLine ψ S T L (h i)) p) (g' := fun s => heisO ψ S T (L s) Λ p) ?_
    (.of_forall fun i s => hasDerivAt_heisO hθ hψ hL (hh i) p s) (fun s => ?_) 0
  · have := key.unique (hasDerivAt_const _ _)
    rwa [map_zero, GlobalTheory.OrientedHeis.heisO_zero] at this
  · refine EMetric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [h1.eventually (gt_mem_nhds hε)] with i hi s
    rw [edist_comm, edist_eq_enorm_sub]
    refine lt_of_le_of_lt ?_ hi
    rw [← supN_heisO hψ (L s), heisO_sub']
    exact enorm_le_supN _ p
  · refine tendsto_iff_edist_tendsto_0.2
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) fun i => ?_)
    rw [edist_zero_right, ← supN_heisO hψ (L s)]
    exact enorm_le_supN _ p
end GlobalTheory.HeisTaylor
