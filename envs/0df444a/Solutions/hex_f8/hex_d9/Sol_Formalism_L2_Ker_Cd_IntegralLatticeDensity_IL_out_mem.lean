-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.IntegralLatticeDensity.IL.out_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T05:41:12.68648+00:00
-- url     : https://prove2.me/submissions/26d4e065-c76f-47f7-a8b2-de1f3c121600

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_81.hex_c2.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IopIso
import Definitions.hex_f7.hex_56.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DetIdealsKernelNormOne
import Definitions.hex_9f.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IopNorm
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_f2.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_independent_of_bounds
import Theorems.hex_91.hex_96.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_42.hex_9c.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.IntegralLatticeDensity Formalism.L2.Ker.Cd.IntegralLatticeDensity.IL
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity hiding CMConjEmb CMTransitive DedekindFactor LinkChi LinkPer LinkThIndep LinkThU LinkThUFam ThetaNormIndependent theta_norm_independent_of_bounds th22U theta_norm_unitary_invariant_of_bounds
open NumberField Formalism.BasicNotions MeasureTheory
open Formalism.L2.Ker.Cd.TaylorLogMetric
open Formalism.MainNotions.TaylorLogMetric hiding admitted AdmittedStatements AllSplit CoefIn DataIn DualB EqAt EqAway FamE Hf IdE InProd Iop IsChi IsComb IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice IsFrobC IsIdem JetsInt La LocBasis LocBasisW Mono N1 NNBasis OrthoBasisW Orthonormal Pos Qd QdB Stmt TVar TVarB Th ThSp Tor TorsPrime U VC Wop XiF YYl adm1 al atLog chK chg chgB coordV der detId logDerivativeAtOne ellT embT embV eq22 fF fnConj hYY hh homL int22 jet kap lamOf letterOf liftY logOmVal meanLogNormSq meanLogOm mmM mom22 LargerSupportMomentCondition mono normSq pSer pairN per22 posEmb posG aux₃ pull qH sE sgm str22 tauEmb tauSg taylor th22 tor0 torConj vec22 vecN wPh zB
open scoped Pointwise ENNReal Function
variable {D : Car} {N N' : ℕ}
namespace Formalism.L2.Ker.Cd.IntegralLatticeDensity.IL
theorem _root_.solution (M La : AddSubgroup (VC D N N')) (g : La) :
    (((g + Quotient.out (QuotientAddGroup.mk (-g) : La ⧸ M.addSubgroupOf La) : La)) : VC D N N') ∈ M := by
  have h : (QuotientAddGroup.mk (-g) : La ⧸ M.addSubgroupOf La) =
      QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk (-g) : La ⧸ M.addSubgroupOf La)) :=
    (Quotient.out_eq _).symm
  rw [QuotientAddGroup.eq, neg_neg] at h
  exact AddSubgroup.mem_addSubgroupOf.mp h
end Formalism.L2.Ker.Cd.IntegralLatticeDensity.IL
