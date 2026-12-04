-- Prove2me | solution 1 for GlobalTheory.HolDict.TransvGroup.nilM_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:14:22.379161+00:00
-- url     : https://prove2.me/submissions/2f4b6440-dfd1-4205-94f8-5e774d52fccf

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
import Definitions.hex_d3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealPointUnitaryWithComponents
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_0b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicTransvectionSubgroupEqAdelesClosed
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.TransvGroup
open GlobalTheory.FockCompare
variable {D : D7}
namespace GlobalTheory.HolDict.TransvGroup
theorem _root_.solution {V : HSp D} {ξ : Fin V.rank → D.host.E} (h : IsoVec V ξ) : ∃ i j, nilM V ξ i j ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h.1
  have h1 : (fun i => (D.sp.cm.sig : D.host.E →+* D.host.E) (ξ i)) ᵥ* V.gram ≠ 0 := by
    intro h0
    have := congrFun (Matrix.eq_zero_of_vecMul_eq_zero (Formalism.L2.Theta.gram_det_ne V) h0) i
    exact hi ((map_eq_zero (D.sp.cm.sig : D.host.E →+* D.host.E)).1 this)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h1
  exact ⟨i, j, mul_ne_zero hi hj⟩
end GlobalTheory.HolDict.TransvGroup
