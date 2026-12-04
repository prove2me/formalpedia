-- Prove2me | solution 1 for GlobalTheory.HolDict.BaseFrame.archM_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:19:45.16566+00:00
-- url     : https://prove2.me/submissions/8fcd67fa-be46-41fe-972e-b5af6ea809ed

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormal
import Definitions.hex_6e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDomainFramesEqGramFramesUnitary
import Definitions.hex_65.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitary
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_53.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneAddSmulMemUnitary
import Definitions.hex_43.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameOfRealizationModels
import Theorems.hex_18.hex_df.Thm_GlobalTheory_HolDict_BaseFrame_archM_mul
import Theorems.hex_2e.hex_ad.Thm_GlobalTheory_Member_Arch_archM_of_one
import Theorems.hex_9f.hex_f1.Thm_GlobalTheory_PointAtPlace_archM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.BaseFrame
open ReciprocityTheory.ChartRestriction.G.FD
variable {D : D7}
namespace GlobalTheory.HolDict.BaseFrame
theorem _root_.solution (V : HSp D) (θ : Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ) (g : GA D V) :
    (archM V θ g).det ≠ 0 := by
  have h := archM_mul V θ g g⁻¹
  rw [mul_inv_cancel, GlobalTheory.Member.Arch.archM_of_one V θ (map_one _)] at h
  have := congrArg Matrix.det h
  rw [det_one, det_mul] at this
  exact left_ne_zero_of_mul_eq_one this.symm
end GlobalTheory.HolDict.BaseFrame
