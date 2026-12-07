-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Avac.isSchwartz_fourierProjection_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:52:47.049517+00:00
-- url     : https://prove2.me/submissions/5487a087-248c-4b34-804d-4ecec4b36378

import Definitions.hex_4c.hex_de.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_SchwartzOfConstantPolynomialOne
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_c5.hex_85.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilAvacVacCut
import Definitions.hex_1a.hex_74.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilAvacKA
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_84.hex_17.Thm_PositivityTheory_SiegelWeilFormula_KMain_schwartz_polyGauss
import Theorems.hex_d6.hex_16.Thm_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_cw_mul
import Theorems.hex_bb.hex_99.Thm_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_cw_one
import Theorems.hex_d2.hex_0d.Thm_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_form_w
import Theorems.hex_a5.hex_1a.Thm_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_inFrame_mul
import Theorems.hex_51.hex_d5.Thm_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_inFrame_one
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Avac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.KSing.UnitaryGroupBasics (mkGR inFrame_mul inFrame_one cw_mul cw_one form_w)
variable {d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ}
namespace PositivityTheory.SiegelWeilFormula.Avac
theorem _root_.solution : IsSw (fP (1 : PX d.m d.n)) := by
  obtain ⟨φ, hφ⟩ := KMain.schwartz_polyGauss (m := d.m) (n := d.n) (2 * Real.pi) (by positivity) 1
  exact ⟨φ, hφ⟩
end PositivityTheory.SiegelWeilFormula.Avac
