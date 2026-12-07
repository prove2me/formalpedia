-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.KSing.UnitaryGroupBasics.cA_inclR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:52:48.953691+00:00
-- url     : https://prove2.me/submissions/89a977fb-4eda-497b-af57-f53bf4ca79a7

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_90.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_CompFinFinOne
import Definitions.hex_8c.hex_4a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_DZTranspose
import Definitions.hex_f5.hex_d8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SingularHermitian_MatrixEqFrameConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KSing
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
set_option linter.unusedSectionVars false
open PositivityTheory.SiegelWeilFormula.KSing.UnitaryGroupBasics
theorem solution (e : E) : cA σ (inclR (F := F) (AF F) e) = inclR (F := F) (AF F) (σ e) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
