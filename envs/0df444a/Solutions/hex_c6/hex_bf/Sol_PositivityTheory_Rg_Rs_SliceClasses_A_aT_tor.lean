-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.SliceClasses.A_aT_tor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:45:51.926662+00:00
-- url     : https://prove2.me/submissions/866b119e-d272-4f7d-b145-993e64aa3c9a

import Definitions.hex_c4.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_TwistedSlicesSquareIntegrable
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliConstantTermVanishing
import Definitions.hex_93.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceA
import Theorems.hex_f2.hex_97.Thm_PositivityTheory_Rg_Rs_JDict_aT_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin Matrix
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.Reduction
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.SliceClasses
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
set_option linter.unusedSectionVars false
namespace PositivityTheory.Rg.Rs.SliceClasses
theorem _root_.solution (N r : ℕ) (t : ℝ) : aT E N r t = An.tor E fun i : Fin N => if (i : ℕ) < r then t else 0 :=
  JDict.aT_eq N r t
end PositivityTheory.Rg.Rs.SliceClasses
