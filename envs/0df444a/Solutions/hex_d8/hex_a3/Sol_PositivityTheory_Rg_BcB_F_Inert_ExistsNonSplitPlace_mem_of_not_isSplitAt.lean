-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Inert.ExistsNonSplitPlace.mem_of_not_isSplitAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:53:14.738747+00:00
-- url     : https://prove2.me/submissions/141eb960-c36a-439e-a8b7-b45221025395

import Definitions.hex_08.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameInert
import Definitions.hex_65.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_LRSplit
import Definitions.hex_27.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDegreeOnePrimeNotSplitsCompletely
import Definitions.hex_f1.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertFrames_InertB
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Inert
open PositivityTheory.Rg.BcB.F.Inert.ExistsNonSplitPlace
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.F.Inert.ExistsNonSplitPlace
theorem _root_.solution {Sec : Set (Pl E)} (hS : IsSection Sec) {w : Pl E} (hw : ¬ IsSplitAt w) :
    w ∈ Sec := by
  obtain ⟨u, ⟨hu, hue⟩, -⟩ := hS w
  by_cases h : u = w
  · exact h ▸ hu
  · exact absurd ⟨u, h, hue⟩ hw
end PositivityTheory.Rg.BcB.F.Inert.ExistsNonSplitPlace
