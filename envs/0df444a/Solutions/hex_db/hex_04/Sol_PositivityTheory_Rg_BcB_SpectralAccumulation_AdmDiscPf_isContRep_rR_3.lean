-- Prove2me | solution 3 for PositivityTheory.Rg.BcB.SpectralAccumulation.AdmDiscPf.isContRep_rR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:58:53.624677+00:00
-- url     : https://prove2.me/submissions/fec3d5fe-8e39-4125-b6ee-dd97020e8d22

import Mathlib
import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_31.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrAdm
import Definitions.hex_8e.hex_d4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_ContinuousAdmissibleReps_AdmissibleDiscreteSpaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.LevelTypeProj PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.AdmDiscPf
variable {E : Type} [Field E] {n : ℕ}
theorem solution (U : Submodule ℂ (Kinf E n → ℂ)) (hU : ∀ u ∈ U, ∀ k, (fun x => u (x * k)) ∈ U)
    (hc : ∀ u ∈ U, Continuous u) [FiniteDimensional ℂ U] : GlobalTheory.Published.AutFin.IsContRep (rR U hU) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold GlobalTheory.Published.AutFin.IsContRep; first | fun_prop | continuity | measurability | simp_all | aesop)
