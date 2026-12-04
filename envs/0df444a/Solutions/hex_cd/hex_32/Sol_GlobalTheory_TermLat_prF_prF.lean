-- Prove2me | solution 1 for GlobalTheory.TermLat.prF_prF
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T20:10:48.764875+00:00
-- url     : https://prove2.me/submissions/b7aa8724-b296-41a6-bcc4-95dd9c720f50

import Mathlib
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_76.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermLatticeOverInnerDatumFgSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)
theorem solution (v : V) : Fr.prF (Fr.prF v) = Fr.prF v := by
  have h1 : ∀ b, H.h (Fr.prF v) (Fr.es b) = 0 := by
    intro b
    simp [FrameD.prF, h_sub, h_sum, h_smul, h_e_es, Fr.h_ss]
  conv_lhs => rw [FrameD.prF]
  simp [h1, prF_e]
