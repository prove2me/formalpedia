-- Prove2me | solution 1 for GlobalTheory.ThetaRank.thetaAll_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:31:50.79013+00:00
-- url     : https://prove2.me/submissions/735679e2-299a-46d6-9b45-f8733dcf9b0e

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ThetaSeriesDatumMemLevelTypeForms
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexRationalTmulCoord
import Theorems.hex_81.hex_ba.Thm_GlobalTheory_ThetaRank_ClassDat_thetaReps_eq_thetaAll

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaRank
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
namespace GlobalTheory.ThetaRank
theorem _root_.solution (E : ExpDat Y) (i : X.Tw) (j : ℕ) (b : Bool) (k : ℕ) (C : ClassAt Y i j b k ∅ 1)
    (hR : SeriesRational Y E i j b k C) (h1 : C.SeriesLaw) (h2 : C.LatticeLaw) :
    C.thetaAll ≤ (ThJ Y E i j b).baseChange (X.Ok i k) := by
  rw [← C.thetaReps_eq_thetaAll h1 h2]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨h, hh, P, hP, rfl⟩
  exact hR h hh P hP
end GlobalTheory.ThetaRank
