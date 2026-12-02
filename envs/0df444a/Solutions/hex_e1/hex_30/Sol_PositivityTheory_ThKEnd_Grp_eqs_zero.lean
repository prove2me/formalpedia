-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Grp.eqs_zero
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:57:00.706599+00:00
-- url     : https://prove2.me/submissions/9172add3-39b3-4020-95eb-de14da395ff4

import Mathlib
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
import Definitions.hex_13.hex_09.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_KerCocompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open MeasureTheory Matrix
open scoped Pointwise ENNReal
variable {A R n : Type} [CommRing A] [Invertible (2 : A)] [CommRing R] [Algebra A R] [Fintype n] [DecidableEq n]
  {c : R →ₐ[A] R} {J e f : Matrix n n R}

theorem solution {p x : Matrix n n R} : eqs c J e f p x = 0 ↔ xᵀ * J + J * x.map c = 0 ∧ Tri e f x ∧ x * p = 0 := by
  change (xᵀ * J + J * x.map c, x * e, e * (x * f) - x * f,
      f * x - x, x * p) = (0, 0, 0, 0, 0) ↔
    xᵀ * J + J * x.map c = 0 ∧ Tri e f x ∧ x * p = 0
  simp only [Prod.mk.injEq, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, ⟨h2, h3, h4⟩, h5⟩
  · rintro ⟨h1, htri, h5⟩
    exact ⟨h1, htri.h1, htri.h2, htri.h3, h5⟩
