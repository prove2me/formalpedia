-- Prove2me | solution 2 for GlobalTheory.T.period_coordinates_frame_rational_isometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T23:25:09.665378+00:00
-- url     : https://prove2.me/submissions/b511cd29-b27b-4b80-9f13-cc2730bfe155

import Mathlib
import Definitions.hex_44.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCoordinatesFrameRationalIsometry
import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_18.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCoordinatesFrameRationalIsometryStatement
import Theorems.hex_8a.hex_f3.Thm_GlobalTheory_GeoLevel_perFr_lact_of_isMatch


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.GeoLevel GlobalTheory.LevelCusp GlobalTheory.FrameUnif
open GlobalTheory.Dict (castFr)
open GlobalTheory.FrameNorm (IsUnitFr)
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X X' : Data E r) (a : GL (Fin r) E) (h : IsMatch X X' a) (x : Frame X.Ψ r) (v : Fin r → E) (τ : E →+* ℂ) (i : ℕ), Formalism.L2.PjFree.perFr X' (lact a (castFr h.psi x)) ((a : Matrix (Fin r) (Fin r) E) *ᵥ v) τ i = Formalism.L2.PjFree.perFr X x v τ i := by
  first | exact @GlobalTheory.GeoLevel.perFr_lact_of_isMatch | exact GlobalTheory.GeoLevel.perFr_lact_of_isMatch | (intros; apply GlobalTheory.GeoLevel.perFr_lact_of_isMatch <;> assumption)
end _root_.GlobalTheory.T
