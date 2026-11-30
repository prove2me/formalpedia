-- Prove2me | solution 1 for GlobalTheory.SpanFrame.nonempty_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:49:16.263704+00:00
-- url     : https://prove2.me/submissions/db36756c-6f2e-4a36-ae6d-09c169afa65f

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_b3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsBasisFSum
import Definitions.hex_53.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCoeffMemSubfield
import Definitions.hex_ff.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_eb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecScalOfIsPullSec
import Definitions.hex_9b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNoCommonZero
import Definitions.hex_c9.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyProjCoordsConvergentCoefficients
import Theorems.hex_ac.hex_fd.Thm_GlobalTheory_SpanFrame_nonempty_coords_of_basis
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_AnArc_exists_basis_FSum
import Theorems.hex_2a.hex_f5.Thm_GlobalTheory_ArcPts_exists_isComb_halfRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SpanFrame
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts GlobalTheory.AmpleSpan
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
namespace GlobalTheory.SpanFrame
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)] (D : Datum H) (l : Level H) (B : Type) [CommRing B] (bb : Base l B) (S : Scheme.{0}) [IsLocallyNoetherian S] (s : S ⟶ Sp B) (o : Obj D l bb s) (A : AnArc (𝓞 E)) (y : Sp ℂ⸨X⸩ ⟶ S) (Φ : GenPts A o.t y) , AnFin A → Φ.Rational → ∀ (N : ℕ) [NeZero N], 4 ≤ N → Nonempty (Coords Φ N) := by
  intro hL _ E _ _ _ H _ D l B _ bb S _ s o A y Φ hA hΦ N _ hN
  obtain ⟨n, α, th, -, hth, hli, -, hsp⟩ := AnArc.exists_basis_FSum _ A hA N
  exact nonempty_coords_of_basis hL o Φ hA hΦ N hN hth hli hsp (exists_isComb_halfRing _ A hA N)
end GlobalTheory.SpanFrame
