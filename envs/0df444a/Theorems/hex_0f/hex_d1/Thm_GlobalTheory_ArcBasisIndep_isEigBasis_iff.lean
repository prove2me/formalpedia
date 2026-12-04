-- Prove2me | Theorems.hex_0f.hex_d1.Thm_GlobalTheory_ArcBasisIndep_isEigBasis_iff
-- name    : GlobalTheory.ArcBasisIndep.isEigBasis_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:35:42.61551+00:00
-- url     : https://prove2.me/theorems/0fd1042e-bab0-5f6e-bcd5-add2ca6190fb
-- title:
--   Arc Basis Indep: is Eig Basis iff
-- statement:
--   The Arc Basis Indep construction uses the is Eig Basis iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ConstantEigenbasisIndependentOfWitness.lean#L368-L407
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ConstantEigenbasisIndependentOfWitness.lean#L368-L407

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_95.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantEigenbasisIndependentOfWitness
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcBasisIndep
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ConstLie GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.TorusModel Formalism.L2.Pj Matrix
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts isLieComb_iff)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {A : Type} [CommRing A]
  [IsDomain A] {b : O →+* A} (hG : GlobalFnsSt) {a : ArcIn Dw l β A b}
variable [IsLocalRing A] [IsNoetherianRing A] {χ : Sp (PowerSeries A) ⟶ Y.X} (W : Wit Y a χ)
include hG

theorem GlobalTheory.ArcBasisIndep.isEigBasis_iff (r : 𝓞 E →+* A) {m : ℕ} {u : Fin m → GtPt a.D₀ (epsR A)}
    {v : Fin m → (epsR (PowerSeries A) ⟶ W.t.G)} (hu : ∀ i, LieImg W (u i) (v i)) :
    IsEigBasis hG r u ↔ (∀ k, IsTangent (v k) ∧ ∀ x : 𝓞 E,
        (v k ≫ W.t.act.act x).left = spMap (epsScaleR (PowerSeries.C (R := A) (r x))) ≫ (v k).left) ∧
      ∀ w, IsTangent w → (∀ x : 𝓞 E,
        (w ≫ W.t.act.act x).left = spMap (epsScaleR (PowerSeries.C (R := A) (r x))) ≫ w.left) →
        ∃! cf : Fin m → PowerSeries A, IsLieComb cf v w := by sorry
