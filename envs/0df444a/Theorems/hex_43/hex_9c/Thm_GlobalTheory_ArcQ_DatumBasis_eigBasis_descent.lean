-- Prove2me | Theorems.hex_43.hex_9c.Thm_GlobalTheory_ArcQ_DatumBasis_eigBasis_descent
-- name    : GlobalTheory.ArcQ.DatumBasis.eigBasis_descent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:53:20.835554+00:00
-- url     : https://prove2.me/theorems/439ca399-c43c-504e-9896-7ae769163c4b
-- title:
--   Datum Basis: eig Basis descent
-- statement:
--   The Datum Basis construction uses the eig Basis descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ArcDatumArcLieBasis.lean#L129-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ArcDatumArcLieBasis.lean#L129-L165

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_fb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralElemOfIsAlgebraicInt
import Definitions.hex_ed.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CommonEigenvectorsFlatBaseChange
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Definitions.hex_45.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieComb
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_7d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNormalFormArcDatumFramedPointRootOfUnityStatement
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDatumArcLieBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.DatumBasis
open MonoidalCategory CartesianMonoidalCategory MonObj Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.ArcQ.DatumBasis.eigBasis_descent {K S : Type} [Field K] [CommRing S] [Nontrivial S] {io : PowerSeries K →+* S}
    {t : SAB H (Sp (PowerSeries K))} {t' : SAB H (Sp S)} (m : SABMap t' t (spMap io))
    {g : ℕ} {B : Fin g → (epsR (PowerSeries K) ⟶ t.G)} (hB : IsLieBasis B) {M : 𝓞 E → Matrix (Fin g) (Fin g) K}
    (hM : ∀ x i, IsLieComb (fun k => PowerSeries.C (R := K) (M x i k)) B (B i ≫ t.act.act x))
    {n : ℕ} {U : Fin n → Fin g → K} {v : Fin n → (epsR (PowerSeries K) ⟶ t.G)}
    (hU : ∀ k, IsLieComb (fun i => PowerSeries.C (R := K) (U k i)) B (v k)) {q : Fin n → (epsR S ⟶ t'.G)}
    (hq : ∀ k, (q k).left ≫ m.φ = spMap (dualMap io) ≫ (v k).left) (ρ : 𝓞 E → K)
    (he : ∀ k x, (q k ≫ t'.act.act x).left = spMap (epsScaleR (io (PowerSeries.C (R := K) (ρ x)))) ≫ (q k).left)
    (hb : ∀ w : epsR S ⟶ t'.G, IsTangent w →
      (∀ x, (w ≫ t'.act.act x).left = spMap (epsScaleR (io (PowerSeries.C (R := K) (ρ x)))) ≫ w.left) →
      ∃! cf : Fin n → S, IsLieComb cf q w) :
    (∀ k x, (v k ≫ t.act.act x).left = spMap (epsScaleR (PowerSeries.C (R := K) (ρ x))) ≫ (v k).left) ∧
    ∀ w : epsR (PowerSeries K) ⟶ t.G, IsTangent w →
      (∀ x, (w ≫ t.act.act x).left = spMap (epsScaleR (PowerSeries.C (R := K) (ρ x))) ≫ w.left) →
      ∃! cf : Fin n → PowerSeries K, IsLieComb cf v w := by sorry
