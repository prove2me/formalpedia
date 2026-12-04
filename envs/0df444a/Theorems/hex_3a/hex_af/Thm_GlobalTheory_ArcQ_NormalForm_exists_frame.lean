-- Prove2me | Theorems.hex_3a.hex_af.Thm_GlobalTheory_ArcQ_NormalForm_exists_frame
-- name    : GlobalTheory.ArcQ.NormalForm.exists_frame
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:47:30.08955+00:00
-- url     : https://prove2.me/theorems/3aafedc5-fe8c-54a1-9d9d-aafec30f23cd
-- title:
--   Normal Form: exists frame
-- statement:
--   The Normal Form construction uses the exists frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsNormalFormArcDatumFramedPointRootOfUnity.lean#L399-L490
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsNormalFormArcDatumFramedPointRootOfUnity.lean#L399-L490

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_7c.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArcTheta
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_fb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTangentOfIsLieImage
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePoint
import Definitions.hex_0a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsTangentModuleUniversalGroupStatement
import Definitions.hex_26.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsOpenImmersionJKPowerSeries
import Definitions.hex_fb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralElemOfIsAlgebraicInt
import Definitions.hex_31.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeExistsUniqueInvertible
import Definitions.hex_ef.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeComposeInvertBaseChangeTriangularStatement
import Definitions.hex_70.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArcStatement
import Definitions.hex_1f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieCombStatement
import Definitions.hex_db.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaGeneratorEqRootOfUnityMulStatement
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNormalFormArcDatumFramedPointRootOfUnity
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.NormalForm
open MonoidalCategory CartesianMonoidalCategory MonObj

theorem GlobalTheory.ArcQ.NormalForm.exists_frame (hL : Out.Laws) (hL2 : Out.Laws2) {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
    {Y : Model Xo c β} (hj : Mono Y.j) {K : Type} [Field K] {b : O →+* K} {a : ArcIn Dw l β K b}
    {χ : Sp (PowerSeries K) ⟶ Y.X} (W : Wit Y a χ)
    (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR K)) (th : a.D₀.P.L.Sec)
    {S : Type} [CommRing S] [IsDomain S] [Algebra c.F S] (f : PowerSeries K →+* S)
    (X : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) S) (hX : ∀ τ, IsUnit (X τ).det) (yF : FrPt Xo c S)
    (z : Sp S ⟶ Xo.XF c) (hz : z ≫ Y.j = spMap f ≫ χ) (hzx : z ≫ pullback.fst _ _ = yF.x)
    (v : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → (epsR (PowerSeries K) ⟶ W.t.G)) (hv : ∀ τ k, LieImg W (e τ k) (v τ k))
    (hvS : ∀ τ i, ∃ vS : Fin (Dw.mult τ) → (Sp (DualNumber S) ⟶ Xo.univ.t.G.left),
      (∀ k, ∃ v'' : Sp (DualNumber S) ⟶ Y.oF.t.G.left,
        v'' ≫ Y.m.φ = spMap (dualMap f) ≫ (v τ k).left ≫ W.m.φ ∧ vS k = v'' ≫ Y.m0.toSABMap.φ) ∧
      IsCombAt yF.x vS (X τ i) (yF.u τ i))
    (θ : LB.Sec W.t.PP.L) (hθ : ThetaOf W th θ) (t : SAB H (Sp S)) (m1 : SABMap t Xo.univ.t yF.x)
    (m2 : SABMap t W.t (spMap f)) (w1 : LB.Iso t.PP.L (Xo.univ.t.PP.L.pull m1.φ))
    (w2 : LB.Iso t.PP.L (W.t.PP.L.pull m2.φ)) (σ' : LB.Sec t.PP.L) (s1 : LB.Sec (Xo.univ.t.PP.L.pull m1.φ))
    (θ2 : LB.Sec (W.t.PP.L.pull m2.φ)) (r1 : RigIso m1 w1) (r2 : RigIso m2 w2) (i1 : IsoMaps w1 σ' s1)
    (i2 : IsoMaps w2 σ' θ2) (ps : PullSec m2.φ θ θ2) (hg : Reads m1 yF.s s1) :
    ∃ (ζ : S) (N : ℕ) (y₀ : FrPt Xo c S), 0 < N ∧ ζ ^ N = 1 ∧ FrChg X ζ y₀ yF ∧
      ((∀ τ k, GtTanR (e τ k)) → IsArcFr W e th f y₀) ∧
      ∃ e₀ : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR K),
        (∀ τ k, GtComb (Pi.single k (1 : K)) (e τ) (e₀ τ k)) ∧ IsArcFr W e₀ th f y₀ := by sorry
