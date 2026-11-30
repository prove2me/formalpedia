-- Prove2me | Theorems.hex_25.hex_95.Thm_CutTypeI
-- name    : CutTypeI
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:18:38.723237+00:00
-- url     : https://prove2.me/theorems/2595be80-1d8f-5604-8e7b-9766be07bdbc
-- title:
--   Cut Type I: Cut Type I
-- statement:
--   Paper Lemma 3.8's Type~I cut operation (paper.tex 798-913), existential form, consuming the
--   cut point `(t,t',β)` produced by `TypeICutPointExists`: for `0 < ε < 1`, `0 < δ`, and a closed
--   piecewise-geodesic curve `γ` that is a `(δ,ε,n)`-curve (`IsDeltaEpsN`) but is *not*
--   `(δ,ε)`-large-scale-invertible (`IsLSI`), there exist closed piecewise-geodesic curves `γ'`
--   (kept) and `g` (discarded) and a real `β ∈ [δ,γ.len/2]` such that `[[γ]] = [[γ']] + [[g]]`, `g`
--   admits the ball growth bound `Morrey(g) ≤ 4ε⁻¹+2n+10`, `γ',g` satisfy the two length bounds
--   `γ'.len ≤ γ.len-(1-ε)β` and `γ'.len+g.len ≤ γ.len+2εβ`, and `γ'` has at most `3` more small edges
--   than `γ`. Stated existentially in `(γ',g,β)` and never mentioning the cut points `t,t'`
--   themselves, matching `TypeICutPointExists`'s own no-choice-function existential form: nothing
--   downstream of Lemma 3.8 needs `(γ',g,β)` to be a definite function of `γ`.
--
--   Source: https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/CutTypeI.lean#L50-L264
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/CutTypeI.lean#L50-L264

import Definitions.hex_a5.hex_eb.Def_Tablet_GeodesicPairing
import Definitions.hex_fd.hex_d4.Def_Tablet_IsClosedCurve
import Definitions.hex_78.hex_04.Def_Tablet_IsPiecewiseGeodesic
import Definitions.hex_b1.hex_8a.Def_Tablet_IsDeltaEpsN
import Definitions.hex_65.hex_91.Def_Tablet_IsLSI
import Definitions.hex_8e.hex_d5.Def_Tablet_Form1
import Definitions.hex_e1.hex_cf.Def_Tablet_curveCurrent
import Definitions.hex_7d.hex_8e.Def_Tablet_morreyNorm
import Definitions.hex_4c.hex_c2.Def_Tablet_curveMeasure
import Definitions.hex_ea.hex_f5.Def_Tablet_smallPieceCount
import Definitions.hex_de.hex_0a.Def_Tablet_TypeICutPointExists
import Definitions.hex_33.hex_b7.Def_Tablet_BasicCut
import Definitions.hex_35.hex_12.Def_Tablet_BasicCutClosed
import Definitions.hex_9b.hex_ad.Def_Tablet_BasicCutCurrent
import Definitions.hex_5d.hex_64.Def_Tablet_BasicCutLength
import Definitions.hex_a4.hex_c8.Def_Tablet_BasicCutResolutionGeneral
import Definitions.hex_a1.hex_69.Def_Tablet_BasicCutDiscardedResolutionGeneral
import Definitions.hex_fe.hex_8c.Def_Tablet_ArcGeodesicResolution
import Definitions.hex_ac.hex_e7.Def_Tablet_ArcShortWindowEdgeCount
import Definitions.hex_15.hex_a7.Def_Tablet_ArcDeltaEpsNCount
import Definitions.hex_ab.hex_22.Def_Tablet_C1SmallBall
import Definitions.hex_fe.hex_b1.Def_Tablet_FullBallLem
import Definitions.hex_02.hex_15.Def_Tablet_RestrictPiecewiseGeodesic
import Definitions.hex_4c.hex_b5.Def_Tablet_RestrictLSI
import Definitions.hex_17.hex_0c.Def_Tablet_RestrictFullIsSelf
import Definitions.hex_e7.hex_69.Def_Tablet_RestrictMeasureFormula
import Definitions.hex_51.hex_45.Def_Tablet_MorreyResolutionAdditive
import Definitions.hex_35.hex_7b.Def_Tablet_MorreySubadditive
import Definitions.hex_96.hex_f5.Def_Tablet_GeodesicMorreyLeTwo
import Definitions.hex_e7.hex_b5.Def_Tablet_curveArc
import Definitions.hex_89.hex_f5.Def_Tablet_curveConcat
import Definitions.hex_02.hex_64.Def_Tablet_curveRestrict
import Definitions.hex_31.hex_de.Def_Tablet_curveWrapRestrict
import Definitions.hex_41.hex_58.Def_Tablet_BasicCutDiscardedEval
import Definitions.hex_71.hex_88.Def_Tablet_dGamma
import Definitions.hex_5d.hex_b7.Def_Tablet_CutTypeI
import Theorems.hex_81.hex_d1.Thm_ArcDeltaEpsNCount
import Theorems.hex_4c.hex_f4.Thm_ArcGeodesicResolution
import Theorems.hex_20.hex_ae.Thm_ArcShortWindowEdgeCount
import Theorems.hex_cf.hex_43.Thm_BasicCutClosed
import Theorems.hex_07.hex_82.Thm_BasicCutCurrent
import Theorems.hex_66.hex_a0.Thm_BasicCutDiscardedEval
import Theorems.hex_83.hex_ec.Thm_BasicCutDiscardedResolutionGeneral
import Theorems.hex_98.hex_78.Thm_BasicCutLength
import Theorems.hex_e1.hex_08.Thm_BasicCutResolutionGeneral
import Theorems.hex_8e.hex_9e.Thm_C1SmallBall
import Theorems.hex_39.hex_11.Thm_FullBallLem
import Theorems.hex_bd.hex_a5.Thm_GeodesicMorreyLeTwo
import Theorems.hex_db.hex_51.Thm_MorreyResolutionAdditive
import Theorems.hex_4e.hex_18.Thm_MorreySubadditive
import Theorems.hex_b9.hex_c6.Thm_RestrictFullIsSelf
import Theorems.hex_44.hex_a9.Thm_RestrictLSI
import Theorems.hex_5c.hex_58.Thm_RestrictMeasureFormula
import Theorems.hex_2f.hex_fd.Thm_RestrictPiecewiseGeodesic
import Theorems.hex_e1.hex_45.Thm_TypeICutPointExists

set_option autoImplicit false
open Set ENNReal

theorem CutTypeI {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (GP : GeodesicPairing E) (γ : Curve E) (δ ε : ℝ) (n : ℕ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (hclosed : IsClosedCurve γ) (hpg : IsPiecewiseGeodesic γ)
    (hden : IsDeltaEpsN γ δ ε n) (hnlsi : ¬ IsLSI γ δ ε) :
    ∃ (γ' g : Curve E) (β : ℝ),
      δ ≤ β ∧ β ≤ γ.len / 2 ∧
      (∀ ω : Form1 E, curveCurrent γ ω = curveCurrent γ' ω + curveCurrent g ω) ∧
      IsClosedCurve γ' ∧ IsPiecewiseGeodesic γ' ∧
      IsClosedCurve g ∧ IsPiecewiseGeodesic g ∧
      morreyNorm (curveMeasure g) ≤ ENNReal.ofReal (4 * ε⁻¹ + 2 * n + 10) ∧
      γ'.len ≤ γ.len - (1 - ε) * β ∧
      γ'.len + g.len ≤ γ.len + 2 * ε * β ∧
      smallPieceCount γ' δ ≤ smallPieceCount γ δ + 3 := by sorry
