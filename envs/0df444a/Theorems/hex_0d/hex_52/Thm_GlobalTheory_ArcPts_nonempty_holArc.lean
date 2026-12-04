-- Prove2me | Theorems.hex_0d.hex_52.Thm_GlobalTheory_ArcPts_nonempty_holArc
-- name    : GlobalTheory.ArcPts.nonempty_holArc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:18:44.60996+00:00
-- url     : https://prove2.me/theorems/0d52d4a2-ce3f-58f6-a5e4-09c9827f1057
-- title:
--   Arc Pts: nonempty hol Arc
-- statement:
--   The Arc Pts construction uses the nonempty hol Arc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsHolToCompClm.lean#L27-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsHolToCompClm.lean#L27-L110

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_67.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExponentialFamilyDerivSumsAtPeriodStatement
import Definitions.hex_f5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MemThetaShiftZero
import Definitions.hex_54.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AnalyticDictionaryExpAdditiveSurjectiveLinear
import Definitions.hex_22.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AnalyticDictionaryExpHolomorphicOverUnif
import Definitions.hex_bf.hex_33.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AnalyticDictionaryExpKernelIotaTorusPoints
import Definitions.hex_77.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsLatticeVectorRepAndShiftStatement
import Definitions.hex_5c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqSpMapOfInjective
import Definitions.hex_be.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtAnOrthKerIff
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLevelOneSectionEqKappaThetaStatement
import Definitions.hex_43.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHolToCompClm
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.ArcPts

theorem GlobalTheory.ArcPts.nonempty_holArc : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)] (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (bF : c.F →+* ℂ) (a : ArcIn D l β ℂ (bF.comp β)) (χ : Sp ℂ⟦X⟧ ⟶ Y.X) (W : ArcWit Y a (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := ℂ)) PowerSeries.X χ) (Λ : GtAn a) (C : Chain W Λ) (Γ : Germs) (Ψ : SpecPts C.Φ Γ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Fu : FamilyUnif Xo (bF.comp (IntermediateField.inclusion c.le).toRingHom) ty) (laA laM : D.La → Λ.A.La) (K : Cmp Fu Λ.A Ψ.yw Ψ.pi laA laM), C.Φ.Rational → (∀ v, Λ.Rep l.A (a.etaA v) (laA v)) → (∀ v, Λ.Rep l.M (a.eta v) (laM v)) → ∀ lin cst (T₁ : ℝ), (∀ w : ℂ, T₁ < w.im → IsFibAt Λ.A Xo.univ.t lin cst w (Ψ.yw w) (Ψ.pi w) (Ψ.fr w)) → Nonempty (HolArc Y bF a χ W Fu) := by sorry
