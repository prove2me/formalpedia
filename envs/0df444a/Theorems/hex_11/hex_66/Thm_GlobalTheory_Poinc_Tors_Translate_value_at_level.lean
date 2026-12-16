-- Prove2me | Theorems.hex_11.hex_66.Thm_GlobalTheory_Poinc_Tors_Translate_value_at_level
-- name    : GlobalTheory.Poinc.Tors.Translate.value_at_level
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:03:55.423226+00:00
-- url     : https://prove2.me/theorems/11664ea9-a098-5c91-9aca-ad0f4d91bba2
-- title:
--   Translate: value at level
-- statement:
--   The Translate construction uses the value at level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionTranslateLiesOverProductTorsionFra.lean#L115-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionTranslateLiesOverProductTorsionFra.lean#L115-L144

import Mathlib
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_7a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TxFrameTranslate
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumFCalculus
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBaseOfCompleteNormalLocalCharZero
import Definitions.hex_73.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QkToAkULevelField
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionTranslateLiesOverProductTorsionFra
import Theorems.hex_95.hex_2e.Thm_GlobalTheory_Ex_CoordSeries_value_at_level
import Theorems.hex_73.hex_6f.Thm_GlobalTheory_Poinc_Tors_ValPair_value_at_level
import Theorems.hex_43.hex_7f.Thm_GlobalTheory_UT_EvalLevel_value_at_level
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Tors GlobalTheory.Poinc.Tors.Translate
open GlobalTheory.UT.CoefBasic GlobalTheory.AdicSum GlobalTheory.Poinc.Tors.AnyField GlobalTheory.Poinc.Tors.ValPair
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
variable {F : Type} [Field F] [Algebra (FractionRing R) F]

theorem GlobalTheory.Poinc.Tors.Translate.value_at_level (hB : AdmBase R I) (hG : IsSemiAbelian G) (U : Unif I D A G) {w₀ : W0 U.toUnifPre} (hw₀ : w₀.IsGen)
    {g₁ g₂ : GtPtF D.toPre F} {w₁ : Frm D.toPre F 1 g₁.b} (hw₁ : w₁.IsGen) {x₁ x₂ : TFK (R := R) F ⟶ A.A} {e₁ : FrAt x₁}
    (he₁ : e₁.IsGen) (H : LiesOver U.toUnifPre w₀ g₁ w₁ x₁ e₁) {N : ℕ} (hN1 : 1 ≤ N) (q : QkPt D.toPre F N)
    (x : TFK (R := R) F ⟶ A.A) (hx : QkToAkU U.toUnifPre F N q x) (hadd : g₁.IsAdd q.g g₂) (hx₂ : x₂ = x₁ * x)
    (e : FrAt x₂) (he : e.IsGen) (w : Frm D.toPre F N g₂.b) (hw : w.IsGen) :
    ∃ κ : F, κ ≠ 0 ∧ ∀ (t : SecA A F N) s (c : F), U.ExpandsF F N w₀ t s → ValAt t x₂ e c →
      SumF I F (coef s g₂ w) (κ * c) := by sorry
