-- Prove2me | Theorems.hex_30.hex_da.Thm_GlobalTheory_values_at_translate
-- name    : GlobalTheory.values_at_translate
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:43:08.947852+00:00
-- url     : https://prove2.me/theorems/30daffc8-c9ba-5ca7-bf11-a955c7ea814b
-- title:
--   Global Theory: values at translate
-- statement:
--   The Global Theory construction uses the values at translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ToFSurjectiveFractionRing.lean#L545-L570
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ToFSurjectiveFractionRing.lean#L545-L570

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.ThetaScalar GlobalTheory.ThetaTranslate

theorem GlobalTheory.values_at_translate (hG : GlobalFnsSt) (hK : KerPowSt) {R : Type} [CommRing R] [IsDomain R] {I : Ideal R}
    {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))}
    [GrpObj G] [IsCommMonObj G] (U : Unif I D A G) (F : Type) [Field F] [Algebra (FractionRing R) F] {k : ℕ}
    (hk : 1 ≤ k) (p : QkPt D.toPre F k) (x : TFK (R := R) F ⟶ A.A) (hx : QkToAkU U.toUnifPre F k p x)
    (w : LB.Iso (A.L.pull U.gen.hom.left) (U.LG.L.pull (pullback.fst G.hom (jK R)))) (hw : w.IsGen)
    (v : LB.Gen (LB.LinComb D.toPre.P.L (DegPre.lineφ D.toPre F p.g.b) (DegPre.lineε k))) (hv : v.IsGen) :
    (∀ t, ∃ s s' t', U.toUnifPre.ExpandsF F k w t s ∧ PhiRel D.toPre F k p v s s' ∧
      U.toUnifPre.ExpandsF F k w t' s') ∧
    (∃ θ : ThetaGrp A.A A.L (k : ℤ) (TFK (R := R) F), θ.pt = x ∧ ∀ t t' s s', U.toUnifPre.ExpandsF F k w t s →
      U.toUnifPre.ExpandsF F k w t' s' → (PhiRel D.toPre F k p v s s' ↔ IsActOf A.A A.L (k : ℤ) θ t t')) ∧
    ∀ (t₁ t₂ t₁' t₂' : LB.Sec (LPow A.A A.L (k : ℤ) (TFK (R := R) F))) (s₁ s₂ s₁' s₂' : Fam D.toPre F k),
      U.toUnifPre.ExpandsF F k w t₁ s₁ → U.toUnifPre.ExpandsF F k w t₂ s₂ →
      PhiRel D.toPre F k p v s₁ s₁' → PhiRel D.toPre F k p v s₂ s₂' →
      U.toUnifPre.ExpandsF F k w t₁' s₁' → U.toUnifPre.ExpandsF F k w t₂' s₂' →
      ∀ (z : TFK (R := R) F ⟶ A.A) (a b : Fin 1 → A.L.ι),
        ⊤ ≤ (ptSecT A.A (z * x)).left ⁻¹ᵁ (LPow A.A A.L (k : ℤ) (TFK (R := R) F)).U a →
        ⊤ ≤ (ptSecT A.A z).left ⁻¹ᵁ (LPow A.A A.L (k : ℤ) (TFK (R := R) F)).U b →
        valF (F := F) (ptSecT A.A (z * x)).left _ (t₁.f a) * valF (F := F) (ptSecT A.A z).left _ (t₂'.f b) =
          valF (F := F) (ptSecT A.A (z * x)).left _ (t₂.f a) * valF (F := F) (ptSecT A.A z).left _ (t₁'.f b) := by sorry
