-- Prove2me | Theorems.hex_45.hex_bc.Thm_GlobalTheory_LevelUnique_fibre
-- name    : GlobalTheory.LevelUnique.fibre
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:31:34.741528+00:00
-- url     : https://prove2.me/theorems/45bc9151-e238-589b-aec9-e8ad3f6ca234
-- title:
--   Level Unique: fibre
-- statement:
--   The Level Unique construction uses the fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorsionEqOfSameRatios.lean#L138-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorsionEqOfSameRatios.lean#L138-L238

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_ff.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_b5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOfSameRatios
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
open GlobalTheory GlobalTheory.LevelUnique
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
  ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic ReciprocityTheory.ChartRestriction.G.H1.SquareUnits GlobalTheory.ThetaScalar

theorem GlobalTheory.LevelUnique.fibre (hL : Laws) {S : Scheme.{0}} (P : PolAV S) {F : Type} [Field F] [IsAlgClosed F] [CharZero F]
    (y : Sp F ⟶ S) {V : Type} (x : V → (Over.mk y ⟶ P.A)) (k : ℕ) (p p' : Over.mk y ⟶ P.A) (good : V → Prop)
    (s₀ : ArcPts.SecP P.L (pullback.fst P.A.hom y) k) (hk : 1 ≤ k) (hp : p ^ k = 1) (hp' : p' ^ k = 1)
    (dense : ∀ m, 1 ≤ m → ∀ u : ArcPts.SecP P.L (pullback.fst P.A.hom y) m,
      (∀ v j, ⊤ ≤ (x v).left ⁻¹ᵁ P.L.U j → ArcPts.sval u (ArcPts.fib (x v)) j = 0) → ∀ i, u.f i = 0)
    (hs : ∃ i, s₀.f i ≠ 0)
    (hgood : ∀ v j, ⊤ ≤ (x v).left ⁻¹ᵁ P.L.U j → ArcPts.sval s₀ (ArcPts.fib (x v)) j ≠ 0 → good v)
    (ratio : ∀ v, good v → ∀ (t₁ t₂ : ArcPts.SecP P.L (pullback.fst P.A.hom y) k) j j',
      ⊤ ≤ (x v * p).left ⁻¹ᵁ P.L.U j → ⊤ ≤ (x v * p').left ⁻¹ᵁ P.L.U j' →
      ArcPts.sval t₁ (ArcPts.fib (x v * p)) j * ArcPts.sval t₂ (ArcPts.fib (x v * p')) j' =
        ArcPts.sval t₂ (ArcPts.fib (x v * p)) j * ArcPts.sval t₁ (ArcPts.fib (x v * p')) j') : p = p' := by sorry
