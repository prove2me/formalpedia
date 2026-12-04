-- Prove2me | Theorems.hex_20.hex_44.Thm_GlobalTheory_ConstThetaSections_valR_smul_pullB
-- name    : GlobalTheory.ConstThetaSections.valR_smul_pullB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:15:14.776105+00:00
-- url     : https://prove2.me/theorems/2044ec15-277c-5669-9ec1-1964f76b4b83
-- title:
--   Const Theta Sections: val R smul pull B
-- statement:
--   The Const Theta Sections construction uses the val R smul pull B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/SecValFeTranslate.lean#L143-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/SecValFeTranslate.lean#L143-L171

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_05.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValFeTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.ConstThetaSections
open ConstFam FieldBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {c : Coeff l}
  {O : Type} [CommRing O] {β : O →+* c.F} {k : Type} [Field k] {b : O →+* k} {a : ArcIn D l β k b}
  {P : Out.DegData (PowerSeries k) (Ideal.span {PowerSeries.X})} [Module (𝓞 E) P.toPre.X]
  {oP : letI := H.starRing; P.toPre.OAct (𝓞 E)} {φ : P.toPre.P.A.left ⟶ a.D₀.P.A.left}
  {he : eSec P.toPre.P.A ≫ φ = spMap (PowerSeries.C (R := k)) ≫ eSec a.D₀.P.A}
  {w : LB.Iso P.toPre.P.L (a.D₀.P.L.pull φ)} {e : a.D₀.X ≃ₗ[𝓞 E] P.toPre.X} (hW : WitData a P oP φ he w e)

theorem GlobalTheory.ConstThetaSections.valR_smul_pullB (j : ℕ) (α : a.D₀.X) (s : SecBMod a.D₀ j α) (r : PowerSeries k) (Z : Type) [CommRing Z]
    [IsLocalRing Z] (p : Sp Z ⟶ P.toPre.P.A.left) (κ : PowerSeries k →+* Z) (jf : Fin 4 → P.toPre.P.L.ι)
    (j₀ : Fin 4 → a.D₀.P.L.ι) (hp : p ≫ P.toPre.P.A.hom = spMap κ)
    (hi : ∀ i, ⊤ ≤ (p ≫ P.toPre.famφB (e α) i) ⁻¹ᵁ (LB.div (a.D₀.P.L.pull φ) P.toPre.P.L).U (fun _ => j₀ i, jf i)) :
    ∃ u : Fin 4 → Zˣ, (∀ i, (u i : Z) = valR (p ≫ P.toPre.famφB (e α) i) _ (w.s (fun _ => j₀ i, jf i)).val) ∧
      (∏ i, u i ^ Out.DegPre.famε j i : Zˣ) * valR p (LB.wchart P.toPre.P.L (P.toPre.famφB (e α)) jf)
        (LB.Sec.f (r • pullB hW j α s : SecBMod P.toPre j (e α)) jf) =
      κ r * valR (p ≫ φ) (LB.wchart a.D₀.P.L (a.D₀.famφB α) j₀) (LB.Sec.f s j₀) := by sorry
