-- Prove2me | Theorems.hex_47.hex_1f.Thm_GlobalTheory_ThetaTranslate_equiv_of_transport
-- name    : GlobalTheory.ThetaTranslate.equiv_of_transport
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:06:04.606701+00:00
-- url     : https://prove2.me/theorems/471feba9-7355-539c-8fd0-ae6be81c0ed6
-- title:
--   Theta Translate: equiv of transport
-- statement:
--   The Theta Translate construction uses the equiv of transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ToFSurjectiveFractionRing.lean#L517-L534
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ToFSurjectiveFractionRing.lean#L517-L534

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
open GlobalTheory GlobalTheory.ThetaTranslate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.ThetaScalar
open ArcTransport
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {c : Coeff l}
  {O : Type} [CommRing O] {β : O →+* c.F} {k : Type} [Field k] {b : O →+* k} {a : ArcIn D l β k b}
  {P : DegData (PowerSeries k) (Ideal.span {PowerSeries.X})} [Module (𝓞 E) P.toPre.X]
  {oP : letI := H.starRing; P.toPre.OAct (𝓞 E)} {φ : P.toPre.P.A.left ⟶ a.D₀.P.A.left}
  {he : eSec P.toPre.P.A ≫ φ = spMap (PowerSeries.C (R := k)) ≫ eSec a.D₀.P.A}
  {w : LB.Iso P.toPre.P.L (a.D₀.P.L.pull φ)} {e : a.D₀.X ≃ₗ[𝓞 E] P.toPre.X} (hW : WitData a P oP φ he w e)
  {F : Type} [Field F] [Algebra (FractionRing (PowerSeries k)) F] [Algebra (FractionRing k) F]
variable [IsAlgClosed F] (hF : ∀ x, algebraMap (FractionRing k) F (algebraMap k _ x) = constF k F x)
include hW hF

theorem GlobalTheory.ThetaTranslate.equiv_of_transport (hG : GlobalFnsSt) {j : ℕ} (hj : 1 ≤ j) {q q' : QkPt a.D₀ F j} {p p' : QkPt P.toPre F j}
    (hy : p.y = e q.y) (hy' : p'.y = e q'.y)
    (h : ∀ z, GenRel w (p.g.s (e z)) (q.g.s z) (toF (R := PowerSeries k) F PowerSeries.X ^ (a.be q.y z / j)))
    (h' : ∀ z, GenRel w (p'.g.s (e z)) (q'.g.s z) (toF (R := PowerSeries k) F PowerSeries.X ^ (a.be q'.y z / j)))
    (hq : QkPt.Equiv a.D₀ F q q') : QkPt.Equiv P.toPre F p p' := by sorry
