-- Prove2me | Theorems.hex_20.hex_cb.Thm_GlobalTheory_ThetaShiftProofs_psi_value_of_witData
-- name    : GlobalTheory.ThetaShiftProofs.psi_value_of_witData
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:30:25.438835+00:00
-- url     : https://prove2.me/theorems/20cbc23e-b1f4-4cf2-8f34-1fba1c1844e7
-- title:
--   Theta Shift Proofs: psi value of wit Data
-- statement:
--   The Theta Shift Proofs construction uses the psi value of wit Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/BeTransSymmOfWitData.lean#L34-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/BeTransSymmOfWitData.lean#L34-L90

import Mathlib
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_eb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_BeTransSymmOfWitData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaShiftProofs
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {c : Coeff l}
  {O : Type} [CommRing O] {β : O →+* c.F} {k : Type} [Field k] {b : O →+* k}

theorem GlobalTheory.ThetaShiftProofs.psi_value_of_witData (a : ArcIn D l β k b)
    (P : Out.DegData (PowerSeries k) (Ideal.span {PowerSeries.X})) [Module (𝓞 E) P.toPre.X]
    (oP : letI := H.starRing; P.toPre.OAct (𝓞 E)) (φ : P.toPre.P.A.left ⟶ a.D₀.P.A.left)
    (he : eSec P.toPre.P.A ≫ φ = spMap (PowerSeries.C (R := k)) ≫ eSec a.D₀.P.A)
    (w : LB.Iso P.toPre.P.L (a.D₀.P.L.pull φ)) (e : a.D₀.X ≃ₗ[𝓞 E] P.toPre.X) (hW : WitData a P oP φ he w e)
    (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing (PowerSeries k)) F] [Algebra (FractionRing k) F]
    (hF : ∀ x, algebraMap (FractionRing k) F (algebraMap k _ x) =
        algebraMap (FractionRing (PowerSeries k)) F (algebraMap (PowerSeries k) _ (PowerSeries.C x)))
    (z : Sp F) (y : a.D₀.X) (χ : P.toPre.X) (hχ : e y = χ) (j : P.toPre.P.L.ι)
    (hj : (P.toPre.c χ).left (cpt (PowerSeries k)) ∈ P.toPre.P.L.U j) :
    ∃ u : (PowerSeries k)ˣ,
      (gm (Out.jFK (R := PowerSeries k) F) z
        (LB.wchart P.toPre.P.L (K := PUnit) (fun _ => Out.ptK (P.toPre.c χ)) (fun _ => j))
        ((P.toPre.psi χ).s (fun _ => j))).val =
      toStk z ((algebraMap (FractionRing (PowerSeries k)) F (algebraMap (PowerSeries k) _ PowerSeries.X)) ^ (a.be y y / 2) *
        algebraMap (FractionRing (PowerSeries k)) F (algebraMap (PowerSeries k) _ u.val)) := by sorry
