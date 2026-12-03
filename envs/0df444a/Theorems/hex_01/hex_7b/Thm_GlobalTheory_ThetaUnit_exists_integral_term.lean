-- Prove2me | Theorems.hex_01.hex_7b.Thm_GlobalTheory_ThetaUnit_exists_integral_term
-- name    : GlobalTheory.ThetaUnit.exists_integral_term
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:02:46.244036+00:00
-- url     : https://prove2.me/theorems/017b485c-4ac2-526e-beb4-d2b9d2f8c3c0
-- title:
--   Theta Unit: exists integral term
-- statement:
--   The Theta Unit construction uses the exists integral term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsExpandsAtOfIntegral.lean#L27-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsExpandsAtOfIntegral.lean#L27-L90

import Mathlib
import Definitions.hex_8a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DvdOfAppEqZero
import Definitions.hex_49.hex_20.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionIntegralSectionIntegralNoetherianLocal
import Definitions.hex_e0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecIsMulOfSval
import Definitions.hex_e6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecBGenerates
import Definitions.hex_35.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSmulMemSpanOfExpandsAt
import Definitions.hex_51.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_StalkMapInjectiveOfFlat
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemNonzeroLocusOfPull
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaUnit
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection

theorem GlobalTheory.ThetaUnit.exists_integral_term (hG : GlobalFnsSt) {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R}
    (D : DegData R I) (E : Fam D.toPre (FractionRing R) 1) (g₀ : D.toPre.SecB 1 0)
    (hg : GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre (FractionRing R) 0) (DegPre.famε 1) (E.s 0) (D.toPre.famφB 0)
      (DegPre.famε 1) g₀ (DegPre.prB D.toPre (FractionRing R)).left 1) (χ : D.toPre.X) (hχ : χ ≠ 0) :
    ∃ a ∈ I, ∃ g g' : D.toPre.SecB 1 χ, SecIsMul D.toPre.P.A.hom a g g' ∧
      GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre (FractionRing R) χ) (DegPre.famε 1) (E.s χ) (D.toPre.famφB χ)
        (DegPre.famε 1) g (DegPre.prB D.toPre (FractionRing R)).left 1 := by sorry
