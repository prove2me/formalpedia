-- Prove2me | Theorems.hex_25.hex_33.Thm_GlobalTheory_ThetaUnit_exists_theta
-- name    : GlobalTheory.ThetaUnit.exists_theta
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T07:50:06.582479+00:00
-- url     : https://prove2.me/theorems/2533a6e5-0053-5b57-a568-9929f9f49b80
-- title:
--   Theta Unit: exists theta
-- statement:
--   The Theta Unit construction uses the exists theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsExpandsAtOfIntegral.lean#L320-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsExpandsAtOfIntegral.lean#L320-L371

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
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]

theorem GlobalTheory.ThetaUnit.exists_theta (hG : GlobalFnsSt) (hS : SecBaseChangeSt) [IsNoetherianRing R] (hI : I ≤ maximalIdeal R)
    (U : Unif I D A G) [GeometricallyConnected G.hom] (th : D.toPre.SecB 1 0)
    (hth : ∃ x, D.toPre.P.A.hom x = closedPoint R ∧ x ∈ nonzeroLocus th) :
    ∃ (σ : H0 U.LG.L 1) (fam : ∀ α, D.toPre.SecB 1 α), fam 0 = th ∧ (∀ n, U.toUnifPre.ExpandsAt n 1 σ fam) ∧
      (∀ α, α ≠ 0 → ∃ a ∈ I, ∃ g : D.toPre.SecB 1 α, SecIsMul D.toPre.P.A.hom a (fam α) g) ∧
      (∀ (σ' : H0 U.LG.L 1) (fam' : ∀ α, D.toPre.SecB 1 α), fam' 0 = th →
        (∀ n, U.toUnifPre.ExpandsAt n 1 σ' fam') → σ' = σ) ∧
      (∀ s : H0 U.LG.L 1, ∃! b : R, SecIsMul G.hom b s σ) ∧
      ∀ (s : H0 U.LG.L 1) (b : R), SecIsMul G.hom b s σ → (IsUnit b ↔ NonzeroOnSpecial U s) ∧
        (IsUnit b ↔ ∃ g, G.hom g = closedPoint R ∧ g ∈ nonzeroLocus s) := by sorry
