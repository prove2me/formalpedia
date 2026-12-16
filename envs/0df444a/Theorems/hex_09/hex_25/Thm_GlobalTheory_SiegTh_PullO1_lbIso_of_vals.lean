-- Prove2me | Theorems.hex_09.hex_25.Thm_GlobalTheory_SiegTh_PullO1_lbIso_of_vals
-- name    : GlobalTheory.SiegTh.PullO1.lbIso_of_vals
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:42:04.680615+00:00
-- url     : https://prove2.me/theorems/0925f9bf-98f5-54b1-a484-b4d4b88a46a1
-- title:
--   Pull O1: lb Iso of vals
-- statement:
--   The Pull O1 construction uses the lb Iso of vals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullO1SectionCoordinatesPower.lean#L120-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullO1SectionCoordinatesPower.lean#L120-L159

import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullO1SectionCoordinatesPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Points GlobalTheory.ZM
open GlobalTheory GlobalTheory.SiegTh GlobalTheory.SiegTh.PullO1
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]

theorem GlobalTheory.SiegTh.PullO1.lbIso_of_vals (M : RatModel o Ω) {L A : LB M.Z} (cL : L.ι → Ω) (cA : A.ι → Ω)
    (hL0 : ∀ q, (L.U q : Set M.Z).Nonempty → cL q ≠ 0) (hA0 : ∀ p, (A.U p : Set M.Z).Nonempty → cA p ≠ 0)
    (hLg : ∀ q q', ((L.U q ⊓ L.U q' : M.Z.Opens) : Set M.Z).Nonempty →
      valF M.pt _ (L.g q q' : Γ(M.Z, L.U q ⊓ L.U q')) * cL q' = cL q)
    (hAg : ∀ p p', ((A.U p ⊓ A.U p' : M.Z.Opens) : Set M.Z).Nonempty →
      valF M.pt _ (A.g p p' : Γ(M.Z, A.U p ⊓ A.U p')) * cA p' = cA p)
    (hloc : ∀ p q z, z ∈ A.U p → z ∈ L.U q → cA p / cL q ∈ M.O z ∧ cL q / cA p ∈ M.O z) :
    LBIso L A := by sorry
