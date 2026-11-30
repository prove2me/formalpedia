-- Prove2me | Theorems.hex_28.hex_69.Thm_GlobalTheory_SectionBaseChange_generates_and_baseChange
-- name    : GlobalTheory.SectionBaseChange.generates_and_baseChange
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:37:16.200167+00:00
-- url     : https://prove2.me/theorems/2869d2d9-7cd5-5e89-ab4b-9bbdfb160564
-- title:
--   Section Base Change: generates and base Change
-- statement:
--   The Section Base Change construction uses the generates and base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/MemNonzeroLocusOfPull.lean#L221-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/MemNonzeroLocusOfPull.lean#L221-L231

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_59.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_AppCompatGeneric
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemNonzeroLocusOfPull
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.SectionBaseChange
open TopologicalSpace ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.H1

theorem GlobalTheory.SectionBaseChange.generates_and_baseChange : Out.SecBaseChangeSt → ∀ (R R' : Type) [CommRing R] [IsNoetherianRing R] [CommRing R'] (f : R →+* R') (P : Out.PolAV (Sp R)) (A' : Over (Sp R')) (φ : A'.left ⟶ P.A.left) (L' : LB A'.left) (w : LB.Iso L' (P.L.pull φ)) (th : P.L.Sec), IsPullback φ A'.hom P.A.hom (spMap f) → L'.IsLB → w.IsGen → (∀ y : Sp R, ∃ x : P.A.left, P.A.hom x = y ∧ x ∈ Out.nonzeroLocus th) → (∀ s : P.L.Sec, ∃! a : R, ∀ i, s.f i = constFn P.A.hom _ a * th.f i) ∧ ∃ th' : L'.Sec, (∀ (j : (P.L.pull φ).ι) (i : L'.ι) (h : (P.L.pull φ).U j ⊓ L'.U i ≤ φ ⁻¹ᵁ P.L.U (j PUnit.unit)), (φ.appLE _ _ h).hom (th.f (j PUnit.unit)) = (show Γ(A'.left, (P.L.pull φ).U j ⊓ L'.U i) from (w.s (j, i)).val) * resG _ inf_le_right (th'.f i)) ∧ (∀ y : Sp R', ∃ x : A'.left, A'.hom x = y ∧ x ∈ Out.nonzeroLocus th') ∧ (∀ s : L'.Sec, ∃! a : R', ∀ i, s.f i = constFn A'.hom _ a * th'.f i) := by sorry
