-- Prove2me | Theorems.hex_12.hex_d9.Thm_GlobalTheory_T_exists_twoTorsion_twist_of_same_polarisedData
-- name    : GlobalTheory.T.exists_twoTorsion_twist_of_same_polarisedData
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:06:23.318611+00:00
-- url     : https://prove2.me/theorems/12d93c27-3cc7-50ef-9d4f-a6b737666e76
-- title:
--   T: exists two Torsion twist of same polarised Data
-- statement:
--   The T construction uses the exists two Torsion twist of same polarised Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTwoTorsionTwistOfSamePolarisedDataStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTwoTorsionTwistOfSamePolarisedDataStatement.lean#L10-L11

import Mathlib
import Definitions.hex_08.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwoTorsionTwistOfSamePolarisedData
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_a7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwoTorsionTwistOfSamePolarisedDataStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_twoTorsion_twist_of_same_polarisedData : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D₀ D : DegData R (maximalIdeal R)), SamePol D₀.toPre D.toPre → ∃ g : GtPt D.toPre (𝟙_ (Over (Sp R))), (∃ z : GtPt D.toPre (𝟙_ (Over (Sp R))), z.IsZero ∧ GtPt.IsAdd g g z) ∧ GlobalTheory.MumCmp.IsTwist D₀.toPre D.toPre g := by sorry
