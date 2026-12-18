-- Prove2me | Theorems.hex_41.hex_d2.Thm_P2M_GlobalTheory_TorsLiftRoot_cubN_succ__cc91c9eb9601
-- name    : P2M_GlobalTheory_TorsLiftRoot_cubN_succ__cc91c9eb9601
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:35:05.209767+00:00
-- url     : https://prove2.me/theorems/41d20a33-09f1-53c4-ab0b-789c25e87913
-- title:
--   P2 M Global Theory Tors Lift Root cub N succ  cc91c9eb9601: P2 M Global Theory Tors Lift Root cub N succ  cc91c9eb9601
-- statement:
--   The P2 M Global Theory Tors Lift Root cub N succ  cc91c9eb9601 construction uses the P2 M Global Theory Tors Lift Root cub N succ  cc91c9eb9601 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorusExtensionTorsionLiftZero.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorusExtensionTorsionLiftZero.lean#L22-L23

import Mathlib
import Definitions.hex_05.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodGens
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_72.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_QkExtExistsG
import Definitions.hex_7a.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusExtensionTorsionLiftZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TorsLiftRoot
open ReciprocityTheory.ChartRestriction.G.DVR
variable {A U : Type} [CommGroup A] [CommGroup U] {θ : A → A → A → U} (h : IsCub θ)
include h

theorem P2M_GlobalTheory_TorsLiftRoot_cubN_succ__cc91c9eb9601 (k : ℕ) (a m x : A) : cubN θ (k + 1) a m x = cubN θ k a m x * θ (a * m ^ k) m x := by sorry

alias «GlobalTheory».«TorsLiftRoot».«cubN_succ'» := P2M_GlobalTheory_TorsLiftRoot_cubN_succ__cc91c9eb9601
