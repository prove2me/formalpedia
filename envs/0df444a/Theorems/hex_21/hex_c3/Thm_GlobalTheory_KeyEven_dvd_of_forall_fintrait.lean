-- Prove2me | Theorems.hex_21.hex_c3.Thm_GlobalTheory_KeyEven_dvd_of_forall_fintrait
-- name    : GlobalTheory.KeyEven.dvd_of_forall_fintrait
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:37:40.450063+00:00
-- url     : https://prove2.me/theorems/21c3acf3-4a82-5ed2-b118-ebae21a22df5
-- title:
--   Key Even: dvd of forall fintrait
-- statement:
--   The Key Even construction uses the dvd of forall fintrait property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvdOfDvdInCompleteDVRsFiniteResidue.lean#L15-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvdOfDvdInCompleteDVRsFiniteResidue.lean#L15-L60

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitFiniteResidueCharZeroAvoidingStatement
import Definitions.hex_a1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfMemAdjoinInv
import Definitions.hex_59.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfDvdInCompleteDVRsFiniteResidue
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
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory GlobalTheory.KeyEven

theorem GlobalTheory.KeyEven.dvd_of_forall_fintrait : ∀ (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CharZero A] [Algebra.FiniteType ℤ A] (a f : A), f ≠ 0 → (∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CharZero V], IsAdicComplete (IsLocalRing.maximalIdeal V) V → Finite (IsLocalRing.ResidueField V) → ∀ t : A →+* V, t f ≠ 0 → t f ∣ t a) → f ∣ a := by sorry
