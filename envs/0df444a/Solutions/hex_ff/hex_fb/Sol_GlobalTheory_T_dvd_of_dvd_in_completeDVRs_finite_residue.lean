-- Prove2me | solution 1 for GlobalTheory.T.dvd_of_dvd_in_completeDVRs_finite_residue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:00:40.828484+00:00
-- url     : https://prove2.me/submissions/cad0c4ef-784c-4d9b-89ed-1158a1d01fea

import Mathlib
import Definitions.hex_59.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfDvdInCompleteDVRsFiniteResidue
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_72.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfDvdInCompleteDVRsFiniteResidueStatement
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_KeyEven_dvd_of_forall_fintrait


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CharZero A] [Algebra.FiniteType ℤ A] (a f : A), f ≠ 0 → (∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CharZero V], IsAdicComplete (IsLocalRing.maximalIdeal V) V → Finite (IsLocalRing.ResidueField V) → ∀ t : A →+* V, t f ≠ 0 → t f ∣ t a) → f ∣ a := by
  first | exact @GlobalTheory.KeyEven.dvd_of_forall_fintrait | exact GlobalTheory.KeyEven.dvd_of_forall_fintrait | (intros; apply GlobalTheory.KeyEven.dvd_of_forall_fintrait <;> assumption)
end _root_.GlobalTheory.T
