-- Prove2me | solution 1 for GlobalTheory.T.multiplicationPullback_family_ne_zero_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:04:08.862796+00:00
-- url     : https://prove2.me/submissions/a4e84d64-f178-40cf-a5fc-0977247a16c4

import Mathlib
import Definitions.hex_c7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicationPullbackFamilyNeZeroOdd
import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_9a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulSecK
import Definitions.hex_8d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicationPullbackFamilyNeZeroOddStatement
import Theorems.hex_b2.hex_cc.Thm_GlobalTheory_Mum_mulFam_exists_ne_zero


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegData R (maximalIdeal R)) (m : ℕ), Odd m → ∀ (F₁ : IntFam (maximalIdeal R) D.toPre 1) (G : IntFam (maximalIdeal R) D.toPre (m ^ 2)), MulFam m F₁ G → (∃ α j, (F₁.f α).f j ≠ 0) → ∃ α j, (G.f α).f j ≠ 0 := by
  first | exact @GlobalTheory.Mum.mulFam_exists_ne_zero | exact GlobalTheory.Mum.mulFam_exists_ne_zero | (intros; apply GlobalTheory.Mum.mulFam_exists_ne_zero <;> assumption)
end _root_.GlobalTheory.T
