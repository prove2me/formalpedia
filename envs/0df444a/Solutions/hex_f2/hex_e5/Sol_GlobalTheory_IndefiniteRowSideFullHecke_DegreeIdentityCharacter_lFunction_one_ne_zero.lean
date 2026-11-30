-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.DegreeIdentityCharacter.lFunction_one_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:33.514528+00:00
-- url     : https://prove2.me/submissions/24f0baed-9f5b-4e3e-b880-b91d900ec8ce

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_9e.hex_e7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DegreeIdentityCharacter
import Theorems.hex_01.hex_95.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DegreeIdentityCharacter_hostChar_ne_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DegreeIdentityCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.IndefiniteRowSideFullHecke.DegreeIdentityCharacter
theorem _root_.solution (H : Host E) :
    haveI : NeZero H.d := ⟨H.d_prime.ne_zero⟩
    (hostChar H).LFunction 1 ≠ 0 :=
  haveI : NeZero H.d := ⟨H.d_prime.ne_zero⟩
  DirichletCharacter.LFunction_apply_one_ne_zero (hostChar_ne_one H)
end GlobalTheory.IndefiniteRowSideFullHecke.DegreeIdentityCharacter
