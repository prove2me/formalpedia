-- Prove2me | solution 1 for GlobalTheory.Mum.Two.jn_isLB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:07:16.951638+00:00
-- url     : https://prove2.me/submissions/c933648b-4e91-4d38-b91d-2ffc0a369757

import Mathlib
import Definitions.hex_74.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenOfIso
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Theorems.hex_4f.hex_ab.Thm_GlobalTheory_Mum_Two_join_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Two
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.Mum.Two
theorem _root_.solution (D₁ D₂ : DegPre R) : (JN D₁ D₂).IsLB := join_isLB D₁.P.isLB D₂.P.isLB
end GlobalTheory.Mum.Two
