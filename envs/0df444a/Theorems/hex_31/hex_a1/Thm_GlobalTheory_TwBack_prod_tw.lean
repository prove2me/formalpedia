-- Prove2me | Theorems.hex_31.hex_a1.Thm_GlobalTheory_TwBack_prod_tw
-- name    : GlobalTheory.TwBack.prod_tw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:36:47.246072+00:00
-- url     : https://prove2.me/theorems/31a1e867-f304-5ada-9a48-697afe2aeb10
-- title:
--   Tw Back: prod tw
-- statement:
--   The Tw Back construction uses the prod tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntFam.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntFam.lean#L18-L25

import Mathlib
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroAt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_44.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.TwFam
noncomputable section
open GlobalTheory GlobalTheory.TwBack
variable {R : Type} [CommRing R] [IsDomain R]

theorem GlobalTheory.TwBack.prod_tw (D : DegPre R) (a : D.P.A ⟶ D.P.A) (n : ℕ) (β : D.X) {U : Type} [CommGroup U]
    (g : (D.P.A.left ⟶ D.P.A.left) → U) :
    ∏ k, g (tφ D a β k) ^ tε n 0 k = ∏ k, g (D.famφB β k) ^ DegPre.famε n k := by sorry
