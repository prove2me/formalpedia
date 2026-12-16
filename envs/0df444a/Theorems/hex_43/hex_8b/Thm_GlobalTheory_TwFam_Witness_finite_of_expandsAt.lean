-- Prove2me | Theorems.hex_43.hex_8b.Thm_GlobalTheory_TwFam_Witness_finite_of_expandsAt
-- name    : GlobalTheory.TwFam.Witness.finite_of_expandsAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:06:25.467543+00:00
-- url     : https://prove2.me/theorems/438bd03d-420b-5848-b049-659c902d7da9
-- title:
--   Witness: finite of expands At
-- statement:
--   The Witness construction uses the finite of expands At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsToricRankOneBis.lean#L327-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsToricRankOneBis.lean#L327-L331

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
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
open GlobalTheory GlobalTheory.TwFam
variable {R : Type} [CommRing R] [IsDomain R]
variable {I : Ideal R} {D : DegData R I} {A : PolAV (Sp (FractionRing R))} {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
open GlobalTheory.TwFam.Witness

theorem GlobalTheory.TwFam.Witness.finite_of_expandsAt (U : UnifPre I D A G) {e k : ℕ} {σ : H0 U.LG.L k} {g : ∀ α, D.toPre.SecB k α}
    (x : U.ExpandsAt e k σ g) : {α | ¬ Mum.VanMod I (g α) e}.Finite := by sorry
