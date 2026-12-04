-- Prove2me | Theorems.hex_3b.hex_27.Thm_GlobalTheory_AlgGroupAdic_exists_hom
-- name    : GlobalTheory.AlgGroupAdic.exists_hom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:25:13.79179+00:00
-- url     : https://prove2.me/theorems/3b272506-29df-597b-a3a6-48cb29289fac
-- title:
--   Alg Group Adic: exists hom
-- statement:
--   The Alg Group Adic construction uses the exists hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupAlgebraisation.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupAlgebraisation.lean#L19-L30

import Mathlib
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_9c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsAbelianSchemeOfAbelianThickenings
import Definitions.hex_da.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupAlgebraisation
import Theorems.hex_99.hex_36.Thm_GlobalTheory_AlgGroup_exists_hom
import Theorems.hex_ce.hex_92.Thm_GlobalTheory_AlgGroup_exists_point
import Theorems.hex_61.hex_d0.Thm_GlobalTheory_AlgGroup_word_compat
import Theorems.hex_de.hex_f6.Thm_GlobalTheory_AlgGroup_word_points

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AlgGroupAdic
open GlobalTheory.AlgGroup (exists_point word_compat word_points)
variable {R : Type} [CommRing R] {I : Ideal R}
  {Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))} {B : Over (Spec (CommRingCat.of R))}
  {b : ∀ e, (Y e).left ⟶ B.left}

theorem GlobalTheory.AlgGroupAdic.exists_hom [IsNoetherianRing R] (hM : GlobalTheory.Published.FormalAlgebraisation.Morphisms) (hc₀ : IsAdicComplete I R)
    {β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left} (hB : IsProper B.hom)
    (hb : ∀ e, IsPullback (b e) (Y e).hom B.hom (thick R I e)) (hβb : ∀ e, β e ≫ b (e + 1) = b e)
    (Z : Over (Spec (CommRingCat.of R))) (hZ : IsProper Z.hom)
    (φ : ∀ e, thickObj R I e Z ⟶ Y e) (hφ : ∀ e, thickMap R I e Z ≫ (φ (e + 1)).left = (φ e).left ≫ β e) :
    ∃ g : Z ⟶ B, ∀ e, pullback.fst Z.hom (thick R I e) ≫ g.left = (φ e).left ≫ b e := by sorry
