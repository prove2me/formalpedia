-- Prove2me | Theorems.hex_3e.hex_3e.Thm_UpperTheory_affineLine_hom_existsUnique_of_globalSection
-- name    : UpperTheory.affineLine_hom_existsUnique_of_globalSection
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:45:10.191845+00:00
-- url     : https://prove2.me/theorems/3e3eb05a-38ed-5d75-8340-5b4f18cf1f50
-- title:
--   Upper Theory: affine Line hom exists Unique of global Section
-- statement:
--   The Upper Theory construction uses the affine Line hom exists Unique of global Section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/AffineLineHomExistsUniqueOfGlobalSection.lean#L12-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/AffineLineHomExistsUniqueOfGlobalSection.lean#L12-L36

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_ad.hex_5d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AffineLineHomExistsUniqueOfGlobalSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf

theorem UpperTheory.affineLine_hom_existsUnique_of_globalSection :
    ∀ (T : Scheme.{0}) (a : Γ(T, ⊤)), ∃! s : T ⟶ A1, s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℤ))).inv.hom Polynomial.X) = a := by sorry
