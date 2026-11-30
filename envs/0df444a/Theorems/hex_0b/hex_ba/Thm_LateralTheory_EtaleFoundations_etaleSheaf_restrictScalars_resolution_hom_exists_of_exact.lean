-- Prove2me | Theorems.hex_0b.hex_ba.Thm_LateralTheory_EtaleFoundations_etaleSheaf_restrictScalars_resolution_hom_exists_of_exact
-- name    : LateralTheory.EtaleFoundations.etaleSheaf_restrictScalars_resolution_hom_exists_of_exact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:28:44.885732+00:00
-- url     : https://prove2.me/theorems/0bbac1c8-3771-5c18-a3ed-e3db428a5413
-- title:
--   Etale Foundations: etale Sheaf restrict Scalars resolution hom exists of exact
-- statement:
--   The Etale Foundations construction uses the etale Sheaf restrict Scalars resolution hom exists of exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafRestrictScalarsResolutionHomExistsOfEx.lean#L29-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafRestrictScalarsResolutionHomExistsOfEx.lean#L29-L75

import Definitions.hex_90.hex_75.Def_Development_EtaleCohomology_TateTwists_EtaleSheafRestrictScalarsInjectiveResolutionHomE
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.CategoryTheory.Triangulated.Orthogonal
import Mathlib.Algebra.Homology.Localization
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Definitions.hex_ef.hex_c0.Def_Development_EtaleCohomology_TateTwists_EtaleSheafRestrictScalarsResolutionHomExistsOfEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.etaleSheaf_restrictScalars_resolution_hom_exists_of_exact (hE : EtaleSheafRestrictScalarsFunctorExact) : EtaleSheafRestrictScalarsInjectiveResolutionHomExists := by sorry
