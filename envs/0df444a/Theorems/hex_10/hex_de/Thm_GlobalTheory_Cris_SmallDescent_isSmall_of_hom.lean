-- Prove2me | Theorems.hex_10.hex_de.Thm_GlobalTheory_Cris_SmallDescent_isSmall_of_hom
-- name    : GlobalTheory.Cris.SmallDescent.isSmall_of_hom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:56:26.697156+00:00
-- url     : https://prove2.me/theorems/10dec6f5-c6ec-4d30-ae9c-daf2df7cf6e5
-- title:
--   Small Descent: is Small of hom
-- statement:
--   The Small Descent construction uses the is Small of hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallDescentH1Surjective.lean#L245-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallDescentH1Surjective.lean#L245-L246

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfComp
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.SmallDescent
variable {R : Type} [CommRing R] {I : Ideal R} {κ : DividedPowers I} {X : Scheme.{0}}
  {s : X ⟶ Sp R}
variable {K : Type} {U : K → X.Opens}

theorem GlobalTheory.Cris.SmallDescent.isSmall_of_hom {S S' : Thick κ s} (u : S ⟶ S') (h : IsSmall κ s U S) : IsSmall κ s U S' := by sorry
