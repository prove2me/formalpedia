-- Prove2me | Theorems.hex_06.hex_0e.Thm_GlobalTheory_Cris_SmallDescent_small_descent_H1_surjective
-- name    : GlobalTheory.Cris.SmallDescent.small_descent_H1_surjective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:38:44.156563+00:00
-- url     : https://prove2.me/theorems/060e2a0d-3404-5514-8142-5e1a60758861
-- title:
--   Small Descent: small descent H1 surjective
-- statement:
--   The Small Descent construction uses the small descent H1 surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallDescentH1Surjective.lean#L329-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallDescentH1Surjective.lean#L329-L359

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

theorem GlobalTheory.Cris.SmallDescent.small_descent_H1_surjective (hU : ⨆ i, U i = ⊤) :
    Function.Surjective (CoefMap.restrict (O κ s) (IsSmall κ s U).ι).pull1 := by sorry
