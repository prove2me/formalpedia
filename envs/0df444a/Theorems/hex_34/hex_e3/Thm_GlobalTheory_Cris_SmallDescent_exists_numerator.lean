-- Prove2me | Theorems.hex_34.hex_e3.Thm_GlobalTheory_Cris_SmallDescent_exists_numerator
-- name    : GlobalTheory.Cris.SmallDescent.exists_numerator
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:26:27.045059+00:00
-- url     : https://prove2.me/theorems/34e32499-f298-411b-aefd-a5f2a04a9216
-- title:
--   Small Descent: exists numerator
-- statement:
--   The Small Descent construction uses the exists numerator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallDescentH1Surjective.lean#L145-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallDescentH1Surjective.lean#L145-L161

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

theorem GlobalTheory.Cris.SmallDescent.exists_numerator {T : Thick κ s} {ι : Type} [Finite ι] (x : ι → T.B)
    (g : ∀ i (S : Thick κ s) (a : T ⟶ S), IsUnit (a.φ (x i)) → S.B)
    (hg : ∀ i (S S' : Thick κ s) (a : T ⟶ S) (u : S ⟶ S') h h',
      u.φ (g i S a h) = g i S' (a ≫ u) h') :
    ∃ (N : ℕ) (n : ι → T.B), ∀ i S a h, g i S a h * a.φ (x i) ^ N = a.φ (n i) := by sorry
