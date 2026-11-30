-- Prove2me | Theorems.hex_3f.hex_9f.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_x_nzd
-- name    : Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.x_nzd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:08:07.94425+00:00
-- url     : https://prove2.me/theorems/3f9f26d8-c0d8-50aa-935c-99aad220959e
-- title:
--   Cyclotomic Twist Cohomology: x nzd
-- statement:
--   The Cyclotomic Twist Cohomology construction uses the x nzd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/H0WeightInvariants.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/H0WeightInvariants.lean#L10-L21

import Definitions.hex_9b.hex_45.Def_Formalism_WachLatticeTwists_SandwichH1Classes_InvariantsOfTwistedModule
import Definitions.hex_ba.hex_7a.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_CyclotomicInvariantsZeroStatement
import Definitions.hex_59.hex_c5.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_H0WeightInvariants
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial

theorem Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.x_nzd {ℓ : ℕ} [Fact ℓ.Prime] (R : Setup ℓ) {r M0 h0 : ℕ} (F : R.Facts r M0 h0) :
    ∀ a : R.OC, R.ϑ (R.jA R.x) * a = 0 → a = 0 := by sorry
