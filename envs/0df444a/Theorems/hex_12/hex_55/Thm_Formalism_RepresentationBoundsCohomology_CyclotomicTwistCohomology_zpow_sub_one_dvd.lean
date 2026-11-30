-- Prove2me | Theorems.hex_12.hex_55.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_zpow_sub_one_dvd
-- name    : Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.zpow_sub_one_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:51:44.629281+00:00
-- url     : https://prove2.me/theorems/12551e99-3fa1-5691-ab07-8ef91cf63700
-- title:
--   Cyclotomic Twist Cohomology: zpow sub one dvd
-- statement:
--   The Cyclotomic Twist Cohomology construction uses the zpow sub one dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/SandwichCompositeOnH1.lean#L81-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/SandwichCompositeOnH1.lean#L81-L98

import Definitions.hex_92.hex_ed.Def_Formalism_WachLatticeTwists_SandwichH1Classes_PerturbationForEveryTwist
import Definitions.hex_c1.hex_0e.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_SandwichCompositeOnH1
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

theorem Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.zpow_sub_one_dvd {ℓ : ℕ} [Fact ℓ.Prime] (w : ℤ_[ℓ]ˣ) (i : ℤ) :
    (w : ℤ_[ℓ]) - 1 ∣ ((w ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1 := by sorry
