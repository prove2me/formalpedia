-- Prove2me | Theorems.hex_16.hex_83.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_mat_cancel
-- name    : Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.mat_cancel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:49:09.293722+00:00
-- url     : https://prove2.me/theorems/1683d8ee-8ba5-5684-80dd-eae66249a883
-- title:
--   Cyclotomic Twist Cohomology: mat cancel
-- statement:
--   The Cyclotomic Twist Cohomology construction uses the mat cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/SandwichCompositeOnH1.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/SandwichCompositeOnH1.lean#L9-L15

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

theorem Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.mat_cancel {OC : Type} [CommRing OC] {r : ℕ} (t : OC) (ht : ∀ a : OC, t * a = 0 → a = 0)
    {A B : Matrix (Fin r) (Fin r) OC} (h : t • A = t • B) : A = B := by sorry
