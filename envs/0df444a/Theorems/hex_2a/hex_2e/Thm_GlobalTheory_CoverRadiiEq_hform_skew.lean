-- Prove2me | Theorems.hex_2a.hex_2e.Thm_GlobalTheory_CoverRadiiEq_hform_skew
-- name    : GlobalTheory.CoverRadiiEq.hform_skew
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:36:59.260778+00:00
-- url     : https://prove2.me/theorems/2a2e0a73-e3f6-56a5-ad41-4e4d57b3e4ec
-- title:
--   Cover Radii Eq: hform skew
-- statement:
--   The Cover Radii Eq construction uses the hform skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoveringRadiiIff.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoveringRadiiIff.lean#L22-L33

import Mathlib
import Definitions.hex_8c.hex_1c.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CoveringRadii
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringRadiiIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.CoverRadiiEq
open Formalism.MainNotions.S GlobalTheory.Count
variable {A : Type} [CommRing A] {n : ℕ}

theorem GlobalTheory.CoverRadiiEq.hform_skew (s : A →+* A) (J Y : Matrix (Fin n) (Fin n) A) (u u' : Fin n → A) :
    Formalism.UG.hform s J (Y *ᵥ u) u' + Formalism.UG.hform s J u (Y *ᵥ u') =
      Formalism.UG.hform s (Formalism.UG.cT s Y * J + J * Y) u u' := by sorry
