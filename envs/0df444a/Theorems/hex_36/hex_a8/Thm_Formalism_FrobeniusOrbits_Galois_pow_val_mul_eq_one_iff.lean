-- Prove2me | Theorems.hex_36.hex_a8.Thm_Formalism_FrobeniusOrbits_Galois_pow_val_mul_eq_one_iff
-- name    : Formalism.FrobeniusOrbits.Galois.pow_val_mul_eq_one_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T13:52:45.916459+00:00
-- url     : https://prove2.me/theorems/36a83970-74e1-4f06-b752-fa026b4dba65
-- title:
--   Galois: pow val mul eq one iff
-- statement:
--   The Galois construction uses the pow val mul eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/Galois.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/Galois.lean#L27-L30

import Mathlib
import Definitions.hex_7d.hex_df.Def_Formalism_FrobeniusOrbits_Statement
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_59.hex_d6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Galois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
open Formalism Formalism.FrobeniusOrbits
open Formalism.TwoAdicCyclotomicDecomposition
open Formalism.FrobeniusOrbits.Galois
variable {K : Type*} [Field K] {N : ℕ} [NeZero N] {ζ : K}

theorem Formalism.FrobeniusOrbits.Galois.pow_val_mul_eq_one_iff (hζ : IsPrimitiveRoot ζ N) (k j : ZMod N) :
    ζ ^ k.val * ζ ^ j.val = 1 ↔ k + j = 0 := by sorry
