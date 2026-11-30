-- Prove2me | Theorems.hex_43.hex_6f.Thm_Formalism_FrobeniusOrbits_RealCyclotomicSubfield_conj_root
-- name    : Formalism.FrobeniusOrbits.RealCyclotomicSubfield.conj_root
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T17:06:16.070095+00:00
-- url     : https://prove2.me/theorems/436ff6d1-416a-4ed1-955c-372ccb6a2e8b
-- title:
--   Real Cyclotomic Subfield: conj root
-- statement:
--   The Real Cyclotomic Subfield construction uses the conj root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/RealCyclotomicSubfield.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/RealCyclotomicSubfield.lean#L14-L20

import Mathlib
import Definitions.hex_7d.hex_df.Def_Formalism_FrobeniusOrbits_Statement
import Definitions.hex_fd.hex_75.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_RealCyclotomicSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField Polynomial
noncomputable section
open Formalism Formalism.FrobeniusOrbits
open Formalism.TwoAdicCyclotomicDecomposition
open Formalism.FrobeniusOrbits.RealCyclotomicSubfield

theorem Formalism.FrobeniusOrbits.RealCyclotomicSubfield.conj_root {z : ℂ} {m : ℕ} (hm : m ≠ 0) (hz : z ^ m = 1) : starRingEnd ℂ z = z⁻¹ := by sorry
