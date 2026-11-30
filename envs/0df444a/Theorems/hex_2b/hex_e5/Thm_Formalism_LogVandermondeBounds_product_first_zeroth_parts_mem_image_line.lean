-- Prove2me | Theorems.hex_2b.hex_e5.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_mem_image_line
-- name    : Formalism.LogVandermondeBounds.product_first_zeroth_parts.mem_image_line
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T04:40:12.153012+00:00
-- url     : https://prove2.me/theorems/2be5b01c-2f5e-4d8d-8d01-6979c05c3a00
-- title:
--   product first zeroth parts: mem image line
-- statement:
--   The product first zeroth parts construction uses the mem image line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LogVandermondeBounds/LogVandermondeProofs/RamifiedLatticeOperatorIdentity.lean#L98-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LogVandermondeBounds/LogVandermondeProofs/RamifiedLatticeOperatorIdentity.lean#L98-L112

import Definitions.hex_f2.hex_43.Def_Formalism_LogVandermondeBounds_FinrankFiberSumZero
import Definitions.hex_81.hex_72.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_RamifiedLatticeOperatorIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.LogVandermondeBounds Formalism.LogVandermondeBounds.product_first_zeroth_parts
open Finset
variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {r : ℕ} {R : Type*} [CommRing R]

theorem Formalism.LogVandermondeBounds.product_first_zeroth_parts.mem_image_line {x : Fin r → k} (hx : x ≠ 0) (y : Fin r → k) :
    y ∈ univ.image (fun c : kˣ => ((c⁻¹ : kˣ) : k) • x) ↔ y ≠ 0 ∧ ∃ c : k, y = c • x := by sorry
