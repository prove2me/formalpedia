-- Prove2me | Theorems.hex_26.hex_c8.Thm_GroundTheory_Global_Cyclotomic_exists_mem_decompositionDegreeImageIn_ne_zero
-- name    : GroundTheory.Global.Cyclotomic.exists_mem_decompositionDegreeImageIn_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:48:24.674059+00:00
-- url     : https://prove2.me/theorems/26c8dc0c-270f-5915-9594-d73c15d29dc4
-- title:
--   Cyclotomic: exists mem decomposition Degree Image In ne zero
-- statement:
--   The Cyclotomic construction uses the exists mem decomposition Degree Image In ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/DegreeLift.lean#L93-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/DegreeLift.lean#L93-L105

import Mathlib
import Definitions.hex_15.hex_71.Def_GroundTheory_GlobalFields_GlobalReciprocity_PrimesAbove
import Definitions.hex_fb.hex_87.Def_GroundTheory_GlobalFields_GlobalReciprocity_DegreeLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Cyclotomic
open IsDedekindDomain NumberField IntermediateField GroundTheory.LocalField.Abstract ProfiniteInteger
open scoped Pointwise GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable (P : Ideal (𝓞 ℚ̄))

theorem GroundTheory.Global.Cyclotomic.exists_mem_decompositionDegreeImageIn_ne_zero [P.IsPrime] (p : ℕ) [Fact p.Prime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] (L : GroundTheory.Global.FiniteSubfield) (q : Nat.Primes) : ∃ e ∈ decompositionDegreeImageIn P L.1, toPadicInt q e ≠ 0 := by sorry
