-- Prove2me | Theorems.hex_43.hex_eb.Thm_Formalism_GradedWeylDivisibility_lcpeel_weight_apply
-- name    : Formalism.GradedWeylDivisibility.lcpeel_weight_apply
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:59:00.99057+00:00
-- url     : https://prove2.me/theorems/43eb6335-759f-4bfb-b342-c9e62ad3cb14
-- title:
--   Graded Weyl Divisibility: lcpeel weight apply
-- statement:
--   The Graded Weyl Divisibility construction uses the lcpeel weight apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/LCpeelLemmas.lean#L9-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/LCpeelLemmas.lean#L9-L23

import Definitions.hex_39.hex_1e.Def_Formalism_GradedWeylDivisibility_StatementC
import Definitions.hex_b4.hex_63.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LCpeelLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.GradedWeylDivisibility

theorem Formalism.GradedWeylDivisibility.lcpeel_weight_apply {r n : ℕ} (l j : Fin n) (hlj : l ≠ j) (d : Fin r × Fin n →₀ ℕ)
    (b : Fin r) (t : Fin n) :
    Finsupp.weight (pairW l j) d (b, t) =
      if t = l then d (b, l) + d (b, j) else if t = j then 0 else d (b, t) := by sorry
