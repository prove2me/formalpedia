-- Prove2me | Theorems.hex_41.hex_b6.Thm_Formalism_GradedWeylDivisibility_lclosedeq_weyl_denom
-- name    : Formalism.GradedWeylDivisibility.lclosedeq_weyl_denom
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:59:18.314812+00:00
-- url     : https://prove2.me/theorems/41b64657-a1a4-436f-a0d0-dd64ce163b7f
-- title:
--   Graded Weyl Divisibility: lclosedeq weyl denom
-- statement:
--   The Graded Weyl Divisibility construction uses the lclosedeq weyl denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/WeylRationalOf.lean#L53-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/WeylRationalOf.lean#L53-L81

import Definitions.hex_af.hex_81.Def_Formalism_GradedWeylDivisibility_StatementB
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_51.hex_f5.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_WeylRationalOf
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

theorem Formalism.GradedWeylDivisibility.lclosedeq_weyl_denom {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ)
    (F : MvPolynomial (Fin r × Fin n) ℚ) (hF : F ∈ weyl ℚ r n hn ν) :
    ∃ c : ℤ, c ≠ 0 ∧ ∃ u ∈ weyl ℤ r n hn ν, map (Int.castRingHom ℚ) u = (c : ℚ) • F := by sorry
