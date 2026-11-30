-- Prove2me | Theorems.hex_40.hex_c3.Thm_Formalism_GradedWeylDivisibility_lccomp_colAddGen_homog
-- name    : Formalism.GradedWeylDivisibility.lccomp_colAddGen_homog
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:58:40.568316+00:00
-- url     : https://prove2.me/theorems/40c33552-f2d5-49e4-af6b-c9cc2be275de
-- title:
--   Graded Weyl Divisibility: lccomp col Add Gen homog
-- statement:
--   The Graded Weyl Divisibility construction uses the lccomp col Add Gen homog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/LCcompLemmas.lean#L50-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/LCcompLemmas.lean#L50-L58

import Definitions.hex_39.hex_1e.Def_Formalism_GradedWeylDivisibility_StatementC
import Definitions.hex_ad.hex_80.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LCcompLemmas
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

theorem Formalism.GradedWeylDivisibility.lccomp_colAddGen_homog {B : Type*} [CommRing B] {r n : ℕ} (l j : Fin n)
    (ω : Fin r × Fin n →₀ ℕ) (f : MvPolynomial (Fin r × Fin n) B)
    (hf : IsWeightedHomogeneous (pairW l j) f ω) :
    IsWeightedHomogeneous (lccompW l j) (colAddGen B l j f) ω := by sorry
