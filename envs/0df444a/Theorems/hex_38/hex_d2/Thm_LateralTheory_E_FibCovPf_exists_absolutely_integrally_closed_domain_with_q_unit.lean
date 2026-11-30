-- Prove2me | Theorems.hex_38.hex_d2.Thm_LateralTheory_E_FibCovPf_exists_absolutely_integrally_closed_domain_with_q_unit
-- name    : LateralTheory.E.FibCovPf.exists_absolutely_integrally_closed_domain_with_q_unit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:53:56.938388+00:00
-- url     : https://prove2.me/theorems/38d207c0-0f5c-5823-abdc-abcd4363c2ea
-- title:
--   Fib Cov Pf: exists absolutely integrally closed domain with q unit
-- statement:
--   The Fib Cov Pf construction uses the exists absolutely integrally closed domain with q unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FibCovPf.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FibCovPf.lean#L33-L42

import Definitions.hex_b1.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_LineHighPf
import Definitions.hex_38.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_FibCovPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.FibCovPf
open LateralTheory.E.t_E2Cut LateralTheory.E.LineHighPf

theorem LateralTheory.E.FibCovPf.exists_absolutely_integrally_closed_domain_with_q_unit (q : ℕ) (A : Type) [CommRing A] [IsLocalRing A] (hq : IsUnit (q : A)) {Z : Scheme.{0}}
    (p : Z ⟶ Spec (CommRingCat.of A)) (hZ : AICSch Z) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B), AIC B ∧ IsUnit (q : B) := by sorry
