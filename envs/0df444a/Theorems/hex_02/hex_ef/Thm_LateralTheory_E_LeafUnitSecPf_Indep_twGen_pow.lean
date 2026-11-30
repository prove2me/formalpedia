-- Prove2me | Theorems.hex_02.hex_ef.Thm_LateralTheory_E_LeafUnitSecPf_Indep_twGen_pow
-- name    : LateralTheory.E.LeafUnitSecPf.Indep.twGen_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:51:29.975774+00:00
-- url     : https://prove2.me/theorems/02ef3930-950e-41b7-bae9-783bb6bf4435
-- title:
--   Indep: tw Gen pow
-- statement:
--   The Indep construction uses the tw Gen pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwistGenerators/LeafTwGenIndepOf.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwistGenerators/LeafTwGenIndepOf.lean#L12-L18

import Definitions.hex_08.hex_94.Def_Development_EtaleCohomology_EtaleSheaves_TwistGenerators
import Definitions.hex_4e.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_TwistGenerators_LeafTwGenIndepOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafUnitSecPf LateralTheory.E.LeafUnitSecPf.Indep

theorem LateralTheory.E.LeafUnitSecPf.Indep.twGen_pow {q : ℕ} {U : Scheme.{0}} (ζ ξ : Prim q Γ(U, ⊤)) (a : (ZMod q)ˣ) (h : ξ.1 = ζ.1 ^ (a : ZMod q).val) :
    twGen 0 ξ = twGen 0 ζ := by sorry
