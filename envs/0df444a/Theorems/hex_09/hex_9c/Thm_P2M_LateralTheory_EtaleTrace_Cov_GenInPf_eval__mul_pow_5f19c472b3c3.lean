-- Prove2me | Theorems.hex_09.hex_9c.Thm_P2M_LateralTheory_EtaleTrace_Cov_GenInPf_eval__mul_pow_5f19c472b3c3
-- name    : P2M_LateralTheory_EtaleTrace_Cov_GenInPf_eval__mul_pow_5f19c472b3c3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:39.955994+00:00
-- url     : https://prove2.me/theorems/099cdd7b-ee50-54b0-bc86-6b9937dd2972
-- title:
--   P2 M Lateral Theory Etale Trace Cov Gen In Pf eval  mul pow 5f19c472b3c3: P2 M Lateral Theory Etale Trace Cov Gen In Pf eval  mul pow 5f19c472b3c3
-- statement:
--   The P2 M Lateral Theory Etale Trace Cov Gen In Pf eval  mul pow 5f19c472b3c3 construction uses the P2 M Lateral Theory Etale Trace Cov Gen In Pf eval  mul pow 5f19c472b3c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenAwayEvalPf.lean#L70-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenAwayEvalPf.lean#L70-L85

import Definitions.hex_05.hex_2d.Def_Development_EtaleCohomology_EtaleTrace_GenInPf
import Definitions.hex_62.hex_ca.Def_Development_EtaleCohomology_EtaleTrace_GenAwayEvalPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov LateralTheory.EtaleTrace.Cov.GenInPf
variable {k : Type} [Field k] {N : ℕ}

theorem P2M_LateralTheory_EtaleTrace_Cov_GenInPf_eval__mul_pow_5f19c472b3c3 {σ R L : Type} [CommSemiring R] [CommRing L] (F : R →+* L) (a b : σ → L) (t : L)
    (hab : ∀ j, a j * t = b j) {m : ℕ} {g : MvPolynomial σ R} (hg : g.IsHomogeneous m) :
    eval₂ F a g * t ^ m = eval₂ F b g := by sorry

alias «LateralTheory».«EtaleTrace».«Cov».«GenInPf».«eval₂_mul_pow» := P2M_LateralTheory_EtaleTrace_Cov_GenInPf_eval__mul_pow_5f19c472b3c3
