-- Prove2me | solution 1 for GlobalTheory.T.frobenius_pow_apply_sub_pow_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:02:51.647487+00:00
-- url     : https://prove2.me/submissions/71095943-8a7c-4fac-ab34-f989bdec2873

import Mathlib
import Definitions.hex_97.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusPowApplySubPowLtOne
import Mathlib
import Definitions.hex_cf.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroTypeInertia_4c9c4d72e43f0fb4
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusPowApplySubPowLtOneStatement
import Theorems.hex_c4.hex_32.Thm_GlobalTheory_frob_pow_apply_sub_lt_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] (A : ValuationSubring Ω) (q : ℕ) (σ : Ω ≃ₐ[F] Ω),
    Formalism.ConjugateSelfDual.IsFrob A q σ → ∀ (n : ℕ) (x : Ω), A.valuation x ≤ 1 → A.valuation ((σ ^ n) x - x ^ (q ^ n)) < 1 := by
  first | exact @GlobalTheory.frob_pow_apply_sub_lt_one | exact GlobalTheory.frob_pow_apply_sub_lt_one | (intros; apply GlobalTheory.frob_pow_apply_sub_lt_one <;> assumption)
end _root_.GlobalTheory.T
