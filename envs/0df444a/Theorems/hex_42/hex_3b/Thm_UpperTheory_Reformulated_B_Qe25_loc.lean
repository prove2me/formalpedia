-- Prove2me | Theorems.hex_42.hex_3b.Thm_UpperTheory_Reformulated_B_Qe25_loc
-- name    : UpperTheory.Reformulated.B.Qe25.loc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:11:49.993906+00:00
-- url     : https://prove2.me/theorems/423b2c0e-3075-403c-ab08-5a0027171f12
-- title:
--   Qe25: loc
-- statement:
--   The Qe25 construction uses the loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AlgebraSmulCommClassComplex.lean#L126-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AlgebraSmulCommClassComplex.lean#L126-L166

import Mathlib
import Definitions.hex_6d.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AlgebraSmulCommClassComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qe25.loc :
    ∀ {X : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X] {k r : ℕ} (Φ : (Fin r → ℂ) → X)
      (U : Set (Fin r → ℂ)) (c : Fin r → ℂ),
      IsOpen U →
        U ⊆ UpperTheory.Reformulated.B.Qe25.OmX r →
          c ∈ U →
            ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun (c' : Fin r → ℂ) ↦ UpperTheory.Reformulated.B.Qe25.gaugeF k r c' • Φ c') U →
              ∃ φ ∈ UpperTheory.Reformulated.B.Qe25.WSm r X,
                Φ =ᶠ[nhds c] φ ∧
                  (fun (c' : Fin r → ℂ) ↦ UpperTheory.Reformulated.B.Qe25.gaugeF k r c' • Φ c') =ᶠ[nhds c] fun (c' : Fin r → ℂ) ↦
                    UpperTheory.Reformulated.B.Qe25.gaugeF k r c' • φ c' := by sorry
