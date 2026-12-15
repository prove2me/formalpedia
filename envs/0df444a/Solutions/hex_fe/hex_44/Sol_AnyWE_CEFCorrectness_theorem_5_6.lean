-- Prove2me | solution 1 for AnyWE.CEFCorrectness.theorem_5_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T19:09:06.268593+00:00
-- url     : https://prove2.me/submissions/0856d115-c94e-458b-9766-abca935c049f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_92.hex_68.Def_AnyWE_CEFCorrectness_Sampler
import Theorems.hex_ad.hex_8e.Thm_AnyWE_CEFCorrectness_theorem_5_6_k2
import Theorems.hex_73.hex_cc.Thm_AnyWE_CEFCorrectness_theorem_5_6_kge3

set_option autoImplicit false

theorem solution (k : ℕ) (hk : 2 ≤ k) : ∃ p : Polynomial ℕ,
    ∀ (m t s ℓ q : ℕ), 1 ≤ m → 1 ≤ t → 1 ≤ s → 1 ≤ ℓ → 1 ≤ q →
      ∀ ϵ : ℝ, 0 < ϵ → ϵ < 1 →
      ∀ (n a o : ℕ) (Gen₀ Gen₁ : AnyWE.CEFCorrectness.SamplerAt n a o),
        AnyWE.CEFCorrectness.PEFIndistAt k m t s ℓ ϵ Gen₀ Gen₁ →
      ∀ (F : AnyWE.CEFCorrectness.Circuit n o) (efp : List (Finset AnyWE.CEFCorrectness.Formula)),
        AnyWE.CEFCorrectness.IsEFProof k (Gen₁.corrAssertion F .proper) efp →
          AnyWE.CEFCorrectness.derivLength efp ≤ q →
        (0 : ℝ) < 1 / ϵ - ((p.eval (t + n) : ℕ) : ℝ) * ((max s (2 ^ ℓ) : ℕ) : ℝ) →
        ∃ cs : List (Finset AnyWE.CEFCorrectness.Formula),
          AnyWE.CEFCorrectness.IsPEFProof k
            (p.eval (t + q + n + F.size) * (max s (2 ^ ℓ)) ^ 2)
            (p.eval (t + q + n + F.size) * max s (2 ^ ℓ)) ℓ
            (1 / (1 / ϵ - ((p.eval (t + n) : ℕ) : ℝ) * ((max s (2 ^ ℓ) : ℕ) : ℝ)))
            (Gen₀.corrAssertion F .random) cs := by
  by_cases hk2 : k = 2
  · subst k
    exact AnyWE.CEFCorrectness.theorem_5_6_k2 hk
  · have hk3 : 3 ≤ k := by omega
    exact AnyWE.CEFCorrectness.theorem_5_6_kge3 k hk3
