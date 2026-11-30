-- Prove2me | solution 1 for MetricTSPSublinear.claim_8_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:09:08.782862+00:00
-- url     : https://prove2.me/submissions/e724fd01-5b83-4675-9b3d-afd030ed3965

import Mathlib
import Definitions.hex_79.hex_dc.Def_MTSPR_MATH2

open scoped Classical

theorem solution {N : ℕ} (L : ℕ) (b : Fin (N + 1) → ℝ) (g₁ g₂ : ℕ) (hb0 : ∀ z, 0 ≤ b z)
    (a : Fin (N + 1) → ℝ) (hba : ∀ z, b z ≤ a z) (r : ℝ)
    (hlen₁ : MTSPRC.ps a g₁ ≤ 6 * r) (hlen₂ : MTSPRC.ps a L - MTSPRC.ps a g₂ ≤ 6 * r)
    (hund₁ : 3 * r ≤ MTSPRC.ps b g₁) (hund₂ : 3 * r ≤ MTSPRC.ps b L - MTSPRC.ps b g₂) (pv av : ℕ)
    (hfar : ¬ (MTSPRC.ps a pv ≤ 6 * r ∨ MTSPRC.ps a L - MTSPRC.ps a pv ≤ 6 * r))
    (halign : |MTSPRC.ps b av - MTSPRC.ps b pv| ≤ r) :
    g₁ < pv ∧ pv < g₂ ∧ 3 * r ≤ MTSPRC.ps b pv ∧ 3 * r ≤ MTSPRC.ps b L - MTSPRC.ps b pv ∧
      2 * r ≤ MTSPRC.ps b av ∧ 2 * r ≤ MTSPRC.ps b L - MTSPRC.ps b av :=
  MTSPRC.claim_8_9 L b g₁ g₂ hb0 a hba r hlen₁ hlen₂ hund₁ hund₂ pv av hfar halign
