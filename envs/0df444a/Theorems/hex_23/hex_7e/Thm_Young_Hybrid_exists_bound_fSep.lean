-- Prove2me | Theorems.hex_23.hex_7e.Thm_Young_Hybrid_exists_bound_fSep
-- name    : Young.Hybrid.exists_bound_fSep
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:22:26.801001+00:00
-- url     : https://prove2.me/theorems/237eea30-a641-5795-ba39-8d9ba295a57f
-- title:
--   |D^j fSep| <= C (1 + |s|)^4
-- statement:
--   **$\|D^j fSep\| \le  C (1 + |s|)^4$** for $j \le  4$, uniformly in $R > 0$ and $0 \le  Re s \le  2$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Separation`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Separation.lean#L549-L636

import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.exists_bound_fSep {v ω₀ : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hvs : tsupport v ⊆ Icc (1 / 2) 8)
    (hω₀ : ContDiff ℝ ∞ ω₀) (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2 → ∀ j ≤ 4, ∀ z,
      ‖iteratedFDeriv ℝ j (fSep v ω₀ R s) z‖ ≤ C * (1 + ‖s‖) ^ 4 := by sorry
