-- Prove2me | Theorems.hex_15.hex_b3.Thm_RSSD_RLM_dir_rellich
-- name    : RSSD.RLM.dir_rellich
-- status  : Open
-- author  : @もち
-- created : 2026-12-13T13:13:53.109125+00:00
-- url     : https://prove2.me/theorems/15b3a3fb-9e9c-5d4e-9a8d-0f71257f2903
-- title:
--   Step RLM.dir_rellich in the proof of dirichlet_unique_upper
-- statement:
--   Rellich identity for the Dirichlet problem: with `N = ∂₂w` on `Γ`,
--   `∫_a^b (1+f'²)|N|² = (side terms) + ∫_a^b (|∂₂w|² - |∂₁w|² + k²|w|²)` on `Γ_H`.
--
--   Intermediate lemma in the proof of uniqueness for the Dirichlet problem for the Helmholtz equation above a rough surface, with hypotheses and conclusion exactly as in the Lean statement `dir_rellich (hw : ∀ s, w (gpt f s) = 0) (a b H : ℝ) (hab : a ≤ b) (hHf : fsup f < H) : ∫ s in a..b, ((1 + deriv f s ^ 2 : ℝ) : ℂ) * (Dw (gpt f s) (pt 0 1) * conj (Dw (gpt f s) (pt 0 1))) = (∫ y in f b..H, RP (fun y => conj (w y)) w (pt b y)) - (∫ y in f a..H, RP (fun y => conj (w y)) w (pt a y)) + ∫ s in a..b, RQ k (fun y => conj (w y)) w (pt s H) `. All objects are those of the module RSSD_core and RoughSurfaceScattering.
-- source:
--   Internal decomposition of the proof of dirichlet_unique_upper (after Chandler-Wilde and Zhang, SIAM J. Appl. Math. 58 (1998)).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Definitions.hex_6d.hex_71.Def_RSSD_core

namespace RSSD










section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM



























section dir
variable (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (w : R2 → ℂ) (h : ℝ) (hh : fsup f < h)
  (Dw : R2 → (R2 →L[ℝ] ℂ)) (hc : ContDiffOn ℝ 2 w (Dplus f)) (hb : IsBC1On (stripPlus f h) w Dw)
  (hH : IsHelmholtzOn (Dplus f) k w)







include hf hh hc hb hH in

theorem dir_rellich (hw : ∀ s, w (gpt f s) = 0) (a b H : ℝ) (hab : a ≤ b) (hHf : fsup f < H) :
    ∫ s in a..b, ((1 + deriv f s ^ 2 : ℝ) : ℂ) * (Dw (gpt f s) (pt 0 1) * conj (Dw (gpt f s) (pt 0 1))) =
      (∫ y in f b..H, RP (fun y => conj (w y)) w (pt b y)) -
      (∫ y in f a..H, RP (fun y => conj (w y)) w (pt a y)) +
      ∫ s in a..b, RQ k (fun y => conj (w y)) w (pt s H) := by sorry


end dir

end RLM

end

































end RSSD
