-- Prove2me | Theorems.hex_2d.hex_95.Thm_RSSD_RLM_dir_green
-- name    : RSSD.RLM.dir_green
-- status  : Open
-- author  : @もち
-- created : 2026-12-13T13:13:53.17617+00:00
-- url     : https://prove2.me/theorems/2d95bb68-361c-5621-9c49-de85e0a42724
-- title:
--   Step RLM.dir_green in the proof of dirichlet_unique_upper
-- statement:
--   Green identity for the Dirichlet problem: the flux of `conj w ∇w - w ∇ conj w` through
--   `Γ_H` balances the side terms.
--
--   Intermediate lemma in the proof of uniqueness for the Dirichlet problem for the Helmholtz equation above a rough surface, with hypotheses and conclusion exactly as in the Lean statement `dir_green (hw : ∀ s, w (gpt f s) = 0) (a b H : ℝ) (hab : a ≤ b) (hHf : fsup f < H) : (∫ y in f b..H, GF (fun y => conj (w y)) w (pt 1 0) (pt b y)) - (∫ y in f a..H, GF (fun y => conj (w y)) w (pt 1 0) (pt a y)) + (∫ s in a..b, GF (fun y => conj (w y)) w (pt 0 1) (pt s H)) = 0 `. All objects are those of the module RSSD_core and RoughSurfaceScattering.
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

theorem dir_green (hw : ∀ s, w (gpt f s) = 0) (a b H : ℝ) (hab : a ≤ b) (hHf : fsup f < H) :
    (∫ y in f b..H, GF (fun y => conj (w y)) w (pt 1 0) (pt b y)) -
      (∫ y in f a..H, GF (fun y => conj (w y)) w (pt 1 0) (pt a y)) +
      (∫ s in a..b, GF (fun y => conj (w y)) w (pt 0 1) (pt s H)) = 0 := by sorry

end dir

end RLM

end

































end RSSD
