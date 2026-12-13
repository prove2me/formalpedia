-- Prove2me | Theorems.hex_20.hex_72.Thm_ElliottHalberstam_fourier_perronFun
-- name    : ElliottHalberstam.fourier_perronFun
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:59:41.836095+00:00
-- url     : https://prove2.me/theorems/20725d94-2083-531f-a1a5-350b6891333a
-- title:
--   The Fourier transform of the Perron weight
-- statement:
--   For $c > 0$ let $f_c(v) = e^{-cv} - e^{-(c+1)v}$ for $v \ge 0$ and $f_c(v) = 0$ for $v < 0$ (`perronFun`). Then
--   $$\hat f_c(\xi) = \int_{\mathbb{R}} f_c(v)\,e^{-2\pi i v\xi}\,dv = \frac{1}{(c + 2\pi i\xi)(c + 1 + 2\pi i\xi)}.$$
--
--   _Role:_ identifies the kernel of the smoothed Perron formula.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/PerronKernel.lean#L59-L88

import Mathlib
import Definitions.hex_b1.hex_b6.Def_EH_PerronKernel

open MeasureTheory Complex Real Set Filter FourierTransform
open ElliottHalberstam

theorem ElliottHalberstam.fourier_perronFun {c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    𝓕 (perronFun c) ξ = perronKernel c ξ := by sorry
