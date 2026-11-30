-- Prove2me | Theorems.hex_3c.hex_5e.Thm_QuarticGauss390_EigenBound_gaussian_quadMoments_sq_le
-- name    : QuarticGauss390.EigenBound.gaussian_quadMoments_sq_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:04:01.630503+00:00
-- url     : https://prove2.me/theorems/3c5ebcfd-b0c2-5c94-9a8f-ce7444bc44c2
-- title:
--   $\|\mu^g\|^2\le n$ for Gaussian states
-- statement:
--   **Quadratic moments of a Gaussian state.** Let $|g\rangle$ be a pure Gaussian state of a CAR system $c_0,\dots,c_{2n-1}$ on $\mathcal H=\mathbb C^{2^n}$, and let $\mu^g=(\langle g|q_p|g\rangle)_{p\in E}$ be its vector of quadratic moments, where $E=\{(i,j):i<j\}$ and $q_{ij}=i\,c_ic_j$. Then
--
--   $$\|\mu^g\|^2=\sum_{i<j}\langle g|\,i c_ic_j\,|g\rangle^2\le n .$$
--
--   In the paper this is part of the covariance characterization (2.9), $\|\mu^g\|^2=\tfrac12\|\Gamma^g\|_F^2=n$ with $\Gamma^g$ the covariance matrix of Definition 2.5; the inequality is what the proof of (4.5) in Lemma 4.2 uses, through $(\mu^g)^{\mathsf T}A\mu^g\le n\|A\|_{\mathrm{op}}$.
-- source:
--   Parekh, Improved classical optimization of fermionic Hamiltonians beyond Gaussian states, STOC 2027 submission #390, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/390.pdf, p.8, eq. (2.9); used in proof of Lemma 4.2, p.15

import Mathlib
import Definitions.hex_e4.hex_8a.Def_QuarticGauss390_EigenBound_CAR
import Definitions.hex_f5.hex_a3.Def_QuarticGauss390_EigenBound_Gaussian
import Definitions.hex_63.hex_13.Def_QuarticGauss390_EigenBound_Moments

open Matrix

namespace QuarticGauss390.EigenBound

theorem gaussian_quadMoments_sq_le {n : ℕ} (C : CAR n) (g : Vec n) (hg : IsGaussian C g) :
    ∑ p : Pair n, quadMoments C (pureProj g) p ^ 2 ≤ n := by sorry

end QuarticGauss390.EigenBound
