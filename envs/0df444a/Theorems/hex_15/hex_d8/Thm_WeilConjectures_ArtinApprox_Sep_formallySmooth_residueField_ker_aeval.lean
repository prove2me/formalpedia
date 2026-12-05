-- Prove2me | Theorems.hex_15.hex_d8.Thm_WeilConjectures_ArtinApprox_Sep_formallySmooth_residueField_ker_aeval
-- name    : WeilConjectures.ArtinApprox.Sep.formallySmooth_residueField_ker_aeval
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:38.215888+00:00
-- url     : https://prove2.me/theorems/15d8720e-6899-51ae-ab74-b5a430125d9f
-- title:
--   The residue field of the ideal of a formal solution is formally smooth
-- statement:
--   For $\hat y\in K[[x]]^\tau$, let $P$ be the kernel of $K[x\sqcup y]\to K[[x]]$, $y\mapsto\hat y$ (a prime). Then $\kappa(P)$ is formally smooth over $K$.
-- source:
--   G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Remark 2.7 ii), p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8a.hex_a1.Def_WeilConjectures_ArtinApprox_SepSmooth

open WeilConjectures WeilConjectures.ArtinApprox
open WeilConjectures.ArtinApprox.Sep
open IsLocalRing MvPolynomial
universe u v
variable {K : Type u} [Field K] {σ : Type v} {τ : Type*} [Fintype σ] [Fintype τ]

theorem WeilConjectures.ArtinApprox.Sep.formallySmooth_residueField_ker_aeval (ŷ : τ → MvPowerSeries σ K) :
    Algebra.FormallySmooth K (ResidueField (Localization.AtPrime (kerAeval ŷ))) := by sorry
