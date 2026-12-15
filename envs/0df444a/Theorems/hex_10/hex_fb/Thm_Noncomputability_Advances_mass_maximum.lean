-- Prove2me | Theorems.hex_10.hex_fb.Thm_Noncomputability_Advances_mass_maximum
-- name    : Noncomputability.Advances.mass_maximum
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:14:16.40604+00:00
-- url     : https://prove2.me/theorems/10fb9ee3-f32e-5351-a67a-0b5f526f3ff2
-- title:
--   A pure block input attains the leading output eigenvalue mass
-- statement:
--   Let $N$ be a finite-dimensional channel. Fix a real $R$ and an integer $n\ge1$, and put $K_n=2^{\max(0,\lfloor nR\rfloor)}$. Let $\lambda_j(v)$ be the eigenvalues, in decreasing order and with zero padding, of the output of $N^{\otimes n}$ on a pure input $v$. Let $\omega_n(R)$ denote the supremum of the leading $K_n$ eigenvalue mass over such inputs. Then
--
--   $$
--   \omega_n(R)=\max_{\|v\|=1}\sum_{j=1}^{K_n}\lambda_j(v).
--   $$
--
--   A single pure vector on the whole block realizes the optimum. This gives a spectral optimizer for the decoding bounds.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, truncation formula, lines 1956–1964.

import Definitions.hex_66.hex_80.Def_NCInterfaces
open Noncomputability Noncomputability.Advances
open Nonadditivity Entropy Channels RegularizedHolevo
open scoped Matrix

theorem Noncomputability.Advances.mass_maximum (T : Channel) (R : ℝ) (n : ℕ) :
    let N := positiveTensorPower T.kraus n
    IsGreatest {x : ℝ | ∃ (v : PositiveTensorIndex (Fin T.input) n → ℂ)
      (hv : ∑ i, Complex.normSq (v i) = 1)
      (s : Finset (PositiveTensorIndex (Fin T.output) n)),
      s.card ≤ rankBudget R n ∧ x = ∑ i ∈ s, (N.output (pureState v hv)).weights i}
      (overlap T R n) := by sorry
