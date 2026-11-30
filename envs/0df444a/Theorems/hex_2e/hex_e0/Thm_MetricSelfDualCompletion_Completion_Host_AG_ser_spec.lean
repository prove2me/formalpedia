-- Prove2me | Theorems.hex_2e.hex_e0.Thm_MetricSelfDualCompletion_Completion_Host_AG_ser_spec
-- name    : MetricSelfDualCompletion.Completion.Host.AG.ser_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:11:40.104638+00:00
-- url     : https://prove2.me/theorems/2ee0b823-8338-5cee-a6f6-e6dbda32d080
-- title:
--   Taylor series at good points solve the tower equations
-- statement:
--   The Taylor series of the tower coordinates at a good point satisfy the tower equations.
--
--   Let $h\ge0$ and let $p=(p_0,\dots,p_h)$ be a good point of the height-$h$ second Garcia–Stichtenoth tower over $\mathbb F_{256}$ ($q=16$). Define power series in the local parameter $s=x_0-p_0$ by
--   $$\sigma_0=p_0+s,\qquad \sigma_{i+1}=\text{the root of }Y^{16}+Y=\varphi(\sigma_i)\text{ with constant term }p_{i+1},$$
--   where $\varphi(y)=y^{16}(y^{15}+1)^{-1}$ (these are `ser p i`). Then:
--
--   1. $\sigma_i(0)=p_i$ for $0\le i\le h$;
--   2. $\sigma_{i+1}^{16}+\sigma_{i+1}=\varphi(\sigma_i)$ for $0\le i<h$.
--
--   So $(\sigma_0,\dots,\sigma_h)$ is a solution of the defining equations $x_{i+1}^{16}+x_{i+1}=x_i^{16}/(x_i^{15}+1)$ of the tower in $\mathbb F_{256}[[s]]$ that passes through $p$. It therefore defines the Taylor embedding of the function field at the rational place over $p$, which is used to evaluate functions, and in particular the explicit generators $x_0^iC(x_0^jm_a)$, at good points.
-- source:
--   Garcia–Stichtenoth, J. Number Theory 61 (1996) 248–273, second tower over F_{q^2} with q=16: x_{i+1}^q + x_{i+1} = x_i^q/(x_i^{q-1}+1); completion at a rational place (Stichtenoth, Algebraic Function Fields and Codes, §4.2)

import Mathlib
import Definitions.hex_dc.hex_12.Def_MetricSelfDualCompletion_Completion_Host_AGRows

namespace MetricSelfDualCompletion.Completion.Host.AG
open QEC.Coding
theorem ser_spec (h : ℕ) (P : Pt h) :
    (∀ i : Fin (h + 1), PowerSeries.constantCoeff (ser P.1 i) = P.1 i) ∧
    ∀ i : Fin h, ser P.1 ((i : ℕ) + 1) ^ 16 + ser P.1 ((i : ℕ) + 1) = phiS (ser P.1 i) := by sorry
end MetricSelfDualCompletion.Completion.Host.AG
