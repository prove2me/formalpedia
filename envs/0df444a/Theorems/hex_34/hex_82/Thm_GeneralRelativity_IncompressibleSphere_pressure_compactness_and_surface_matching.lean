-- Prove2me | Theorems.hex_34.hex_82.Thm_GeneralRelativity_IncompressibleSphere_pressure_compactness_and_surface_matching
-- name    : GeneralRelativity.IncompressibleSphere.pressure_compactness_and_surface_matching
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T01:56:53.18297+00:00
-- url     : https://prove2.me/theorems/34823a1f-4cd2-4dcb-9d81-8216b06fc1e4
-- title:
--   Schwarzschild interior pressure, compactness, and surface matching
-- statement:
--   Consider Schwarzschild's constant-density fluid sphere with curvature radius $R_c$,
--   surface areal radius $R_a$, and density $\rho_0$. Assume $0<R_a<R_c$ and $\rho_0>0$.
--   Write $r_s=R_a^3/R_c^2$ and $\chi_a=\arcsin(R_a/R_c)$.
--
--   The pressure at $\chi_a$ is zero. The central pressure is positive exactly when
--   $r_s/R_a < 8/9$. The interior and exterior lapse-squared factors and radial
--   metric coefficients agree at $R_a$. The glued lapse-squared factor is
--   differentiable there with derivative $R_a/R_c^2$. The glued radial coefficient
--   is continuous there, and its one-sided derivatives differ.
--
--   The Lean model and component lemmas are by Philippe Kevorkian in PhysLib.
--   These junction results supply the boundary data for matching the fluid sphere
--   to its vacuum Schwarzschild exterior.
-- source:
--   https://github.com/BishopWolf/physlib/blob/8046e2b0cb30f5fa25306a69ff29e91ab5711f6b/PhyslibAlpha/Relativity/General/Schwarzschild/IncompressibleSphere.lean#L107-L120
--   https://github.com/BishopWolf/physlib/blob/8046e2b0cb30f5fa25306a69ff29e91ab5711f6b/PhyslibAlpha/Relativity/General/Schwarzschild/IncompressibleSphere.lean#L612-L616
--   https://github.com/BishopWolf/physlib/blob/8046e2b0cb30f5fa25306a69ff29e91ab5711f6b/PhyslibAlpha/Relativity/General/Schwarzschild/IncompressibleSphere.lean#L618-L635
--   https://github.com/BishopWolf/physlib/blob/8046e2b0cb30f5fa25306a69ff29e91ab5711f6b/PhyslibAlpha/Relativity/General/Schwarzschild/IncompressibleSphere.lean#L384-L390
--   https://github.com/BishopWolf/physlib/blob/8046e2b0cb30f5fa25306a69ff29e91ab5711f6b/PhyslibAlpha/Relativity/General/Schwarzschild/IncompressibleSphere.lean#L571-L587
--   https://github.com/BishopWolf/physlib/blob/8046e2b0cb30f5fa25306a69ff29e91ab5711f6b/PhyslibAlpha/Relativity/General/Schwarzschild/IncompressibleSphere.lean#L374-L382
--   https://github.com/BishopWolf/physlib/blob/8046e2b0cb30f5fa25306a69ff29e91ab5711f6b/PhyslibAlpha/Relativity/General/Schwarzschild/IncompressibleSphere.lean#L292-L305
--   https://github.com/BishopWolf/physlib/blob/8046e2b0cb30f5fa25306a69ff29e91ab5711f6b/PhyslibAlpha/Relativity/General/Schwarzschild/IncompressibleSphere.lean#L212-L219
--   https://github.com/BishopWolf/physlib/blob/8046e2b0cb30f5fa25306a69ff29e91ab5711f6b/PhyslibAlpha/Relativity/General/Schwarzschild/IncompressibleSphere.lean#L241-L264

import Definitions.hex_7d.hex_d3.Def_PhyslibSchwarzschildInterior

theorem GeneralRelativity.IncompressibleSphere.pressure_compactness_and_surface_matching (S : GeneralRelativity.IncompressibleSphere) :
    S.pressure S.chia = 0 ∧
    (0 < S.pressure 0 ↔ (9 / 8 : ℝ) * S.rs < S.Ra) ∧
    S.gttIn S.Ra = S.gttOut S.Ra ∧
    S.grrIn S.Ra = S.grrOut S.Ra ∧
    HasDerivAt S.gttGlue (S.Ra / S.Rc ^ 2) S.Ra ∧
    ContinuousAt S.grrGlue S.Ra ∧
    ¬ DifferentiableAt ℝ S.grrGlue S.Ra := by sorry
