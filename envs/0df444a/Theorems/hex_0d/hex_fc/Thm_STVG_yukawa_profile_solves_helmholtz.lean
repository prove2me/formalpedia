-- Prove2me | Theorems.hex_0d.hex_fc.Thm_STVG_yukawa_profile_solves_helmholtz
-- name    : STVG.yukawa_profile_solves_helmholtz
-- status  : Proved
-- author  : @LG
-- created : 2026-12-01T09:39:54.383607+00:00
-- url     : https://prove2.me/theorems/0dfcd43f-6f22-5471-a2e1-33b7e1c42864
-- title:
--   Yukawa profile solves the radial Helmholtz equation
-- statement:
--   Under the source-free, static, spherically symmetric weak-field assumptions with vector self-interaction neglected, the temporal vector profile is \(\phi_0(r)=-\beta e^{-\mu r}/r\). For every real amplitude \(\beta\), mass parameter \(\mu\), and radius \(r>0\), it satisfies \(\phi_0''(r)+(2/r)\phi_0'(r)-\mu^2\phi_0(r)=0\). The punctured radial domain excludes the singular source point.
-- source:
--   Moffat (2006), §3, Eqs. (47)–(49), https://arxiv.org/abs/gr-qc/0506021v7.

import Definitions.hex_d7.hex_f0.Def_STVG_weak_field

namespace STVG

theorem yukawa_profile_solves_helmholtz (β μ r : ℝ) (hr : 0 < r) :
    radialHelmholtzResidual μ (yukawaProfile β μ) r = 0 := by
  sorry

end STVG
