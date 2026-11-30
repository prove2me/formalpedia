-- Prove2me | Theorems.hex_2d.hex_5b.Thm_O3_anchor_of_cap_acceptance
-- name    : O3.anchor_of_cap_acceptance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:33:13.103802+00:00
-- url     : https://prove2.me/theorems/2d5bdd99-c934-4e94-ad63-0453a0071c4e
-- title:
--   O3: anchor of cap acceptance
-- statement:
--   Everything in the anchor conclusion after the analytic descent implication:
--   the concrete loop terminates, uses at most `cap+1` probes, returns exact data,
--   and satisfies both scale and radius certificates.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Anchor.lean#L302-L342
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Anchor.lean#L302-L342

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_15.hex_ca.Def_O3_Anchor
set_option autoImplicit true
open O3

theorem O3.anchor_of_cap_acceptance {d : ℕ} {p L R : ℝ} (hp : 1 < p)
    (oracle : PairOracle d) (cfg : AnchorConfig d)
    (hM₀ : 0 < cfg.M₀) (hM₀L : cfg.M₀ ≤ L)
    (hbase : cfg.f₀ = oracle.value cfg.x₀)
    (hconv : FirstOrderConvex oracle.value oracle.gradient)
    (xstar : Vec d) (hmin : ∀ x, oracle.value xstar ≤ oracle.value x)
    (hG : cfg.G = lpNorm (conjugateExponent p) (oracle.gradient cfg.x₀))
    (hGpos : 0 < cfg.G) (hR : lpNorm p (xstar - cfg.x₀) ≤ R)
    (hcapPass :
      let cap := anchorScaleCap cfg.M₀ L hM₀
      let D := anchorRadius cfg.G cfg.M₀ cap
      let y := anchorProbePoint cfg.q cfg.x₀ cfg.g₀ cfg.G cfg.M₀ cap
      oracle.value y ≤ cfg.f₀ - cfg.G * D / 2) :
    ∃ result,
      runAnchor oracle cfg (anchorScaleCap cfg.M₀ L hM₀ + 1) 0 [] = some result ∧
      result.acceptedScale < 2 * L ∧
      result.acceptedRadius ≤ 2 * R ∧
      result.observations.length ≤ anchorScaleCap cfg.M₀ L hM₀ + 1 ∧
      TraceExact oracle result.observations := by sorry
