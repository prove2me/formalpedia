-- Prove2me | solution 1 for GKSLClosureThermalRicci.qubit_gad_exact_limits
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:02:45.269008+00:00
-- url     : https://prove2.me/submissions/699e8f26-a5e0-4436-b03f-0f8079517fa9

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0

open GKSLClosureThermalRicci

theorem solution (p q g kn kd : Int) :
    let s := p + q
    let P (pv qv gv : Int) :=
      let sv := pv + qv
      8 * gv * sv * sv * kn * kn
      - 2 * sv * (8 * gv * gv + 6 * gv * sv + pv * qv) * kn * kd
      + (8 * gv * gv * (sv + 2 * qv) + 4 * gv * pv * (sv + 2 * qv) + pv * qv * sv) * kd * kd
    (P p q 0 = p * q * s * kd * (kd - 2 * kn)) ∧
    (P p 0 g = p * (2 * kn - kd) * (4 * g * p * kn - 4 * g * (2 * g + p) * kd)) ∧
    (P 0 q g = 4 * g * q * (2 * kn - 3 * kd) * (q * kn - 2 * g * kd)) := by
  refine ⟨by grind, by grind, by grind⟩
