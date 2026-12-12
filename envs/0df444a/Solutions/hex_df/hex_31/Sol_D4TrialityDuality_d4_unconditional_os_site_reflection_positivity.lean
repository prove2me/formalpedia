-- Prove2me | solution 1 for D4TrialityDuality.d4_unconditional_os_site_reflection_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:13:12.570913+00:00
-- url     : https://prove2.me/submissions/9f0c0d2f-21ee-4bfe-b813-f958c929f7ba

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

set_option maxRecDepth 200000
open D4TrialityDuality

theorem solution :
    (d4Triangles.filter (fun p => straddlesX0 [⟨0,0,0,0⟩, p.1, p.2])).length = 0 ∧
    (d4Squares.filter (fun p => sqMaxX0 p - sqMinX0 p == 2)).length = 12 ∧
    (d4Squares.filter (fun p =>
      (sqMaxX0 p - sqMinX0 p == 2) &&
      let pts := sqCenteredPts p
      setEqV4 pts (pts.map v4Ref0))).length = 12 ∧
    (d4Squares.filter (fun p =>
      (sqMaxX0 p - sqMinX0 p == 2) &&
      let pts := sqCenteredPts p
      !(setEqV4 pts (pts.map v4Ref0)))).length = 0 := by
  decide
