-- Prove2me | solution 1 for PNPMission.zwick_analytic_bound
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T13:32:07.345996+00:00
-- url     : https://prove2.me/submissions/8b8983d3-f581-45bc-9dc3-62fc3babdca6

import Definitions.hex_14.hex_9d.Def_PNPMission_SDP_ZwickAnalyticBound
open Real PNPMission.Zwick

theorem solution : AnalyticBound (979/1000) (4543/5000) :=
  PNPMission.Zwick.analytic_bound
