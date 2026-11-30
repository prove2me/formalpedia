-- Prove2me | solution 1 for NRR.Config.continuous_pts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:27:02.258037+00:00
-- url     : https://prove2.me/submissions/eaef8f47-ee7f-4b08-ae98-6f48dd86aa66

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace

set_option autoImplicit true
open NRR
open NRR
open NRR.Config
namespace NRR.Config
theorem _root_.solution {n : ℕ} : Continuous fun s : Config n => s.pts :=
  continuous_induced_dom
end NRR.Config
