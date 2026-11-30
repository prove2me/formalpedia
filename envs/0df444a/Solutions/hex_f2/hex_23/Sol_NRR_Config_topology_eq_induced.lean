-- Prove2me | solution 1 for NRR.Config.topology_eq_induced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:10:55.772871+00:00
-- url     : https://prove2.me/submissions/2559f9a9-f52d-418c-b663-1378ce18ca67

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace

set_option autoImplicit true
open NRR
open NRR
open NRR.Config
namespace NRR.Config
theorem _root_.solution (n : ℕ) :
    (inferInstance : TopologicalSpace (Config n)) =
      TopologicalSpace.induced Config.pts inferInstance := rfl
end NRR.Config
