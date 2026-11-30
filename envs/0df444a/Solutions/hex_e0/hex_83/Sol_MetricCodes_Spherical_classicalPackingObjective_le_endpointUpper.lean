-- Prove2me | solution 1 for MetricCodes.Spherical.classicalPackingObjective_le_endpointUpper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-19T11:36:32.916513+00:00
-- url     : https://prove2.me/submissions/e1ebeede-659a-415b-92cb-f939417fe29e

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
import Theorems.hex_50.hex_21.Thm_MetricCodes_classicalThreshold_pos
import Theorems.hex_71.hex_11.Thm_MetricCodes_Spherical_sphericalEntropy_lower_logb_add_fraction
import Theorems.hex_32.hex_08.Thm_MetricCodes_Spherical_classical_geometric_logarithm_cancellation
import Theorems.hex_c9.hex_8f.Thm_MetricCodes_Spherical_classicalThreshold_fraction_eq

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
open MetricCodes
open MetricCodes.Spherical
noncomputable section
open Filter Topology
open scoped Topology
namespace MetricCodes.Spherical
theorem _root_.solution
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    classicalPackingObjective s ≤ classicalEndpointUpper s := by
  have ha := MetricCodes.classicalThreshold_pos hs hs'
  have hentropy := sphericalEntropy_lower_logb_add_fraction ha
  have hcancel := classical_geometric_logarithm_cancellation hs hs'
  have hfraction := classicalThreshold_fraction_eq hs hs'
  unfold classicalPackingObjective classicalEndpointUpper
  rw [← hfraction]
  linarith
end MetricCodes.Spherical
