-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HeightAsIntersection_of_orbit_parts_9a4818756f81
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:33:24.147299+00:00
-- url     : https://prove2.me/submissions/4f2322fa-c0f0-4cc3-b0ec-4413bf55544a

import Mathlib
import Definitions.hex_27.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightAssembly
import Definitions.hex_90.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitDivVertical
import Definitions.hex_7c.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitFiniteSum
import Definitions.hex_4e.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitArchSum
import Definitions.hex_f4.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_PPtsIntegralPoints
import Definitions.hex_76.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightAssemblyFull
import Theorems.hex_75.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_OrbitArchSum_of_conjSum_4663557be194
import Theorems.hex_2f.hex_67.Thm_P2M_GroundTheory_Heights__Heights_HeightAsIntersection_of_parts_250aa90000b0
import Theorems.hex_b0.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_HeightAsIntersection_proof_9d47be4786fd
import Theorems.hex_13.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HeightRecR_proof_a841a96c8521
import Theorems.hex_87.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_OrbitArchSum_proof_14c23807f426
import Theorems.hex_72.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_OrbitDivVertical_proof_66147d14edd8
import Theorems.hex_3d.hex_af.Thm_P2M_GroundTheory_Heights__Heights_OrbitFiniteSum_proof_20ad3bfa0b43


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial ReciprocityTheory.ChartRestriction.G
namespace GroundTheory.Heights₂.Heights
namespace HeightAsIntersection
theorem _root_.solution (hD : OrbitDegreeRatio.Statement)
    (hL : OrbitLocalSum.Statement) (hZ : OrbitCenterZero.Statement)
    (hB : OrbitConjSum.Statement) : HeightAsIntersection.Statement :=
  HeightAsIntersection.of_parts OrbitDivVertical.proof (OrbitFiniteSum.proof hD hL hZ)
    (OrbitArchSum.of_conjSum hB)
end HeightAsIntersection
end GroundTheory.Heights₂.Heights
