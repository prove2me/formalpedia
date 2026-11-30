-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualStackedDegreeAlt_isLattice_748d63443f3d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:53:02.824879+00:00
-- url     : https://prove2.me/submissions/b77a41c2-6a87-4286-bb85-d9d3742ee5bb

import Mathlib
import Definitions.hex_34.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedDegree
import Definitions.hex_40.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualLatticeIndex
import Definitions.hex_e9.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopLatticeChange
import Definitions.hex_c9.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinesGenIndexTrans
import Definitions.hex_ef.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinesGenIndexDet
import Definitions.hex_31.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinesLatticeBasis
import Definitions.hex_c3.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinesIsLattice
import Definitions.hex_59.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedDegree
import Theorems.hex_ad.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_DualEmbBijective_proof_80ddea4cacea
import Theorems.hex_71.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_DualLatticeBasisExists_proof_9a89227d5e7b
import Theorems.hex_b4.hex_21.Thm_P2M_GroundTheory_Heights__Heights_DualTopLatticeChange_proof_2b8c651b3054
import Theorems.hex_aa.hex_01.Thm_P2M_GroundTheory_Heights__Heights_LinesGenIndexDet_proof_45e3ad0c112c
import Theorems.hex_45.hex_89.Thm_P2M_GroundTheory_Heights__Heights_LinesGenIndexTrans_proof_111d4bda05c6
import Theorems.hex_78.hex_af.Thm_P2M_GroundTheory_Heights__Heights_LinesIsLattice_proof_02d454bfaf2d
import Theorems.hex_0a.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_LinesLatticeBasis_proof_e1dc639893aa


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
open NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.DualStackedDegreeAlt
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
namespace GroundTheory.Heights₂.Heights.DualStackedDegreeAlt
theorem _root_.solution (F : HermLattice K i) : Submodule.IsLattice ℚ (F.lattice.restrictScalars ℤ) :=
  LinesIsLattice.proof K (Fin i) F.lattice (F.fg.restrictScalars) F.span_eq
end GroundTheory.Heights₂.Heights.DualStackedDegreeAlt
