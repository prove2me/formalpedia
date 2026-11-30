-- Prove2me | solution 1 for Formalism.H.dualDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T00:51:42.560831+00:00
-- url     : https://prove2.me/submissions/818bf9ed-f082-491a-8ace-aeb12a33f207

import Definitions.hex_0d.hex_d7.Def_Formalism_LatticeTheta_LatticeThetaProofs_Assembly
import Definitions.hex_62.hex_a1.Def_Formalism_LatticeTheta_LatticeThetaProofs_LatticeSummableDecay
import Definitions.hex_2e.hex_bb.Def_Formalism_LatticeTheta_LatticeThetaProofs_Periodization
import Definitions.hex_1a.hex_ef.Def_Formalism_LatticeTheta_LatticeThetaProofs_UnfoldCoeff
import Definitions.hex_01.hex_25.Def_Formalism_LatticeTheta_LatticeThetaProofs_LatticeFourierSeries
import Definitions.hex_ef.hex_0f.Def_Formalism_LatticeTheta_LatticeThetaProofs_GaussSchwartz
import Definitions.hex_fa.hex_74.Def_Formalism_LatticeTheta_LatticeThetaProofs_DualLattice
import Definitions.hex_93.hex_03.Def_Formalism_LatticeTheta_LatticeThetaProofs_CovolumeDual
import Definitions.hex_4d.hex_e4.Def_Formalism_LatticeTheta_ThetaShiftInversion
import Theorems.hex_26.hex_d1.Thm_Formalism_H_dualLattice_dual_span_eq
import Theorems.hex_19.hex_ca.Thm_Formalism_H_exists_basis_span_eq
import Theorems.hex_51.hex_5a.Thm_P2M_Formalism_H_inner__isSymm_d7d5f164fe07


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.H
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
namespace Formalism.H
theorem _root_.solution : DualDual V := by
  intro Λ _ _
  obtain ⟨ι, _, _, e, he⟩ := exists_basis_span_eq Λ
  rw [← he, dualLattice_dual_span_eq e, dualLattice_dual_span_eq,
    LinearMap.BilinForm.dualBasis_dualBasis _ innerₗ_isSymm]
end Formalism.H
