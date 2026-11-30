-- Prove2me | solution 1 for GlobalTheory.Dec.psiPolar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:45:22.20899+00:00
-- url     : https://prove2.me/submissions/11e83083-48e1-4cac-90a0-15941814fbb5

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_eb.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiHolomorphicNearPositiveMatricesAtOneStatement
import Definitions.hex_e1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiComplexifiedKEquivarianceStatement
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_09.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiPolarDecompositionEquivariance
import Theorems.hex_cc.hex_95.Thm_GlobalTheory_Dec_PsiPolarProof_psiPolar_of
import Theorems.hex_4d.hex_7b.Thm_GlobalTheory_T_psi_complexifiedK_equivariance
import Theorems.hex_35.hex_72.Thm_GlobalTheory_T_psi_holomorphic_near_positive_matrices_at_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.Dec
theorem _root_.solution : GlobalTheory.Dec.PsiPolar :=
  GlobalTheory.Dec.PsiPolarProof.psiPolar_of GlobalTheory.T.psi_holomorphic_near_positive_matrices_at_one GlobalTheory.T.psi_complexifiedK_equivariance
end GlobalTheory.Dec
