-- Prove2me | solution 1 for GlobalTheory.SgInf.FrameBound.det_upUni
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:34:42.456053+00:00
-- url     : https://prove2.me/submissions/7a1ff549-da21-4189-811b-554f9db66fab

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_9e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormLowerLe
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsLowerUnitriangularMulUpperTriangular
import Definitions.hex_ac.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingMinorInvariant
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_7e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsBisMore
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.LeadingMinorInv
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.FrameBound
namespace GlobalTheory.SgInf.FrameBound
theorem _root_.solution {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUpUni A) : A.det = 1 := by
  rw [det_of_upperTriangular (fun i j h => (hA i j).1 h)]
  exact Finset.prod_eq_one fun i _ => (hA i i).2 rfl
end GlobalTheory.SgInf.FrameBound
