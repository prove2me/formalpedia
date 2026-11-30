-- Prove2me | solution 1 for GlobalTheory.ConjAutProps.det_aut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:57:34.636641+00:00
-- url     : https://prove2.me/submissions/7e647e59-b546-4d65-80d3-55429dabfb70

import Mathlib
import Definitions.hex_55.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_SymplecticTensorMeasures
import Definitions.hex_df.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegralTransport
import Definitions.hex_e4.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousConjA
import Theorems.hex_23.hex_d3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticTensorMeasures_ConjIsom_mt_aut
import Theorems.hex_d4.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticTensorMeasures_cA_cA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures (cE cE_cE cA_inc cA_cA ConjIsom conj_map_mem_unitaryGroup)
open GlobalTheory.LocWCompare
open scoped TensorProduct
open GlobalTheory GlobalTheory.ConjAutProps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
namespace GlobalTheory.ConjAutProps
theorem _root_.solution (s : ConjIsom V) (g : GA D V) : (mt V (s.aut g)).det = cA D (mt V g).det := by
  have h1 : s.PA.val.det * (s.PA⁻¹).val.det = 1 := by
    rw [← det_mul, s.PA.mul_inv, det_one]
  have h2 : (cM (mt V g)).det = cA D (mt V g).det := ((cA D).map_det _).symm
  rw [s.mt_aut, det_mul, det_mul, h2, mul_right_comm, h1, one_mul]
end GlobalTheory.ConjAutProps
