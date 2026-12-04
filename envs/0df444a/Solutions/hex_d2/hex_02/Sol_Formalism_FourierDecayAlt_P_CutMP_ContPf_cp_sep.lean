-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.ContPf.cp_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:21:09.075631+00:00
-- url     : https://prove2.me/submissions/ec63aa09-0039-4a9e-bba4-d705bfbed943

import Definitions.hex_c5.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPCont
import Definitions.hex_ce.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResGContDiffAt
import Definitions.hex_e9.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
import Definitions.hex_c9.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPContPf
import Theorems.hex_1f.hex_07.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPf_eS_comm
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.ContPf
variable {r : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
namespace Formalism.FourierDecayAlt.P.CutMP.ContPf
theorem _root_.solution (Y : ℂ) : Sep (aS (r := r) X Y) (eS X · 1) (eS X · 2) := by
  intro i j hij
  have hA : ∀ z : Module.End ℂ (WSm r X), Commute (eS X i 0) z → Commute (aS X Y i) z := fun z hz =>
    (Algebra.commute_algebraMap_left Y z).add_left hz
  have hA' : ∀ z : Module.End ℂ (WSm r X), Commute (eS X j 0) z → Commute z (aS X Y j) := fun z hz =>
    ((Algebra.commute_algebraMap_left Y z).add_left hz).symm
  refine ⟨hA _ (hA' _ (eS_comm i j hij 0 0).symm), hA _ (eS_comm i j hij 0 1), hA _ (eS_comm i j hij 0 2),
    eS_comm i j hij 1 1, eS_comm i j hij 1 2, eS_comm i j hij 2 2⟩
end Formalism.FourierDecayAlt.P.CutMP.ContPf
