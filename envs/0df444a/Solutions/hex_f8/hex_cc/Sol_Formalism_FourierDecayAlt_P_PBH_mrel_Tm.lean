-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.mrel_Tm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:06:58.760214+00:00
-- url     : https://prove2.me/submissions/cd0197be-cbbf-406d-a0ec-cc9173e96669

import Definitions.hex_9f.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftVectorZeroBlock
import Definitions.hex_3b.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MrelConjTranspose
import Theorems.hex_73.hex_9c.Thm_Formalism_FourierDecayAlt_P_PBH_rel_add
import Theorems.hex_09.hex_c2.Thm_Formalism_FourierDecayAlt_P_PBH_rel_neg
import Theorems.hex_e0.hex_a5.Thm_Formalism_FourierDecayAlt_P_PBH_rel_zero
import Theorems.hex_03.hex_7a.Thm_Formalism_FourierDecayAlt_P_PBH_rel_algebraMap
import Theorems.hex_8e.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_ci


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ}
variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
variable {T : V →ₗ[ℂ] V'}
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution (Y : ℂ) {p c ci : Pr V} {p' c' ci' : Pr V'} (hp : Rel T p p') (hc : Rel T c c') (hci : Rel T ci ci') :
    MRel T (Formalism.YangianSpanCharacter.T.Tm Y p c ci) (Formalism.YangianSpanCharacter.T.Tm Y p' c' ci') := by
  intro a b
  fin_cases a <;> fin_cases b
  · exact rel_add (rel_algebraMap Y) hp
  · exact rel_neg hc
  · exact hci
  · exact rel_zero
end Formalism.FourierDecayAlt.P.PBH
