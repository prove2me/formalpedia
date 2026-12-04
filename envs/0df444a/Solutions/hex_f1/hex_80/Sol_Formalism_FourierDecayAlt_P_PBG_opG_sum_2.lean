-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBG.opG_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:53:39.9791+00:00
-- url     : https://prove2.me/submissions/0a187142-78bd-49de-8a37-ce289fd09075

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Theorems.hex_32.hex_21.Thm_Formalism_FourierDecayAlt_P_PBG_opG_zero
import Theorems.hex_f0.hex_e6.Thm_Formalism_FourierDecayAlt_P_PBG_opG_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution {ι : Type*} (s : Finset ι) (T : ι → D.Op (B.Mat k ρ → V)) (h : ∀ i ∈ s, OpG (T i)) :
    OpG (∑ i ∈ s, T i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty]
    exact opG_zero
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact opG_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end Formalism.FourierDecayAlt.P.PBG
