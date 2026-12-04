-- Prove2me | solution 1 for CompanionTheory.D.Inhab.IsDataInh.isPlace_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:42:30.363964+00:00
-- url     : https://prove2.me/submissions/6e7a6a11-7297-4299-9a86-3743eb072c48

import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_c8.hex_d3.Def_Formalism_HermitianCurvature_CompositeFormulaLevelZero
import Definitions.hex_a0.hex_fc.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_IsData
import Theorems.hex_3b.hex_65.Thm_CompanionTheory_D_Inhab_IsDataInh_isType_triv
import Theorems.hex_ff.hex_f3.Thm_CompanionTheory_D_Inhab_IsDataInh_par_ok
import Theorems.hex_8e.hex_f4.Thm_Formalism_FourierDecayAlt_P_base_vector_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Inhab CompanionTheory.D.Inhab.IsDataInh
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5
namespace CompanionTheory.D.Inhab.IsDataInh
theorem _root_.solution (P : M.Par) (hk : 1 ≤ P.k) (hT : P.T = 1) (hT' : P.T' = 1) (huu : P.u' = P.u)
    (hu : ∀ i ∈ Finset.Icc 1 P.k, P.u i = uTriv P.k i) :
    IsPlace P (z0 P.k P.r) (z0 P.k P.r) (π0 P.k P.r) (π0 P.k P.r) := by
  obtain ⟨hz, hTz⟩ := Formalism.FourierDecayAlt.P.base_vector_exists P.k P.r
  exact ⟨par_ok P hk hT hT' huu hu, hz, hz, by rw [z0, hTz, hT], by rw [z0, hTz, hT'],
    isType_triv _ _ _ _ hu, isType_triv _ _ _ _ (by rw [huu]; exact hu)⟩
end CompanionTheory.D.Inhab.IsDataInh
