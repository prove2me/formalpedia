-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.blockMulVec_one_letter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:06:04.288255+00:00
-- url     : https://prove2.me/submissions/ab78e09f-9228-4eb4-9866-ad8ac10afdb6

import Definitions.hex_a3.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairLevZeroIndep
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_0f.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SesquilinearLevelZeroPairing
import Theorems.hex_39.hex_56.Thm_Formalism_FourierDecayAlt_P_PBF_rrw_one
import Theorems.hex_e7.hex_aa.Thm_Formalism_FourierDecayAlt_P_PBF_ins_lift0_apply
import Theorems.hex_0c.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBF_eS_self
import Theorems.hex_14.hex_eb.Thm_Formalism_FourierDecayAlt_P_PBF_eS_agree
import Theorems.hex_a8.hex_ad.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M2
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.Q Formalism.QuantumDeterminants
open scoped ComplexConjugate ComplexOrder
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution (QQ : ℂ → M2 (Q.Pr V)) (s0 : S) (Y : ℂ) (i j : Fin 2) (Φ : V) :
    actP (RRw QQ [(⟨true, s0, Y⟩ : Letter ℂ S)]) (Pi.single (eS s0 j) Φ) (eS s0 i) = (QQ Y i j).1 Φ := by
  rw [rrw_one]
  unfold actP
  rw [Finset.sum_eq_single (eS s0 j)]
  · rw [Pi.single_eq_same, ins_lift0_apply, if_pos (eS_agree s0 i j), eS_self, eS_self]
  · intro b _ hb; rw [Pi.single_eq_of_ne hb, map_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
end Formalism.FourierDecayAlt.P.PBF
