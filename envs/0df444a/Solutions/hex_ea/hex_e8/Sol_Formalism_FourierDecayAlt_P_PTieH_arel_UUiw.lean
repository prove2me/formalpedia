-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PTieH.arel_UUiw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:27:57.452627+00:00
-- url     : https://prove2.me/submissions/92d929f0-bd5a-4eb1-9ba0-8ff8f5729fb3

import Definitions.hex_66.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelTransport
import Definitions.hex_68.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermMulVecMulVec
import Definitions.hex_3e.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtieLevTransportHerOf
import Theorems.hex_82.hex_f0.Thm_Formalism_FourierDecayAlt_P_PTieH_mrel_Uinv
import Theorems.hex_00.hex_a3.Thm_Formalism_FourierDecayAlt_P_PBH_arel_ins
import Theorems.hex_3b.hex_5c.Thm_Formalism_FourierDecayAlt_P_PBH_arel_mul
import Theorems.hex_68.hex_3b.Thm_Formalism_FourierDecayAlt_P_PBH_arel_one
import Theorems.hex_bf.hex_77.Thm_Formalism_FourierDecayAlt_P_PBH_brel_lift0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PTieH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.PTieB Formalism.FourierDecayAlt.P.PTieL
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {T : V →ₗ[ℂ] V'}
  {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.PTieH
theorem _root_.solution (s : ℂ) : ∀ w : List (Wd.Letter ℂ S), ARel T (Wd.UUiw (A := Pr V) s w) (Wd.UUiw (A := Pr V') s w)
  | [] => by unfold Wd.UUiw; exact arel_one
  | l :: w => by
    unfold Wd.UUiw
    exact arel_mul (arel_ins _ (brel_lift0 (mrel_Uinv _))) (solution s w)
end Formalism.FourierDecayAlt.P.PTieH
