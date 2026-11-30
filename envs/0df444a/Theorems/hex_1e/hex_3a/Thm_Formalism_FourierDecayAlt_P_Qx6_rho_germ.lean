-- Prove2me | Theorems.hex_1e.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx6_rho_germ
-- name    : Formalism.FourierDecayAlt.P.Qx6.rho_germ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:38:34.942047+00:00
-- url     : https://prove2.me/theorems/1e3aa68d-7e77-5cc6-a210-7a9d165bc17d
-- title:
--   Qx6: rho germ
-- statement:
--   The Qx6 construction uses the rho germ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1114-L1119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1114-L1119

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * r + k + 1) → ℂ} {l : Fin r}
  {D : Set (Mx k r)}

theorem Formalism.FourierDecayAlt.P.Qx6.rho_germ (hW : WeylLevelElementFacts) (hD : IsOpen D) (F : (levData E l.castSucc hD).V) {c : Fin r → ℂ} (hc : c ∈ OmX r)
    {x : Mx k r} (hx : x ∈ Glev k r l.succ) (hxD : x ∈ Dc1 l D c) :
    (fun c' => ((rho E hW l hD F : (sfData E l.succ (ho1 l hD)).V) : Fn k r E) c' x) =ᶠ[𝓝 c]
      fun c' => (F : Mx k r → E) (w1 k r l (c' l) * x) := by sorry
