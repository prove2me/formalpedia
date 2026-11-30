-- Prove2me | Theorems.hex_21.hex_b2.Thm_Formalism_FourierDecayAlt_P_NFx4_jet_smul
-- name    : Formalism.FourierDecayAlt.P.NFx4.jet_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:36:07.664054+00:00
-- url     : https://prove2.me/theorems/21b287af-886a-5730-b858-34afc38df0e7
-- title:
--   NFx4: jet smul
-- statement:
--   The NFx4 construction uses the jet smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L368-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L368-L374

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {U : Set ℂ}
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {ζ0 : ℂ}

theorem Formalism.FourierDecayAlt.P.NFx4.jet_smul {Λ : (ℂ → ℂ) → E} (h : JetT U ζ0 Λ) (c : ℂ) : JetT U ζ0 (fun f => c • Λ f) := by sorry
