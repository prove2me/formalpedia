-- Prove2me | Theorems.hex_1e.hex_9d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kappa_commute_raising_constant
-- name    : Formalism.FourierDecayAlt.P.NFx4.NO.kappa_commute_raising_constant
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:38:29.280117+00:00
-- url     : https://prove2.me/theorems/1e9d8298-7416-56c1-afa8-d6d6b8a3370f
-- title:
--   NO: kappa commute raising constant
-- statement:
--   The NO construction uses the kappa commute raising constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1175-L1180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1175-L1180

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_52.hex_34.Thm_Formalism_FourierDecayAlt_P_Mx5_kappa_commute_raising_constant
import Theorems.hex_a4.hex_bb.Thm_Formalism_FourierDecayAlt_P_Mx7_kappa_commute_raising_constant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)
variable {d}

theorem Formalism.FourierDecayAlt.P.NFx4.NO.kappa_commute_raising_constant (hRel : d.Rel) (f : M.Ty P → ℂ) (Y : ℂ) : Commute (d.κ f) (d.L.m0 Y) := by sorry
