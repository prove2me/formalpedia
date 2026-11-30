-- Prove2me | Theorems.hex_1f.hex_30.Thm_Formalism_FourierDecayAlt_P_A6x4_ringInv_eq
-- name    : Formalism.FourierDecayAlt.P.A6x4.ringInv_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:50:33.913523+00:00
-- url     : https://prove2.me/theorems/1f30bfda-575a-45e7-8467-f3a5e77aef0b
-- title:
--   A6x4: ring Inv eq
-- statement:
--   The A6x4 construction uses the ring Inv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ModulusLocallyConstant.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ModulusLocallyConstant.lean#L62-L66

import Definitions.hex_ae.hex_a9.Def_Formalism_HermitianCurvature_ThetaExistenceInductiveFromPieces
import Definitions.hex_6b.hex_71.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModulusLocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt.A5 Formalism.FourierDecayAlt.A6 Filter Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.P.A6x4
variable {K : Type} [CommRing K]

theorem Formalism.FourierDecayAlt.P.A6x4.ringInv_eq {z a : K} (h : z * a = 1) : Ring.inverse z = a := by sorry
