-- Prove2me | Theorems.hex_24.hex_6c.Thm_Formalism_L2_SG_Pf_CarrierSz_chebPt_mem
-- name    : Formalism.L2.SG.Pf.CarrierSz.chebPt_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:33:00.922213+00:00
-- url     : https://prove2.me/theorems/246c5e4e-5283-534b-b968-5e76ecc8509f
-- title:
--   Carrier Sz: cheb Pt mem
-- statement:
--   The Carrier Sz construction uses the cheb Pt mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierGrids.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierGrids.lean#L16-L21

import Mathlib
import Definitions.hex_e5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierSizes
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_bb.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramProductIdentities
import Definitions.hex_cb.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierGrids
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierSz
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Sz

theorem Formalism.L2.SG.Pf.CarrierSz.chebPt_mem (α β : ℝ) (h : α ≤ β) (n : ℕ) (j : Fin (n + 1)) :
    α ≤ Formalism.SA.C.chebPt α β n j ∧ Formalism.SA.C.chebPt α β n j ≤ β := by sorry
