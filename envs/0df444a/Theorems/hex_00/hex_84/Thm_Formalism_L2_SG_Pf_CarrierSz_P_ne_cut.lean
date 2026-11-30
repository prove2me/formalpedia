-- Prove2me | Theorems.hex_00.hex_84.Thm_Formalism_L2_SG_Pf_CarrierSz_P_ne_cut
-- name    : Formalism.L2.SG.Pf.CarrierSz.P_ne_cut
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:33:01.133572+00:00
-- url     : https://prove2.me/theorems/00849770-3f4e-565b-93fe-58132c8d8bc8
-- title:
--   Carrier Sz: P ne cut
-- statement:
--   The Carrier Sz construction uses the P ne cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierGrids.lean#L30-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierGrids.lean#L30-L48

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

theorem Formalism.L2.SG.Pf.CarrierSz.P_ne_cut (c : Cfg) (hDel : 0 < c.Del) (hv0 : 0 ≤ c.vlast) (hb : ∀ j, 1 ≤ j → j ≤ c.m → 1 ≤ c.b j)
    (l : ℕ) (hl : l + 2 ≤ c.k) (Y : ℝ) (hY : Y ∈ c.cutI l) : c.P Y ≠ 0 := by sorry
