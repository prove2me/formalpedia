-- Prove2me | Theorems.hex_47.hex_98.Thm_Formalism_L2_SG_Pf_cT_eq_conjTranspose
-- name    : Formalism.L2.SG.Pf.cT_eq_conjTranspose
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:15:52.815803+00:00
-- url     : https://prove2.me/theorems/47986efd-3dbb-5df1-a10b-110ec79d9d65
-- title:
--   Pf: c T eq conj Transpose
-- statement:
--   The Pf construction uses the c T eq conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ReHermitianCombinationNonpos.lean#L392-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ReHermitianCombinationNonpos.lean#L392-L394

import Definitions.hex_69.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Corank
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Definitions.hex_19.hex_23.Def_Lemmata_GeneralBFactThirdForm_Imports
import Definitions.hex_ee.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ReHermitianCombinationNonpos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Module
open Matrix

theorem Formalism.L2.SG.Pf.cT_eq_conjTranspose {m n : Type} (P : Matrix m n ℂ) : Formalism.UG.cT (starRingEnd ℂ) P = Pᴴ := by sorry
