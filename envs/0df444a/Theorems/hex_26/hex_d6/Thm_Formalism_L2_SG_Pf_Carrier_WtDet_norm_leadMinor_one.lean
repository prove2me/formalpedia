-- Prove2me | Theorems.hex_26.hex_d6.Thm_Formalism_L2_SG_Pf_Carrier_WtDet_norm_leadMinor_one
-- name    : Formalism.L2.SG.Pf.Carrier.WtDet.norm_leadMinor_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:32:29.021277+00:00
-- url     : https://prove2.me/theorems/26d6bd13-14ed-5fa5-a2e7-9838bd010162
-- title:
--   Wt Det: norm lead Minor one
-- statement:
--   The Wt Det construction uses the norm lead Minor one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/NormLeadMinorOne.lean#L114-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/NormLeadMinorOne.lean#L114-L137

import Mathlib
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_a7.hex_dc.Def_Formalism_HermitianCurvature_StatementC
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_16.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormLeadMinorOne
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.WtDet
variable {N : ℕ}
variable {K : Type*} [Field K]
open Formalism.L2.SG.PtCell

theorem Formalism.L2.SG.Pf.Carrier.WtDet.norm_leadMinor_one {r : ℕ} (γ : Formalism.MainNotions.S.Point ℂ (r + 1)) (L1 : List (ℂ × ℕ)) (c : ℂ)
    (h : γ.1 = L1 ++ [(c, 1)]) :
    ‖Formalism.MainNotions.S.leadMinor (Formalism.MainNotions.S.ptMat γ) r (Nat.le_succ r)‖ = (L1.map fun b => ‖b.1‖ ^ b.2).prod := by sorry
