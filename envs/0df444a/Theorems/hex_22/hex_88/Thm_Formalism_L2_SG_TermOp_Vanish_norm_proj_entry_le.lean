-- Prove2me | Theorems.hex_22.hex_88.Thm_Formalism_L2_SG_TermOp_Vanish_norm_proj_entry_le
-- name    : Formalism.L2.SG.TermOp.Vanish.norm_proj_entry_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:00:26.236375+00:00
-- url     : https://prove2.me/theorems/22889d1a-7f1f-554e-90a2-d30a91f83478
-- title:
--   Vanish: norm proj entry le
-- statement:
--   The Vanish construction uses the norm proj entry le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RCocompactPfApprox.lean#L80-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RCocompactPfApprox.lean#L80-L94

import Definitions.hex_ff.hex_5b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPf
import Definitions.hex_58.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfKer
import Definitions.hex_cf.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfConj
import Definitions.hex_f7.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatPf
import Definitions.hex_0f.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfApprox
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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.UnipB Formalism.L2.SG.Pf.Unip
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Formalism.L2.SG.TermOp.Vanish.norm_proj_entry_le [Invertible (2 : ℂ)] (J J' E' : Matrix ι ι ℂ) (a bJ bJ' : ℝ) (ha0 : 0 ≤ a)
    (hJ0 : 0 ≤ bJ) (hJ'0 : 0 ≤ bJ') (ha : ∀ i j, ‖E' i j‖ ≤ a) (hJ : ∀ i j, ‖J i j‖ ≤ bJ)
    (hJ' : ∀ i j, ‖J' i j‖ ≤ bJ') (i j : ι) :
    ‖proj J J' E' i j‖ ≤ a + Fintype.card ι * (Fintype.card ι * (bJ' * a) * bJ) := by sorry
