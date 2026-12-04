-- Prove2me | Theorems.hex_1f.hex_3d.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_expand_of_dual
-- name    : Formalism.L2.SG.RealObj.InfCut.PtRepPf.expand_of_dual
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:53:10.220387+00:00
-- url     : https://prove2.me/theorems/1f3d0d99-38df-5cb2-bf5f-fa59fa791748
-- title:
--   Pt Rep Pf: expand of dual
-- statement:
--   The Pt Rep Pf construction uses the expand of dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfA.lean#L108-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfA.lean#L108-L129

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_7b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.PtRepPf
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.RealObj.InfCut.PtRepPf.expand_of_dual {ι : Type*} [Fintype ι] [DecidableEq ι] (φ d : ι → Fin n → ℂ)
    (hcard : Fintype.card ι = n) (hd : ∀ j i, hJ ε (d j) (φ i) = if j = i then 1 else 0)
    (v : Fin n → ℂ) : v = ∑ i, hJ ε (d i) v • φ i := by sorry
