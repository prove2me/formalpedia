-- Prove2me | Theorems.hex_0f.hex_6c.Thm_Formalism_L2_SG_Pf_UnipB_latStep_lvl
-- name    : Formalism.L2.SG.Pf.UnipB.latStep_lvl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:05:37.129162+00:00
-- url     : https://prove2.me/theorems/0f6c3043-9bfc-568b-945e-e5037ca6328f
-- title:
--   Unip B: lat Step lvl
-- statement:
--   The Unip B construction uses the lat Step lvl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipLatStepPf.lean#L12-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipLatStepPf.lean#L12-L30

import Mathlib
import Definitions.hex_6b.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatStmt
import Definitions.hex_7a.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfApproxFinal
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfMain
import Definitions.hex_db.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatStepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.Unip Formalism.L2.SG.TermOp.Vanish
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB

theorem Formalism.L2.SG.Pf.UnipB.latStep_lvl {D : D7} (X : HidaSetting D) (tY : ℕ) (htY : 0 < tY) (k : ℕ) :
    ∃ C : ℝ, ∀ P : InfinitePlace X.B.I.F → Matrix (Kap X) (Kap X) ℂ,
      (∀ v, InPat (lvk X) (k + 1) (P v)) → (∀ v, (P v)ᴴ * JBv X v = -(JBv X v * P v)) →
      ∃ Y : Matrix (Kap X) (Kap X) X.B.I.E, InPat (lvk X) (k + 1) Y ∧ Yᴴ * JB X = -(JB X * Y) ∧ IntDiv tY Y ∧
        ∀ v i j, ‖(P v - Y.map (X.B.I.φ v)) i j‖ ≤ C := by sorry
