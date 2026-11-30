-- Prove2me | Theorems.hex_47.hex_06.Thm_Formalism_L2_SG_Pf_MeasInfW_tup_all
-- name    : Formalism.L2.SG.Pf.MeasInfW.tup_all
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:00:24.699402+00:00
-- url     : https://prove2.me/theorems/4706024f-2026-576f-b342-ef135167270d
-- title:
--   Meas Inf W: tup all
-- statement:
--   The Meas Inf W construction uses the tup all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/NilpotentMeasureRecursion.lean#L92-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/NilpotentMeasureRecursion.lean#L92-L120

import Mathlib
import Definitions.hex_95.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_ConjSubMulVec
import Definitions.hex_b9.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_NilpotentMeasureRecursion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.SG.AdBridge Formalism.L2.SG.HidaSetting
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst uMat)
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW
variable (I : AutInst) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso I)

theorem Formalism.L2.SG.Pf.MeasInfW.tup_all {r : ℕ} (e f : Fin r → Fin I.n → I.E) (z : Fin I.n → I.E) (Q : (Fin I.n → I.E) → Prop) :
    (∀ b, Q (Formalism.L2.SG.Sub.tupH (⟨e, f, z⟩ : Formalism.L2.SG.Sub.Frame I.E I.n r) b)) ↔
      ∀ x ∈ Set.range e ∪ Set.range f ∪ {z}, Q x := by sorry
