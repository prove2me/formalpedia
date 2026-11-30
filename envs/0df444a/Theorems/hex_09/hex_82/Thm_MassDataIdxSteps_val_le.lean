-- Prove2me | Theorems.hex_09.hex_82.Thm_MassDataIdxSteps_val_le
-- name    : MassDataIdxSteps.val_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:02:21.929237+00:00
-- url     : https://prove2.me/theorems/09824883-6747-4aad-8124-53f4ae8fef1e
-- title:
--   Mass Data Idx Steps: val le
-- statement:
--   The Mass Data Idx Steps construction uses the val le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/DenomHolds.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/DenomHolds.lean#L20-L23

import Mathlib
import Definitions.hex_83.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatBasisAllOfParts
import Definitions.hex_73.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_DenomHolds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets NumberField IsDedekindDomain Formalism.BasicNotions
  Formalism.L2.SG.HidaSetting Polynomial
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)

theorem MassDataIdxSteps.val_le (f : X.B.I.F) (hf : iota2 X p θ (algebraMap X.B.I.F X.B.I.E f) ∈ OpX X p) :
    p.1.valuation X.B.I.F f ≤ 1 := by sorry
