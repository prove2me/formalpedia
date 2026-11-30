-- Prove2me | Theorems.hex_2c.hex_03.Thm_MassDataIdxSteps_splitA_of
-- name    : MassDataIdxSteps.splitA_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:59:46.522128+00:00
-- url     : https://prove2.me/theorems/2c032c95-aa97-56b3-9547-3ccd8920da86
-- title:
--   Mass Data Idx Steps: split A of
-- statement:
--   The Mass Data Idx Steps construction uses the split A of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsSmulInteger.lean#L40-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsSmulInteger.lean#L40-L124

import Definitions.hex_f3.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsSub
import Definitions.hex_58.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsTensorSmul
import Definitions.hex_18.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsSmulInteger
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl Matrix
  MassDataIdxFrA
open scoped TensorProduct Pointwise
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
  (Q : GL (IdxD D) (FpX X p))

theorem MassDataIdxSteps.splitA_of (hO1 : ∀ t ∈ OEp X p, (θ t).1 ∈ OvA X p ∧ (θ t).2 ∈ OvA X p)
    (hO2 : θ.symm (1, 0) ∈ OEp X p) (hO3 : θ.symm (0, 1) ∈ OEp X p)
    (hLat : ∀ x, x ∈ latLoc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) ↔
      IntVec (OvA X p) (crd1 X p θ Q x) ∧ IntVec (OvA X p) (crd2 X p θ Q x))
    (hInj : ∀ x, crd1 X p θ Q x = 0 → crd2 X p θ Q x = 0 → x = 0)
    (hSurj : ∀ a b, ∃ x, crd1 X p θ Q x = a ∧ crd2 X p θ Q x = b) : SplitA X p θ Q := by sorry
