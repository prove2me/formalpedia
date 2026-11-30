-- Prove2me | Theorems.hex_1d.hex_07.Thm_MassDataIdxSteps_adq_dotG
-- name    : MassDataIdxSteps.adq_dotG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T17:12:02.923131+00:00
-- url     : https://prove2.me/theorems/1d071d8f-19f5-506d-91e3-0379a4f044ca
-- title:
--   Mass Data Idx Steps: adq dot G
-- statement:
--   The Mass Data Idx Steps construction uses the adq dot G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsProjectionOrth.lean#L96-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsProjectionOrth.lean#L96-L116

import Definitions.hex_20.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_AdqHRRatV
import Definitions.hex_84.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SumKfMulZREqZero
import Definitions.hex_f9.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsProjectionOrth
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
  MassDataIdxFrA MassDataIdxAdA PIW.MassDataColumns
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
  (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) (Q : GL (IdxD D) (FpX X p))

theorem MassDataIdxSteps.adq_dotG {a a' b b' : IdxD D → FpX X p} (ha : ∀ i, a' i ∈ OvA X p) (hb' : ∀ i, b i ∈ OvA X p)
    (hda : ∀ i, InG X p (a i - a' i)) (hdb : ∀ i, InG X p (b i - b' i)) :
    InG X p (a ⬝ᵥ b - a' ⬝ᵥ b') := by sorry
