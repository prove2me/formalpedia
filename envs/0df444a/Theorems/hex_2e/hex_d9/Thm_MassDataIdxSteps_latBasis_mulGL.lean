-- Prove2me | Theorems.hex_2e.hex_d9.Thm_MassDataIdxSteps_latBasis_mulGL
-- name    : MassDataIdxSteps.latBasis_mulGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:25:55.332193+00:00
-- url     : https://prove2.me/theorems/2ed95d47-e5c3-5fa4-9b38-6a9ab3b31605
-- title:
--   Mass Data Idx Steps: lat Basis mul GL
-- statement:
--   The Mass Data Idx Steps construction uses the lat Basis mul GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsMulGL.lean#L105-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsMulGL.lean#L105-L111

import Definitions.hex_ff.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ExistsGlOfLeftInv
import Definitions.hex_f7.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FrAIntReindex
import Definitions.hex_eb.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsMulGL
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
  MassDataIdxFrA MassDataIdxAdA
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
  (Q : GL (IdxD D) (FpX X p))

theorem MassDataIdxSteps.latBasis_mulGL (hL : LatBasis X p θ (reindex₂ X p Q)) (c : GL (IdxD D) (OvA X p)) :
    LatBasis X p θ (reindex₂ X p (Q * glK (OvA X p) c)) := by sorry
