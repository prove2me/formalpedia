-- Prove2me | Theorems.hex_07.hex_2b.Thm_P2M_MassDataIdxSteps_imA_vecV_mulVec__1b03f81a41a4
-- name    : P2M_MassDataIdxSteps_imA_vecV_mulVec__1b03f81a41a4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:11:01.415936+00:00
-- url     : https://prove2.me/theorems/072b4cd7-6706-5d96-8141-6189a5c3aea6
-- title:
--   P2 M Mass Data Idx Steps im A vec V mul Vec  1b03f81a41a4: P2 M Mass Data Idx Steps im A vec V mul Vec  1b03f81a41a4
-- statement:
--   The P2 M Mass Data Idx Steps im A vec V mul Vec  1b03f81a41a4 construction uses the P2 M Mass Data Idx Steps im A vec V mul Vec  1b03f81a41a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImASubKpp.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImASubKpp.lean#L54-L62

import Definitions.hex_32.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAScPOneInt
import Definitions.hex_9e.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImASubKpp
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
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)

theorem P2M_MassDataIdxSteps_imA_vecV_mulVec__1b03f81a41a4 (v : HeightOneSpectrum (𝓞 X.B.I.F)) (x : X.B.I.Gf)
    (w : Fin X.B.I.n → X.B.I.E ⊗[X.B.I.F] Formalism.MainNotions.S.Af X.B.I.F) :
    PI.FinKW.vecV X.B.I v ((X.B.I.fmat x - 1) *ᵥ w) =
      (((HA.mat (Fv X.B.I.F v) X.B.I.cm.sig X.B.I.J (piV X.B.I v (tf X.B.I hb x)) :
        GL (Fin X.B.I.n) (Fv X.B.I.F v ⊗[X.B.I.F] X.B.I.E)) :
        Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F v ⊗[X.B.I.F] X.B.I.E)) - 1) *ᵥ
        PI.FinKW.vecV X.B.I v w := by sorry

alias «MassDataIdxSteps».«imA_vecV_mulVec'» := P2M_MassDataIdxSteps_imA_vecV_mulVec__1b03f81a41a4
