-- Prove2me | Theorems.hex_15.hex_e1.Thm_MassDataIdxSteps_secondCoords_congruent_mod
-- name    : MassDataIdxSteps.secondCoords_congruent_mod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T17:18:44.787129+00:00
-- url     : https://prove2.me/theorems/15e1aa77-8091-5c27-87b7-0d70a846246a
-- title:
--   Mass Data Idx Steps: second Coords congruent mod
-- statement:
--   The Mass Data Idx Steps construction uses the second Coords congruent mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsCongruentMod.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsCongruentMod.lean#L24-L29

import Definitions.hex_f9.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsProjectionOrth
import Definitions.hex_9d.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsCongruentMod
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

theorem MassDataIdxSteps.secondCoords_congruent_mod (hL : LatBasis X p θ (reindex₂ X p Q)) (v w : Fin X.B.I.n → TpX X p) (hd : v - w ∈ gLam X p)
    (i : IdxD D) : InG X p (crd2 X p θ Q v i - crd2 X p θ Q w i) := by sorry
