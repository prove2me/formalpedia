-- Prove2me | Theorems.hex_07.hex_51.Thm_MassDataIdxSteps_cube_mem
-- name    : MassDataIdxSteps.cube_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:53:06.534394+00:00
-- url     : https://prove2.me/theorems/07516fb3-a678-594a-92b7-ab20e185db50
-- title:
--   Mass Data Idx Steps: cube mem
-- statement:
--   The Mass Data Idx Steps construction uses the cube mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/CharZeroAdicCompletion.lean#L31-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/CharZeroAdicCompletion.lean#L31-L48

import Mathlib
import Definitions.hex_51.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FirstEmbeddingAlgebraMap
import Definitions.hex_69.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatTop
import Definitions.hex_76.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CharZeroAdicCompletion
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
  Formalism.L2.SG.HidaSetting
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)

theorem MassDataIdxSteps.cube_mem (ι : X.B.I.E →+* FpX X p) (Msub : Submodule (OpX X p) (Fin X.B.I.n → FpX X p)) (M : ℤ)
    (hgen : ∀ j : Fin X.B.I.n, (fun i => ι ((M • (Pi.single j (1 : X.B.I.E) : Fin X.B.I.n → X.B.I.E)) i)) ∈ Msub)
    (u : Fin X.B.I.n → FpX X p) (hu : ∀ i, u i ∈ OpX X p) : (M : FpX X p) • u ∈ Msub := by sorry
