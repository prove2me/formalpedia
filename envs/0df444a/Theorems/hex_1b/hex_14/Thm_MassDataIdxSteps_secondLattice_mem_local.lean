-- Prove2me | Theorems.hex_1b.hex_14.Thm_MassDataIdxSteps_secondLattice_mem_local
-- name    : MassDataIdxSteps.secondLattice_mem_local
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:53:16.048134+00:00
-- url     : https://prove2.me/theorems/1b141e26-baac-5845-bc92-a19744d157d4
-- title:
--   Mass Data Idx Steps: second Lattice mem local
-- statement:
--   The Mass Data Idx Steps construction uses the second Lattice mem local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/FirstRaisingMemEquivariant.lean#L82-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/FirstRaisingMemEquivariant.lean#L82-L110

import Mathlib
import Definitions.hex_a1.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatFreeHolds
import Definitions.hex_65.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FirstRaisingMemEquivariant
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
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)

theorem MassDataIdxSteps.secondLattice_mem_local (h : UnitElt X p θ) (z : Fin X.B.I.n → FpX X p) (hz : z ∈ Mlat2 X p θ) :
    (fun j => θ.symm (0, z j)) ∈ latLoc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) := by sorry
