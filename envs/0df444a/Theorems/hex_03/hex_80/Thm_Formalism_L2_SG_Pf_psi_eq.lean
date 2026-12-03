-- Prove2me | Theorems.hex_03.hex_80.Thm_Formalism_L2_SG_Pf_psi_eq
-- name    : Formalism.L2.SG.Pf.psi_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T07:55:29.361745+00:00
-- url     : https://prove2.me/theorems/0380a852-b31d-5ed3-b14b-be262d3e6631
-- title:
--   Pf: psi eq
-- statement:
--   The Pf construction uses the psi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/ConcreteLevelAdelicSubset.lean#L599-L610
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/ConcreteLevelAdelicSubset.lean#L599-L610

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField
open scoped TensorProduct
variable (I : AutInst)

theorem Formalism.L2.SG.Pf.psi_eq (v : InfinitePlace I.F) (M : Matrix (Fin I.n) (Fin I.n) I.E) (y : I.Ginf)
    (hy : uMat (y v) = (I.P v)⁻¹ * M.map (I.φ v) * I.P v) (l : Fin I.n → I.E) (i : Fin I.n) (c : ℤ) :
    I.φ v ((c : I.E) * ((M *ᵥ l) i - l i)) =
      (c : ℂ) * ((I.P v * (uMat (y v) - 1) * (I.P v)⁻¹) *ᵥ (fun k => I.φ v (l k))) i := by sorry
