-- Prove2me | Theorems.hex_04.hex_8f.Thm_GlobalTheory_ConjPlaceUnitary_entries_of_mem_GLint
-- name    : GlobalTheory.ConjPlaceUnitary.entries_of_mem_GLint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:22:12.916402+00:00
-- url     : https://prove2.me/theorems/048fd475-f2d8-5fd2-88e4-8937946e947c
-- title:
--   Conj Place Unitary: entries of mem GLint
-- statement:
--   The Conj Place Unitary construction uses the entries of mem GLint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryInBasisIntegralAtConjugatePlace.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryInBasisIntegralAtConjugatePlace.lean#L27-L30

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_cc.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemGLintOfEntries
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_57.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjPlaceIntegerMem
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PadOneMemSecondBlockTriangular
import Definitions.hex_8f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorDecompositionEqZero
import Definitions.hex_7e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryInBasisIntegralAtConjugatePlace
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors ComplexOrder
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.ConjPlaceUnitary
open GlobalTheory.AdIsom
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents (cjA inc)
variable {D : D7}

theorem GlobalTheory.ConjPlaceUnitary.entries_of_mem_GLint {L : Type} [Field L] {n : ℕ} (O : Subring L) {g : GL (Fin n) L}
    (hg : g ∈ Formalism.UG.GLint (Fin n) O) (i j : Fin n) : g.1 i j ∈ O ∧ (g⁻¹).1 i j ∈ O := by sorry
