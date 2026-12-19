-- Prove2me | Theorems.hex_20.hex_2d.Thm_GlobalTheory_Ord2_noab_comm
-- name    : GlobalTheory.Ord2.noab_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T12:36:32.122833+00:00
-- url     : https://prove2.me/theorems/202d8e09-faa9-58a8-ab9b-844dfd48222a
-- title:
--   Ord2: noab comm
-- statement:
--   The Ord2 construction uses the noab comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HomPadicIntTrivialOfIrreducibleCompactRep.lean#L100-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HomPadicIntTrivialOfIrreducibleCompactRep.lean#L100-L129

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLeOne
import Definitions.hex_03.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeightCommutatorInvariance
import Definitions.hex_fc.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAugmentationCombinationEqIdTracelessIrreduStatement
import Definitions.hex_79.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisHomZlLipschitzOfKerLeLinearGroupStatement
import Definitions.hex_88.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HomPadicIntTrivialOfIrreducibleCompactRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2
open GlobalTheory.SmallMat

theorem GlobalTheory.Ord2.noab_comm : ∀ (l : ℕ) [Fact l.Prime] (ε : ℝ) (A A' Z Z' : Matrix (Fin 2) (Fin 2) (Qbar l)) (β : ℕ), 0 ≤ ε → ε ≤ 1 →
    A * A' = 1 → GlobalTheory.SmallMat.Sm 1 A → GlobalTheory.SmallMat.Sm 1 A' → GlobalTheory.SmallMat.Sm ε Z → GlobalTheory.SmallMat.Sm (ε ^ 2) (Z' + Z) →
    GlobalTheory.SmallMat.Sm (ε ^ 2) (A * (1 + Z) ^ β * A' * (1 + Z') ^ β - 1 - (β : Qbar l) • (A * Z * A' - Z)) := by sorry
