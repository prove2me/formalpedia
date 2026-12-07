-- Prove2me | Theorems.hex_21.hex_67.Thm_GlobalTheory_DegKeep_exists_harm
-- name    : GlobalTheory.DegKeep.exists_harm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:41:03.668676+00:00
-- url     : https://prove2.me/theorems/21677819-68d8-5592-a31b-c28d504dd150
-- title:
--   Deg Keep: exists harm
-- statement:
--   The Deg Keep construction uses the exists harm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemTensSpanOfKilled.lean#L298-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemTensSpanOfKilled.lean#L298-L328

import Mathlib
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpan
import Definitions.hex_be.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentInvariant
import Definitions.hex_27.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarmonicHighestWeight
import Definitions.hex_2c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLtAddRoot
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Definitions.hex_61.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensSpanOfKilled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.RealLift GlobalTheory.KFixIrr GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.DegKeep
open MvPolynomial
variable {P Q R S : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {Z : Type} [AddCommGroup Z] [Module ℂ Z]

theorem GlobalTheory.DegKeep.exists_harm (q : (⨂[ℂ] _ : ι, Formalism.BasicNotions.TH.Pol P Q R S) →ₗ[ℂ] Z)
    (h1 : ∀ w (X : Mat P Q), IsPC X → ∀ T, q (actAt (fockAct1 P Q R S) w X T) = 0) (T : ⨂[ℂ] _ : ι, Formalism.BasicNotions.TH.Pol P Q R S) :
    ∃ W : Submodule ℂ (⨂[ℂ] _ : ι, Formalism.BasicNotions.TH.Pol P Q R S), FiniteDimensional ℂ W ∧
      (∀ w, KStable (actAt (fockAct2 P Q R S) w) W) ∧ W ≤ tensSpan (fun _ => Submodule.span ℂ (harm2 P Q R S)) ∧
      ∃ T' ∈ W, q T' = q T := by sorry
