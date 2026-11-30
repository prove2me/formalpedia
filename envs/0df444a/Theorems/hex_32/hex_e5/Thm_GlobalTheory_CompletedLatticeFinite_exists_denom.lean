-- Prove2me | Theorems.hex_32.hex_e5.Thm_GlobalTheory_CompletedLatticeFinite_exists_denom
-- name    : GlobalTheory.CompletedLatticeFinite.exists_denom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:31:11.177501+00:00
-- url     : https://prove2.me/theorems/32e555af-60d5-5fda-b7aa-f1d176cb09c3
-- title:
--   Completed Lattice Finite: exists denom
-- statement:
--   The Completed Lattice Finite construction uses the exists denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/FiniteRationalPointsCompletedLattice.lean#L16-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/FiniteRationalPointsCompletedLattice.lean#L16-L34

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_8f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionFractionalIdealProperties
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteRationalPointsCompletedLattice
import Theorems.hex_e2.hex_3d.Thm_Formalism_HN_PlaceLattice_exists_denom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff ComplexOrder nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompletedLatticeFinite
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CompletedLatticeFinite.exists_denom {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) (hL : L.FG) :
    ∃ d : E, d ≠ 0 ∧ ∀ x ∈ L, ∀ i, IsIntegral ℤ (d * x i) := by sorry
