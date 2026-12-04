-- Prove2me | Theorems.hex_3f.hex_b6.Thm_GlobalTheory_FunObj_GivenAdm_isAdmissible_of_laws
-- name    : GlobalTheory.FunObj.GivenAdm.isAdmissible_of_laws
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:40:49.871557+00:00
-- url     : https://prove2.me/theorems/3fb6a3e5-929d-56c4-aed0-18fbeed5f7bb
-- title:
--   Given Adm: is Admissible of laws
-- statement:
--   The Given Adm construction uses the is Admissible of laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnderMemAndPlaceAboveEqOfMem.lean#L224-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnderMemAndPlaceAboveEqOfMem.lean#L224-L250

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.GivenAdm
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.FunObj.GivenAdm.isAdmissible_of_laws (Γ : Grid k) (s : Assignment) (m : ℕ) (J : Γ.Level)
    (φ : ∀ b : Edge, Matrix (Fin (Γ.rank b.tgt)) (Fin (Γ.rank b.src)) k → ℂ)
    (hθ : ∀ g : Γ.VertexGroup, (∀ Y, g Y ∈ J Y) → g (0, m) = 1 → ∃ c : ℕ → ℂˣ, c 0 = 1 ∧ c m = 1 ∧ ∀ j < m, ∀ x,
      Γ.edgeFactor s g (.theta 0 j) * φ (.theta 0 j) (Γ.moveArgs s g x _) = (c j / c (j + 1) : ℂˣ) * φ (.theta 0 j) (x _))
    (hX : ∀ g : Γ.VertexGroup, (∀ Y, g Y ∈ J Y) → ∀ i < m, ∀ x,
      Γ.edgeFactor s g (.ex i 0) * φ (.ex i 0) (Γ.moveArgs s g x _) = φ (.ex i 0) (x _)) :
    Γ.IsAdmissible s (givenPath m) J (Γ.lines₂ (givenPath m) φ) := by sorry
