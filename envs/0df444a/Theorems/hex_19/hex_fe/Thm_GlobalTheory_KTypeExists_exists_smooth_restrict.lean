-- Prove2me | Theorems.hex_19.hex_fe.Thm_GlobalTheory_KTypeExists_exists_smooth_restrict
-- name    : GlobalTheory.KTypeExists.exists_smooth_restrict
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:06:24.636607+00:00
-- url     : https://prove2.me/theorems/19fea242-a816-5454-a0da-6ea306fbbc4d
-- title:
--   KType Exists: exists smooth restrict
-- statement:
--   The KType Exists construction uses the exists smooth restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactTypeInCompactStableSubmodule.lean#L450-L476
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactTypeInCompactStableSubmodule.lean#L450-L476

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_10.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDerivedActionFiniteDimUnitaryRep
import Definitions.hex_f9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightCompactDominanceOfMemHighestWeightSpan
import Definitions.hex_78.hex_da.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHighestWeightIrreducibleUnitaryRepU
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.KTypeExists
open Formalism.REAL GlobalTheory.UnitaryDerived GlobalTheory.UnitaryHighestWeight
open Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.KTypeExists.exists_smooth_restrict (hσ : IsURepOn (UJset ε) σ) (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (hS : IsKStableOn ε σ S) :
    ∃ π : Matrix (Fin n) (Fin n) ℂ → (S →L[ℂ] S), SmoothOnGV ε π ∧ π 1 = 1 ∧
      (∀ k ∈ Kset ε, ∀ x, inUJ ε x → π (k * x) = π k * π x) ∧ ∀ k ∈ Kset ε, ∀ v : S, (π k v : H) = σ k v := by sorry
