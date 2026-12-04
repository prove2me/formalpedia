-- Prove2me | Theorems.hex_1f.hex_ab.Thm_GlobalTheory_KTypeExists_group_addK
-- name    : GlobalTheory.KTypeExists.group_addK
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:11:51.268879+00:00
-- url     : https://prove2.me/theorems/1fab10fa-07b1-54db-bab4-b0567ade71f9
-- title:
--   KType Exists: group add K
-- statement:
--   The KType Exists construction uses the group add K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactTypeInCompactStableSubmodule.lean#L293-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactTypeInCompactStableSubmodule.lean#L293-L299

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
variable {n : ℕ} {ε : Fin n → Bool} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {π : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)}

theorem GlobalTheory.KTypeExists.group_addK (hK : ∀ k ∈ Kset ε, ∀ x, inUJ ε x → π (k * x) = π k * π x)
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : inK ε Z) (s t : ℝ) (v : W) :
    π (NormedSpace.exp (((s + t : ℝ) : ℂ) • Z)) v =
      π (NormedSpace.exp ((s : ℂ) • Z)) (π (NormedSpace.exp ((t : ℂ) • Z)) v) := by sorry
