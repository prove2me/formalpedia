-- Prove2me | Theorems.hex_1b.hex_c1.Thm_GroundTheory_Automorphic_MultiplicityOne_exists_pos_mul_add_one_lt
-- name    : GroundTheory.Automorphic.MultiplicityOne.exists_pos_mul_add_one_lt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T01:16:02.241563+00:00
-- url     : https://prove2.me/theorems/1bc1f0c1-0556-5336-9a99-d4329798f266
-- title:
--   Multiplicity One: exists pos mul add one lt
-- statement:
--   The Multiplicity One construction uses the exists pos mul add one lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteLevel.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteLevel.lean#L57-L62

import Mathlib
import Definitions.hex_71.hex_9f.Def_GroundTheory_AutomorphicForms_MultiplicityOne_ContinuousWhittakerOneRconvIntertwiner
import Definitions.hex_8a.hex_20.Def_GroundTheory_AutomorphicForms_UnitaryRepresentations_ExistsEqAlgebraMapOfIsSelfAdjoint
import Definitions.hex_0c.hex_28.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable {μ : Measure (normOneGL K n)} [μ.IsHaarMeasure]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep (normOneGL K n) H}
omit [NumberField K] [μ.IsHaarMeasure] [CompleteSpace H]

theorem GroundTheory.Automorphic.MultiplicityOne.exists_pos_mul_add_one_lt {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' * (a + 1) < ε := by sorry
