-- Prove2me | Theorems.hex_22.hex_f6.Thm_GlobalTheory_Mass_Model_unitaryMass_of_le
-- name    : GlobalTheory.Mass.Model.unitaryMass_of_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:50:50.403809+00:00
-- url     : https://prove2.me/theorems/22f6430e-3a3c-52eb-b96e-68d9ac8cfd1d
-- title:
--   Model: unitary Mass of le
-- statement:
--   The Model construction uses the unitary Mass of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassBotBotOfInfinite.lean#L178-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassBotBotOfInfinite.lean#L178-L184

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_c2.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassBotBotOfInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Model
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E}

theorem GlobalTheory.Mass.Model.unitaryMass_of_le (hσ : IsCMExt F E σ) (hJ : IsHermND σ J) (hd : IsTotDef σ J)
    {K K' : Subgroup (HA (Af F) σ J)} (hc : IsCompact (K : Set (HA (Af F) σ J)))
    (ho' : IsOpen (K' : Set (HA (Af F) σ J))) (hle : K' ≤ K) :
    K'.relIndex K ≠ 0 ∧ unitaryMass σ J K' = K'.relIndex K * unitaryMass σ J K := by sorry
